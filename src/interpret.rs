use crate::*;

#[derive(Clone)]
struct InterpretState<'a> {
    text: &'a str,
    context: Vec<(usize, Option<Expr>, Expr)>,
    unified: Vec<(usize, usize)>,
}

impl std::fmt::Debug for InterpretState<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.debug_struct("InterpretState")
            .field("context", &self.context)
            .field("unified", &self.unified)
            .finish()
    }
}

impl InterpretState<'_> {
    fn new(text: &str) -> InterpretState<'_> {
        InterpretState {
            text,
            context: Vec::new(),
            unified: Vec::new(),
        }
    }

    #[cfg(test)]
    fn is_empty(&self) -> bool {
        self.context.is_empty() && self.unified.is_empty()
    }

    fn push(&mut self, var: Var, val: Option<Expr>, typ: Expr) {
        self.context.push((var.index, val, typ));
    }

    fn pop(&mut self, var: Var) {
        let Some((key, _val, _typ)) = self.context.pop() else {
            panic!("bug: nothing to pop")
        };
        assert_eq!(key, var.index, "bug: did not pop the right variable");
    }

    fn find_value(&self, var: Var) -> Result<Option<Expr>> {
        for (key, val, _typ) in self.context.iter().rev() {
            if var.index == *key {
                return Ok(val.clone());
            }
        }
        let span = var.span;
        let var = var.to_str(self.text);
        err!(self.text, span, "could not find value for {var}")
    }

    fn find_type(&self, var: Var) -> Result<Expr> {
        for (key, _val, typ) in self.context.iter().rev() {
            if var.index == *key {
                return Ok(typ.clone());
            }
        }
        let span = var.span;
        let var = var.to_str(self.text);
        err!(self.text, span, "could not find type for {var}")
    }

    fn push_unified(&mut self, lhs_var: Var, rhs_var: Var) {
        self.unified.push((lhs_var.index, rhs_var.index));
    }

    fn pop_unified(&mut self, lhs_var: Var, rhs_var: Var) {
        let Some((lhs_key, rhs_key)) = self.unified.pop() else {
            panic!("bug: nothing to pop")
        };
        assert_eq!(
            lhs_key, lhs_var.index,
            "bug: did not pop the right variable"
        );
        assert_eq!(
            rhs_key, rhs_var.index,
            "bug: did not pop the right variable"
        );
    }

    fn find_unified(&self, lhs_var: Var, rhs_var: Var) -> bool {
        for (lhs_key, rhs_key) in self.unified.iter().rev() {
            let lhs = lhs_var.index == *lhs_key;
            let rhs = rhs_var.index == *rhs_key;
            match (lhs, rhs) {
                (true, true) => return true,
                (false, true) | (true, false) => break,
                (false, false) => {}
            }
        }
        false
    }
}

impl Expr {
    fn beta_reduce(&self, state: &mut InterpretState) -> Result<Expr> {
        Ok(match self {
            Expr::Star(span) => Expr::Star(*span),
            Expr::Var(var) => match state.find_value(*var)? {
                None => Expr::Var(*var),
                Some(val) => val,
            },
            Expr::App(span, f, x) => {
                let f = f.beta_reduce(state)?;
                let x = x.beta_reduce(state)?;
                if let Expr::Lambda(_, var, arg, ret) = f {
                    state.push(var, Some(x), *arg);
                    let ret = ret.beta_reduce(state)?;
                    state.pop(var);
                    ret
                } else {
                    Expr::App(*span, Box::new(f), Box::new(x))
                }
            }
            Expr::Lambda(span, var, arg, ret) => {
                let arg = arg.beta_reduce(state)?;
                state.push(*var, None, arg.clone());
                let ret = ret.beta_reduce(state)?;
                state.pop(*var);
                Expr::Lambda(*span, *var, Box::new(arg), Box::new(ret))
            }
            Expr::Forall(span, var, arg, ret) => {
                let arg = arg.beta_reduce(state)?;
                state.push(*var, None, arg.clone());
                let ret = ret.beta_reduce(state)?;
                state.pop(*var);
                Expr::Forall(*span, *var, Box::new(arg), Box::new(ret))
            }
        })
    }

    fn is_alpha_equivalent_to(&self, other: &Expr, state: &mut InterpretState) -> Result<()> {
        Ok(match (self, other) {
            (Expr::Star(_), Expr::Star(_)) => {}

            (Expr::Var(Var { is_hole: true, .. }), _) => {}
            (_, Expr::Var(Var { is_hole: true, .. })) => {}
            (Expr::Var(lhs_var), Expr::Var(rhs_var)) if lhs_var.index == rhs_var.index => {}
            (Expr::Var(lhs_var), Expr::Var(rhs_var)) if state.find_unified(*lhs_var, *rhs_var) => {}

            (Expr::App(_, lhs_f, lhs_x), Expr::App(_, rhs_f, rhs_x)) => {
                lhs_f.is_alpha_equivalent_to(rhs_f, state)?;
                lhs_x.is_alpha_equivalent_to(rhs_x, state)?;
            }

            (
                Expr::Lambda(_, lhs_var, lhs_arg, lhs_ret),
                Expr::Lambda(_, rhs_var, rhs_arg, rhs_ret),
            )
            | (
                Expr::Forall(_, lhs_var, lhs_arg, lhs_ret),
                Expr::Forall(_, rhs_var, rhs_arg, rhs_ret),
            ) => {
                lhs_arg.is_alpha_equivalent_to(rhs_arg, state)?;
                state.push_unified(*lhs_var, *rhs_var);
                lhs_ret.is_alpha_equivalent_to(rhs_ret, state)?;
                state.pop_unified(*lhs_var, *rhs_var);
            }

            (lhs, rhs) => {
                let span = lhs.span().through(rhs.span());
                let lhs = lhs.to_string(state.text);
                let rhs = rhs.to_string(state.text);
                return err!(state.text, span, "not alpha equivalent\n{lhs}\n{rhs}");
            }
        })
    }

    fn infer_type(&self, state: &mut InterpretState) -> Result<Expr> {
        Ok(match self.beta_reduce(state)? {
            Expr::Star(span) => return err!(state.text, span, "no type for *"),
            Expr::Var(var) => state.find_type(var)?,
            Expr::App(span, f, x) => {
                let f_type = f.infer_type(state)?;
                let x_type = x.clone().infer_type(state)?;
                if let Expr::Forall(_, var, arg, ret) = f_type {
                    arg.is_alpha_equivalent_to(&x_type, state)?;
                    state.push(var, Some(*x), *arg);
                    let ret = ret.beta_reduce(state)?;
                    state.pop(var);
                    ret
                } else {
                    Expr::App(span, Box::new(f_type), Box::new(x_type))
                }
            }
            Expr::Lambda(span, var, arg, ret) => {
                state.push(var, None, *arg.clone());
                let ret_type = ret.infer_type(state)?;
                state.pop(var);
                Expr::Forall(span, var, arg, Box::new(ret_type))
            }
            Expr::Forall(_, var, arg, ret) => {
                state.push(var, None, *arg);
                let ret_type = ret.infer_type(state)?;
                state.pop(var);
                ret_type
            }
        })
    }

    fn substitute(&self, from: Var, to: &Expr) -> Expr {
        match self {
            Expr::Star(span) => Expr::Star(*span),
            Expr::Var(var) => {
                if var.index == from.index {
                    to.clone()
                } else {
                    Expr::Var(*var)
                }
            }
            Expr::App(span, f, x) => Expr::App(
                *span,
                Box::new(f.substitute(from, to)),
                Box::new(x.substitute(from, to)),
            ),
            Expr::Lambda(span, var, arg, ret) => {
                if var.index == from.index {
                    Expr::Lambda(*span, *var, arg.clone(), ret.clone())
                } else {
                    Expr::Lambda(
                        *span,
                        *var,
                        Box::new(arg.substitute(from, to)),
                        Box::new(ret.substitute(from, to)),
                    )
                }
            }
            Expr::Forall(span, var, arg, ret) => {
                if var.index == from.index {
                    Expr::Forall(*span, *var, arg.clone(), ret.clone())
                } else {
                    Expr::Forall(
                        *span,
                        *var,
                        Box::new(arg.substitute(from, to)),
                        Box::new(ret.substitute(from, to)),
                    )
                }
            }
        }
    }

    fn fill_holes_using_value(self, declared_value: &Expr) -> Expr {
        match self {
            Expr::Star(span) => Expr::Star(span),
            Expr::Var(var) => {
                if var.is_hole {
                    declared_value.clone()
                } else {
                    Expr::Var(var)
                }
            }
            Expr::App(span, f, x) => {
                if let Expr::App(_, declared_f, declared_x) = declared_value {
                    Expr::App(
                        span,
                        Box::new(f.fill_holes_using_value(declared_f)),
                        Box::new(x.fill_holes_using_value(declared_x)),
                    )
                } else {
                    Expr::App(span, f, x)
                }
            }
            Expr::Lambda(span, var, arg, ret) => {
                if let Expr::Lambda(_, declared_var, declared_arg, declared_ret) = declared_value {
                    Expr::Lambda(
                        span,
                        var,
                        Box::new(arg.fill_holes_using_value(declared_arg)),
                        Box::new(ret.fill_holes_using_value(
                            &declared_ret.substitute(*declared_var, &Expr::Var(var)),
                        )),
                    )
                } else {
                    Expr::Lambda(span, var, arg, ret)
                }
            }
            Expr::Forall(span, var, arg, ret) => {
                if let Expr::Forall(_, declared_var, declared_arg, declared_ret) = declared_value {
                    Expr::Forall(
                        span,
                        var,
                        Box::new(arg.fill_holes_using_value(declared_arg)),
                        Box::new(ret.fill_holes_using_value(
                            &declared_ret.substitute(*declared_var, &Expr::Var(var)),
                        )),
                    )
                } else {
                    Expr::Forall(span, var, arg, ret)
                }
            }
        }
    }

    fn fill_holes_using_type(self, declared_type: &Expr) -> Expr {
        match self {
            Expr::Star(span) => Expr::Star(span),
            Expr::Var(var) => Expr::Var(var),
            Expr::App(span, f, x) => {
                if let Expr::App(_, declared_f_type, declared_x_type) = declared_type {
                    Expr::App(
                        span,
                        Box::new(f.fill_holes_using_type(declared_f_type)),
                        Box::new(x.fill_holes_using_type(declared_x_type)),
                    )
                } else {
                    Expr::App(span, f, x)
                }
            }
            Expr::Lambda(span, var, arg, ret) => {
                if let Expr::Forall(_, declared_var, declared_arg, declared_ret_type) =
                    declared_type
                {
                    Expr::Lambda(
                        span,
                        var,
                        Box::new(arg.fill_holes_using_value(declared_arg)),
                        Box::new(ret.fill_holes_using_type(
                            &declared_ret_type.substitute(*declared_var, &Expr::Var(var)),
                        )),
                    )
                } else {
                    Expr::Lambda(span, var, arg, ret)
                }
            }
            Expr::Forall(span, var, arg, ret) => Expr::Forall(
                span,
                var,
                arg,
                Box::new(ret.fill_holes_using_type(declared_type)),
            ),
        }
    }
}

#[test]
fn test_typecheck() -> Result<()> {
    fn str_to_expr(text: &str) -> Result<Expr> {
        let tokens = tokenize(text);
        let sexp = sexpify(&tokens, text)?.remove(0);
        parse_expr(sexp, &mut ParseState::new(text))
    }

    fn run_test(text: &str, expected_expr: &str, expected_type: &str) -> Result<()> {
        let actual_expr = str_to_expr(text)?;
        let expected_expr = str_to_expr(expected_expr)?;
        let expected_type = str_to_expr(expected_type)?;

        let mut state = InterpretState::new(text);

        let actual_expr = actual_expr
            .fill_holes_using_type(&expected_type)
            .beta_reduce(&mut state)?;
        let actual_type = actual_expr.clone().infer_type(&mut state)?;

        actual_expr.is_alpha_equivalent_to(&expected_expr, &mut state)?;
        actual_type.is_alpha_equivalent_to(&expected_type, &mut state)?;

        if state.is_empty() {
            Ok(())
        } else {
            panic!("state not empty: {state:#?}")
        }
    }

    assert_eq!(
        run_test("*", "*", "*"),
        Err(String::from("error at 1:1: no type for *\n\n*"))
    );
    run_test("((x : *) => x)", "((x : *) => x)", "*")?;
    run_test("((x : *) -> x)", "((x : *) -> x)", "((x : *) => *)")?;
    run_test("(((x : *) -> x) ((x : *) => x))", "((x : *) => x)", "*")?;

    run_test(
        "(((T : *) (t : T) -> t) ((S : *) => S))",
        "((t : ((S : *) => S)) -> t)",
        "((t : ((S : *) => S)) => ((S : *) => S))",
    )?;

    run_test(
        "((T:*) x -> x)",
        "((T : *) -> ((x : T) -> x))",
        "((T : *) => ((x : T) => T))",
    )?;

    run_test(
        "((T:*) x -> x) ((T:*) x -> x)",
        "((T : *) -> ((x : T) -> x))",
        "((T : *) => ((x : T) => T))",
    )?;

    Ok(())
}

pub fn run(text: &str) -> Result<()> {
    println!();

    let mut state = InterpretState::new(text);
    for action in parse_actions(text)? {
        match action {
            Action::Define(_span, var, typ, val) => {
                let typ = typ.beta_reduce(&mut state)?;
                let val = val.fill_holes_using_type(&typ).beta_reduce(&mut state)?;
                val.infer_type(&mut state)?
                    .is_alpha_equivalent_to(&typ, &mut state)?;
                state.push(var, Some(val), typ);
            }
            Action::Assert(_span, x, y) => {
                let x = x.beta_reduce(&mut state)?;
                let y = y.beta_reduce(&mut state)?;
                let x_type = x.clone().infer_type(&mut state)?;
                let y_type = y.clone().infer_type(&mut state)?;
                x_type.is_alpha_equivalent_to(&y_type, &mut state)?;
                x.is_alpha_equivalent_to(&y, &mut state)?;
            }
        }
    }

    println!("SUCCESS");
    Ok(())
}

#[test]
fn test_run() -> Result<()> {
    run("
define Null : * = ((A:*) => A)

define Unit : *    = ((A:*) A => A)
define unit : Unit = ((A:*) a -> a)
assert unit (unit Unit unit)

define Bool  : *    = ((A:*) A A => A)
define true  : Bool = ((A:*) a _ -> a)
define false : Bool = ((A:*) _ b -> b)

define not : (Bool      => Bool) = (a   -> a Bool false true)
define and : (Bool Bool => Bool) = (a b -> a Bool b false)
define or  : (Bool Bool => Bool) = (a b -> a Bool true b)

assert (and true (or false true)) true

define Nat : *   = ((A:*) A (A => A) => A)
define 0   : Nat = ((A:*) 0 _        -> 0)
define 1   : Nat = ((A:*) 0 1        -> 1 0)
define 2   : Nat = ((A:*) 0 1        -> 1 (1 0))
define 3   : Nat = ((A:*) 0 1        -> 1 (1 (1 0)))

define zero : Nat          = 0
define succ : (Nat => Nat) = (n A 0 1 -> n A (1 0) 1)

assert 3 (succ (succ (succ zero)))
    ")?;

    Ok(())
}
