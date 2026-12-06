use crate::*;

impl Expr {
    fn beta_reduce(&self, var_count: &mut usize) -> Result<Expr> {
        Ok(match self {
            Expr::Star(span) => Expr::Star(*span),
            Expr::Var(var) => Expr::Var(*var),
            Expr::App(span, f, x) => {
                let f = f.beta_reduce(var_count)?;
                let x = x.beta_reduce(var_count)?;
                if let Expr::Fun(_, Fun::Lambda, var, _arg, ret) = f {
                    ret.substitute(var, &x, var_count).beta_reduce(var_count)?
                } else {
                    Expr::App(*span, Box::new(f), Box::new(x))
                }
            }
            Expr::Fun(span, fun, var, arg, ret) => Expr::Fun(
                *span,
                *fun,
                *var,
                Box::new(arg.beta_reduce(var_count)?),
                Box::new(ret.beta_reduce(var_count)?),
            ),
        })
    }
}

struct State<'a> {
    text: &'a str,
    context: Vec<(usize, Expr)>,
    var_count: &'a mut usize,
}

impl std::fmt::Debug for State<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.debug_struct("State")
            .field("context", &self.context)
            .finish()
    }
}

impl<'a> State<'a> {
    fn new(text: &'a str, var_count: &'a mut usize) -> State<'a> {
        State {
            text,
            context: Vec::new(),
            var_count,
        }
    }

    fn push(&mut self, var: Var, typ: Expr) {
        if let Some(index) = var.index {
            self.context.push((index, typ));
        }
    }

    fn pop(&mut self, var: Var) {
        if let Some(index) = var.index {
            let Some((key, _typ)) = self.context.pop() else {
                panic!("bug: nothing to pop")
            };
            assert_eq!(key, index, "bug: did not pop the right variable");
        }
    }

    fn find(&self, var: Var) -> Result<Expr> {
        for (key, typ) in self.context.iter().rev() {
            if var.index == Some(*key) {
                return Ok(typ.clone());
            }
        }
        err!(self.text, var.span, "could not find type for {var}")
    }
}

impl Expr {
    fn infer_type_(self, state: &mut State) -> Result<Expr> {
        Ok(match self {
            Expr::Star(span) => Expr::Star(span), // !!!
            Expr::Var(var) => state.find(var)?,
            Expr::App(span, f, x) => {
                let f_type = f.infer_type_(state)?;
                let x_type = x.clone().infer_type_(state)?;
                if let Expr::Fun(_, Fun::Forall, var, arg, ret) = f_type {
                    arg.is_alpha_equivalent_to(x_type, state.text, state.var_count)?;
                    ret.substitute(var, &x, state.var_count)
                        .beta_reduce(state.var_count)?
                } else {
                    Expr::App(span, Box::new(f_type), Box::new(x_type))
                }
            }
            Expr::Fun(span, Fun::Lambda, var, arg, ret) => {
                state.push(var, *arg.clone());
                let ret_type = ret.infer_type_(state)?;
                state.pop(var);
                Expr::Fun(span, Fun::Forall, var, arg, Box::new(ret_type))
            }
            Expr::Fun(_, Fun::Forall, var, arg, ret) => {
                state.push(var, *arg);
                let ret_type = ret.infer_type_(state)?;
                state.pop(var);
                ret_type
            }
        })
    }

    fn infer_type(&self, text: &str, var_count: &mut usize) -> Result<Expr> {
        self.beta_reduce(var_count)?
            .infer_type_(&mut State::new(text, var_count))
    }

    fn fill_holes_using_value(self, declared_value: &Expr, var_count: &mut usize) -> Expr {
        match self {
            Expr::Star(span) => Expr::Star(span),
            Expr::Var(var) => {
                if var.index.is_none() {
                    declared_value.clone()
                } else {
                    Expr::Var(var)
                }
            }
            Expr::App(span, f, x) => {
                if let Expr::App(_, declared_f, declared_x) = declared_value {
                    Expr::App(
                        span,
                        Box::new(f.fill_holes_using_value(declared_f, var_count)),
                        Box::new(x.fill_holes_using_value(declared_x, var_count)),
                    )
                } else {
                    Expr::App(span, f, x)
                }
            }
            Expr::Fun(span, fun, var, arg, ret) => {
                if let Expr::Fun(_, declared_fun, declared_var, declared_arg, declared_ret) =
                    declared_value
                    && fun == *declared_fun
                {
                    Expr::Fun(
                        span,
                        fun,
                        var,
                        Box::new(arg.fill_holes_using_value(declared_arg, var_count)),
                        Box::new(ret.fill_holes_using_value(
                            &declared_ret.clone().substitute(
                                *declared_var,
                                &Expr::Var(var),
                                var_count,
                            ),
                            var_count,
                        )),
                    )
                } else {
                    Expr::Fun(span, fun, var, arg, ret)
                }
            }
        }
    }

    fn fill_holes_using_type(self, declared_type: &Expr, var_count: &mut usize) -> Expr {
        match self {
            Expr::Star(span) => Expr::Star(span),
            Expr::Var(var) => Expr::Var(var),
            Expr::App(span, f, x) => {
                if let Expr::App(_, declared_f_type, declared_x_type) = declared_type {
                    Expr::App(
                        span,
                        Box::new(f.fill_holes_using_type(declared_f_type, var_count)),
                        Box::new(x.fill_holes_using_type(declared_x_type, var_count)),
                    )
                } else {
                    Expr::App(span, f, x)
                }
            }
            Expr::Fun(span, Fun::Lambda, var, arg, ret) => {
                if let Expr::Fun(_, Fun::Forall, declared_var, declared_arg, declared_ret_type) =
                    declared_type
                {
                    Expr::Fun(
                        span,
                        Fun::Lambda,
                        var,
                        Box::new(arg.fill_holes_using_value(declared_arg, var_count)),
                        Box::new(ret.fill_holes_using_type(
                            &declared_ret_type.clone().substitute(
                                *declared_var,
                                &Expr::Var(var),
                                var_count,
                            ),
                            var_count,
                        )),
                    )
                } else {
                    Expr::Fun(span, Fun::Lambda, var, arg, ret)
                }
            }
            Expr::Fun(span, Fun::Forall, var, arg, ret) => Expr::Fun(
                span,
                Fun::Forall,
                var,
                arg,
                Box::new(ret.fill_holes_using_type(declared_type, var_count)),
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

        let mut var_count = 1 << 10;

        let actual_expr = actual_expr
            .fill_holes_using_type(&expected_type, &mut var_count)
            .beta_reduce(&mut var_count)?;
        let actual_type = actual_expr.clone().infer_type(text, &mut var_count)?;

        actual_expr.is_alpha_equivalent_to(expected_expr, text, &mut var_count)?;
        actual_type.is_alpha_equivalent_to(expected_type, text, &mut var_count)?;

        Ok(())
    }

    run_test("*", "*", "*")?;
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

    let mut defined = Vec::new();
    let (actions, mut var_count) = parse_actions(text)?;
    for mut action in actions {
        for (key, val) in &defined {
            action = action.substitute(*key, val, &mut var_count);
        }

        match action {
            Action::Define(_span, var, typ, val) => {
                let typ = typ.beta_reduce(&mut var_count)?;
                let val = val
                    .fill_holes_using_type(&typ, &mut var_count)
                    .beta_reduce(&mut var_count)?;
                val.infer_type(text, &mut var_count)?
                    .is_alpha_equivalent_to(typ, text, &mut var_count)?;
                defined.push((var, val));
            }
            Action::Assert(_span, x, y) => {
                let x = x.beta_reduce(&mut var_count)?;
                let y = y.beta_reduce(&mut var_count)?;
                let x_type = x.clone().infer_type(text, &mut var_count)?;
                let y_type = y.clone().infer_type(text, &mut var_count)?;
                x_type.is_alpha_equivalent_to(y_type, text, &mut var_count)?;
                x.is_alpha_equivalent_to(y, text, &mut var_count)?;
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
