use crate::*;

impl Expr {
    fn beta_reduce(&self, state: &mut State) -> Result<Expr> {
        Ok(match self {
            Expr::Star(span) => Expr::Star(*span),
            Expr::Var(var) => Expr::Var(*var),
            Expr::App(span, f, x) => {
                let f = f.beta_reduce(state)?;
                let x = x.beta_reduce(state)?;
                if let Expr::Fun(_, Fun::Lambda, var, _arg, ret) = f {
                    ret.substitute(var, &x, state).beta_reduce(state)?
                } else {
                    Expr::App(*span, Box::new(f), Box::new(x))
                }
            }
            Expr::Fun(span, fun, var, arg, ret) => Expr::Fun(
                *span,
                *fun,
                *var,
                Box::new(arg.beta_reduce(state)?),
                Box::new(ret.beta_reduce(state)?),
            ),
        })
    }
}

impl State<'_> {
    fn push_type(&mut self, var: Var, typ: Expr) {
        if let Some(index) = var.index {
            self.context.push((index, typ));
        }
    }

    fn pop_type(&mut self, var: Var) {
        if let Some(index) = var.index {
            let Some((key, _typ)) = self.context.pop() else {
                panic!("bug: nothing to pop")
            };
            assert_eq!(key, index, "bug: did not pop the right variable");
        }
    }

    fn find_type(&self, var: Var) -> Result<Expr> {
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
            Expr::Var(var) => state.find_type(var)?,
            Expr::App(span, f, x) => {
                let f_type = f.infer_type_(state)?;
                let x_type = x.clone().infer_type_(state)?;
                if let Expr::Fun(_, Fun::Forall, var, arg, ret) = f_type {
                    arg.is_alpha_equivalent_to(x_type, state)?;
                    ret.substitute(var, &x, state).beta_reduce(state)?
                } else {
                    Expr::App(span, Box::new(f_type), Box::new(x_type))
                }
            }
            Expr::Fun(span, Fun::Lambda, var, arg, ret) => {
                state.push_type(var, *arg.clone());
                let ret_type = ret.infer_type_(state)?;
                state.pop_type(var);
                Expr::Fun(span, Fun::Forall, var, arg, Box::new(ret_type))
            }
            Expr::Fun(_, Fun::Forall, var, arg, ret) => {
                state.push_type(var, *arg);
                let ret_type = ret.infer_type_(state)?;
                state.pop_type(var);
                ret_type
            }
        })
    }

    fn infer_type(&self, state: &mut State) -> Result<Expr> {
        self.beta_reduce(state)?.infer_type_(state)
    }

    fn fill_holes_using_value(self, declared_value: &Expr, state: &mut State) -> Expr {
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
                        Box::new(f.fill_holes_using_value(declared_f, state)),
                        Box::new(x.fill_holes_using_value(declared_x, state)),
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
                        Box::new(arg.fill_holes_using_value(declared_arg, state)),
                        Box::new(
                            ret.fill_holes_using_value(
                                &declared_ret.clone().substitute(
                                    *declared_var,
                                    &Expr::Var(var),
                                    state,
                                ),
                                state,
                            ),
                        ),
                    )
                } else {
                    Expr::Fun(span, fun, var, arg, ret)
                }
            }
        }
    }

    fn fill_holes_using_type(self, declared_type: &Expr, state: &mut State) -> Expr {
        match self {
            Expr::Star(span) => Expr::Star(span),
            Expr::Var(var) => Expr::Var(var),
            Expr::App(span, f, x) => {
                if let Expr::App(_, declared_f_type, declared_x_type) = declared_type {
                    Expr::App(
                        span,
                        Box::new(f.fill_holes_using_type(declared_f_type, state)),
                        Box::new(x.fill_holes_using_type(declared_x_type, state)),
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
                        Box::new(arg.fill_holes_using_value(declared_arg, state)),
                        Box::new(ret.fill_holes_using_type(
                            &declared_ret_type.clone().substitute(
                                *declared_var,
                                &Expr::Var(var),
                                state,
                            ),
                            state,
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
                Box::new(ret.fill_holes_using_type(declared_type, state)),
            ),
        }
    }
}

#[test]
fn test_typecheck() -> Result<()> {
    fn str_to_expr(state: &mut State) -> Result<Expr> {
        let tokens = tokenize(state.text);
        let sexp = sexpify(&tokens, state.text)?.remove(0);
        parse_expr(sexp, state)
    }

    fn run_test(text: &str, expected_expr: &str, expected_type: &str) -> Result<()> {
        let mut state = State::new(text);
        let actual_expr = str_to_expr(&mut state)?;
        let expected_expr = str_to_expr(&mut State::new(expected_expr))?;
        let expected_type = str_to_expr(&mut State::new(expected_type))?;

        // TODO: parse sexps from the same string, then remove this hack
        state.var_count = 1 << 10;

        let actual_expr = actual_expr
            .fill_holes_using_type(&expected_type, &mut state)
            .beta_reduce(&mut state)?;
        let actual_type = actual_expr.clone().infer_type(&mut state)?;

        actual_expr.is_alpha_equivalent_to(expected_expr, &mut state)?;
        actual_type.is_alpha_equivalent_to(expected_type, &mut state)?;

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

    let mut state = State::new(text);
    let mut defined = Vec::new();
    for mut action in parse_actions(&mut state)? {
        for (key, val) in &defined {
            action = action.substitute(*key, val, &mut state);
        }

        match action {
            Action::Define(_span, var, typ, val) => {
                let typ = typ.beta_reduce(&mut state)?;
                let val = val
                    .fill_holes_using_type(&typ, &mut state)
                    .beta_reduce(&mut state)?;
                val.infer_type(&mut state)?
                    .is_alpha_equivalent_to(typ, &mut state)?;
                defined.push((var, val));
            }
            Action::Assert(_span, x, y) => {
                let x = x.beta_reduce(&mut state)?;
                let y = y.beta_reduce(&mut state)?;
                let x_type = x.clone().infer_type(&mut state)?;
                let y_type = y.clone().infer_type(&mut state)?;
                x_type.is_alpha_equivalent_to(y_type, &mut state)?;
                x.is_alpha_equivalent_to(y, &mut state)?;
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
