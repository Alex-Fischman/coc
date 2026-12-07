use crate::*;

impl Expr {
    fn free_vars(&self, bound: &mut Vec<usize>, out: &mut HashSet<usize>) {
        match self {
            Expr::Star(_) => {}
            Expr::Var(var) => {
                if let Some(index) = var.index
                    && !bound.contains(&index)
                {
                    out.insert(index);
                }
            }
            Expr::App(_, f, x) => {
                f.free_vars(bound, out);
                x.free_vars(bound, out);
            }
            Expr::Fun(_, _, var, arg, ret) => {
                arg.free_vars(bound, out);

                if let Some(index) = var.index {
                    bound.push(index);
                    ret.free_vars(bound, out);
                    bound.pop();
                } else {
                    ret.free_vars(bound, out);
                }
            }
        }
    }
}

impl Expr {
    fn substitute_(
        self,
        from: Var,
        to: &Expr,
        free_vars: &HashSet<usize>,
        state: &mut State,
    ) -> Expr {
        let Some(index) = from.index else {
            return self;
        };

        match self {
            Expr::Star(span) => Expr::Star(span),
            Expr::Var(var) => {
                if var.index == Some(index) {
                    to.clone()
                } else {
                    Expr::Var(var)
                }
            }
            Expr::App(span, f, x) => Expr::App(
                span,
                Box::new(f.substitute_(from, to, free_vars, state)),
                Box::new(x.substitute_(from, to, free_vars, state)),
            ),
            Expr::Fun(span, fun, var, arg, ret) => {
                if var.index == Some(index) {
                    Expr::Fun(span, fun, var, arg, ret)
                } else if let Some(index) = var.index
                    && free_vars.contains(&index)
                {
                    let fresh = Var {
                        index: Some(state.var_count),
                        ..var
                    };
                    state.var_count += 1;
                    let ret = ret.substitute(var, &Expr::Var(fresh), state);
                    Expr::Fun(
                        span,
                        fun,
                        fresh,
                        Box::new(arg.substitute_(from, to, free_vars, state)),
                        Box::new(ret.substitute_(from, to, free_vars, state)),
                    )
                } else {
                    Expr::Fun(
                        span,
                        fun,
                        var,
                        Box::new(arg.substitute_(from, to, free_vars, state)),
                        Box::new(ret.substitute_(from, to, free_vars, state)),
                    )
                }
            }
        }
    }

    pub fn substitute(self, from: Var, to: &Expr, state: &mut State) -> Expr {
        let mut free_vars = HashSet::new();
        to.free_vars(&mut Vec::new(), &mut free_vars);
        self.substitute_(from, to, &free_vars, state)
    }
}

impl Action {
    pub fn substitute(self, from: Var, to: &Expr, state: &mut State) -> Action {
        match self {
            Action::Define(span, var, typ, val) => {
                if let Some(index) = var.index {
                    let mut free_vars = HashSet::new();
                    to.free_vars(&mut Vec::new(), &mut free_vars);
                    assert!(
                        !free_vars.contains(&index),
                        "!!!!\ndefine {var} : {typ} = {val}\n{from}\n{to}"
                    );
                }
                Action::Define(
                    span,
                    var,
                    typ.substitute(from, to, state),
                    val.substitute(from, to, state),
                )
            }
            Action::Assert(span, x, y) => Action::Assert(
                span,
                x.substitute(from, to, state),
                y.substitute(from, to, state),
            ),
        }
    }
}

impl Expr {
    pub fn is_alpha_equivalent_to(&self, other: Expr, state: &mut State) -> Result<()> {
        Ok(match (self, other) {
            (Expr::Star(_), Expr::Star(_)) => {}

            (Expr::Var(lhs_var), Expr::Var(rhs_var)) if lhs_var.index == rhs_var.index => {}

            (Expr::App(_, lhs_f, lhs_x), Expr::App(_, rhs_f, rhs_x)) => {
                lhs_f.is_alpha_equivalent_to(*rhs_f, state)?;
                lhs_x.is_alpha_equivalent_to(*rhs_x, state)?;
            }

            (
                Expr::Fun(_, _, lhs_var, lhs_arg, lhs_ret),
                Expr::Fun(_, _, rhs_var, rhs_arg, rhs_ret),
            ) => {
                lhs_arg.is_alpha_equivalent_to(*rhs_arg, state)?;
                lhs_ret.is_alpha_equivalent_to(
                    rhs_ret.substitute(rhs_var, &Expr::Var(*lhs_var), state),
                    state,
                )?;
            }

            (lhs, rhs) => {
                return err!(
                    state.text,
                    lhs.span(),
                    rhs.span(),
                    "not alpha equivalent\n{lhs}\n{rhs}"
                );
            }
        })
    }
}
