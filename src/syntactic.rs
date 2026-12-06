use crate::*;

impl Expr {
    fn free_vars(&self) -> HashSet<usize> {
        match self {
            Expr::Star(_) => HashSet::new(),
            Expr::Var(Var { index: None, .. }) => HashSet::new(),
            Expr::Var(Var {
                index: Some(index), ..
            }) => HashSet::from([*index]),
            Expr::App(_, f, x) => f.free_vars().union(&x.free_vars()).copied().collect(),
            Expr::Fun(_, _, var, arg, ret) => {
                let mut ret_vars = ret.free_vars();
                if let Some(index) = var.index {
                    ret_vars.remove(&index);
                }
                arg.free_vars().union(&ret_vars).copied().collect()
            }
        }
    }
}

struct Substitution<'a> {
    from: Var,
    to: &'a Expr,
    free_vars: HashSet<usize>,
    var_count: &'a mut usize,
}

impl Expr {
    fn substitute_(self, state: &mut Substitution) -> Expr {
        let Some(index) = state.from.index else {
            return self;
        };

        match self {
            Expr::Star(span) => Expr::Star(span),
            Expr::Var(var) => {
                if var.index == Some(index) {
                    state.to.clone()
                } else {
                    Expr::Var(var)
                }
            }
            Expr::App(span, f, x) => Expr::App(
                span,
                Box::new(f.substitute_(state)),
                Box::new(x.substitute_(state)),
            ),
            Expr::Fun(span, fun, var, arg, ret) => {
                if var.index == Some(index) {
                    Expr::Fun(span, fun, var, arg, ret)
                } else if let Some(index) = var.index
                    && state.free_vars.contains(&index)
                {
                    let fresh = Var {
                        index: Some(*state.var_count),
                        ..var
                    };
                    *state.var_count += 1;
                    let ret = ret.substitute(var, &Expr::Var(fresh), state.var_count);
                    Expr::Fun(
                        span,
                        fun,
                        fresh,
                        Box::new(arg.substitute_(state)),
                        Box::new(ret.substitute_(state)),
                    )
                } else {
                    Expr::Fun(
                        span,
                        fun,
                        var,
                        Box::new(arg.substitute_(state)),
                        Box::new(ret.substitute_(state)),
                    )
                }
            }
        }
    }

    pub fn substitute(self, from: Var, to: &Expr, var_count: &mut usize) -> Expr {
        self.substitute_(&mut Substitution {
            from,
            to,
            free_vars: to.free_vars(),
            var_count,
        })
    }
}

impl Action {
    pub fn substitute(self, from: Var, to: &Expr, var_count: &mut usize) -> Action {
        match self {
            Action::Define(span, var, typ, val) => {
                if let Some(index) = var.index {
                    assert!(
                        !to.free_vars().contains(&index),
                        "!!!!\ndefine {var} : {typ} = {val}\n{from}\n{to}"
                    );
                }
                Action::Define(
                    span,
                    var,
                    typ.substitute(from, to, var_count),
                    val.substitute(from, to, var_count),
                )
            }
            Action::Assert(span, x, y) => Action::Assert(
                span,
                x.substitute(from, to, var_count),
                y.substitute(from, to, var_count),
            ),
        }
    }
}

impl Expr {
    pub fn is_alpha_equivalent_to(
        &self,
        other: Expr,
        text: &str,
        var_count: &mut usize,
    ) -> Result<()> {
        Ok(match (self, other) {
            (Expr::Star(_), Expr::Star(_)) => {}

            (Expr::Var(lhs_var), Expr::Var(rhs_var)) if lhs_var.index == rhs_var.index => {}

            (Expr::App(_, lhs_f, lhs_x), Expr::App(_, rhs_f, rhs_x)) => {
                lhs_f.is_alpha_equivalent_to(*rhs_f, text, var_count)?;
                lhs_x.is_alpha_equivalent_to(*rhs_x, text, var_count)?;
            }

            (
                Expr::Fun(_, _, lhs_var, lhs_arg, lhs_ret),
                Expr::Fun(_, _, rhs_var, rhs_arg, rhs_ret),
            ) => {
                lhs_arg.is_alpha_equivalent_to(*rhs_arg, text, var_count)?;
                lhs_ret.is_alpha_equivalent_to(
                    rhs_ret.substitute(rhs_var, &Expr::Var(*lhs_var), var_count),
                    text,
                    var_count,
                )?;
            }

            (lhs, rhs) => {
                return err!(
                    text,
                    lhs.span(),
                    rhs.span(),
                    "not alpha equivalent\n{lhs}\n{rhs}"
                );
            }
        })
    }
}
