use crate::*;

impl Expr {
    pub fn substitute(self, from: Var, to: &Expr) -> Expr {
        let Some(index) = from.index else { return self };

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
                Box::new(f.substitute(from, to)),
                Box::new(x.substitute(from, to)),
            ),
            Expr::Lambda(span, var, arg, ret) => {
                if var.index == Some(index) {
                    Expr::Lambda(span, var, arg, ret)
                } else {
                    Expr::Lambda(
                        span,
                        var,
                        Box::new(arg.substitute(from, to)),
                        Box::new(ret.substitute(from, to)),
                    )
                }
            }
            Expr::Forall(span, var, arg, ret) => {
                if var.index == Some(index) {
                    Expr::Forall(span, var, arg, ret)
                } else {
                    Expr::Forall(
                        span,
                        var,
                        Box::new(arg.substitute(from, to)),
                        Box::new(ret.substitute(from, to)),
                    )
                }
            }
        }
    }
}

impl Action {
    pub fn substitute(self, from: Var, to: &Expr) -> Action {
        match self {
            Action::Define(span, var, typ, val) => Action::Define(
                span,
                var,
                typ.substitute(from, to),
                val.substitute(from, to),
            ),
            Action::Assert(span, x, y) => {
                Action::Assert(span, x.substitute(from, to), y.substitute(from, to))
            }
        }
    }
}

impl Expr {
    pub fn is_alpha_equivalent_to(&self, other: Expr, text: &str) -> Result<()> {
        Ok(match (self, other) {
            (Expr::Star(_), Expr::Star(_)) => {}

            (Expr::Var(lhs_var), Expr::Var(rhs_var)) if lhs_var.index == rhs_var.index => {}

            (Expr::App(_, lhs_f, lhs_x), Expr::App(_, rhs_f, rhs_x)) => {
                lhs_f.is_alpha_equivalent_to(*rhs_f, text)?;
                lhs_x.is_alpha_equivalent_to(*rhs_x, text)?;
            }

            (
                Expr::Lambda(_, lhs_var, lhs_arg, lhs_ret),
                Expr::Lambda(_, rhs_var, rhs_arg, rhs_ret),
            )
            | (
                Expr::Forall(_, lhs_var, lhs_arg, lhs_ret),
                Expr::Forall(_, rhs_var, rhs_arg, rhs_ret),
            ) => {
                lhs_arg.is_alpha_equivalent_to(*rhs_arg, text)?;
                lhs_ret.is_alpha_equivalent_to(
                    rhs_ret.substitute(rhs_var, &Expr::Var(*lhs_var)),
                    text,
                )?;
            }

            (lhs, rhs) => {
                return err!(
                    text,
                    lhs.span(),
                    rhs.span(),
                    "not alpha equivalent\n{lhs:?}\n{rhs:?}"
                );
            }
        })
    }
}
