import Canon.RingTheory.Frobenius.Form

namespace FrobeniusForm

variable {B : Type*} {A : Type*} [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

/-- `t̂(a)(a') = t(a' a)`: the bijection `dualEquiv` of a Frobenius form `t`, evaluated. -/
theorem dualEquiv_apply (t : FrobeniusForm B A) (a a' : A) :
    t.dualEquiv a a' = t.toLinearMap (a' * a) :=
  rfl

end FrobeniusForm
