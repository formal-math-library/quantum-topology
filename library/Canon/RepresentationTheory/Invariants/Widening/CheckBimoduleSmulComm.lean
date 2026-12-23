import Canon.RepresentationTheory.Invariants
import Mathlib.Algebra.Module.Bimodule

namespace BimoduleAgreement

/-- In an `(A, B)`-bimodule `T`, encoded as a left `A`-module and a left `Bᵐᵒᵖ`-module whose
actions commute, the left and right actions commute: `(at)b = a(tb)` for all `a ∈ A`, `b ∈ B`,
`t ∈ T`, the right action `t b` being `MulOpposite.op b • t`.
Catalogue: rt-def-bimodule. -/
theorem bimodule_smul_comm {A B T : Type*} [Semiring A] [Semiring B] [AddCommMonoid T]
    [Module A T] [Module Bᵐᵒᵖ T] [SMulCommClass A Bᵐᵒᵖ T] (a : A) (b : B) (t : T) :
    MulOpposite.op b • (a • t) = a • (MulOpposite.op b • t) :=
  (smul_comm a (MulOpposite.op b) t).symm

end BimoduleAgreement
