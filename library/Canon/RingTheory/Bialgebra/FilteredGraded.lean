import Canon.Algebra.Module.GradedModule.FilteredVectorSpace
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

open TensorProduct

universe u v w

namespace Submodule

variable {R : Type u} {A : Type v} {ι : Type w} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [Add ι]

/-- For a family `𝒜` of submodules of `A`, the degree `n` submodule of `A ⊗ A` it induces: the span
of the pure tensors `a ⊗ b` with `a ∈ 𝒜 p`, `b ∈ 𝒜 q` and `p + q = n`. -/
def tensorAntidiagonal (𝒜 : ι → Submodule R A) (n : ι) : Submodule R (A ⊗[R] A) :=
  ⨆ (pq : ι × ι) (_ : pq.1 + pq.2 = n), map₂ (TensorProduct.mk R A A) (𝒜 pq.1) (𝒜 pq.2)

end Submodule

namespace DecreasingFiltration

variable {K : Type u} {A : Type v} [Field K]

section Algebra

variable [Ring A] [Algebra K A]

/-- A decreasing filtration of an algebra `A` is compatible with the product, so that `A` becomes
a filtered algebra: the unit has filtration degree `0`, and filtration degrees add under the
product. -/
structure IsAlgebraFiltration (F : DecreasingFiltration K A) : Prop where
  /-- The unit lies in `A₀`. -/
  one_mem : (1 : A) ∈ F 0
  /-- The product sends `Aₚ × A_q` into `A_{p+q}`. -/
  mul_le : ∀ p q, F p * F q ≤ F (p + q)

end Algebra

section Coalgebra

variable [AddCommGroup A] [Module K A] [Coalgebra K A]

/-- A decreasing filtration of a coalgebra `A` is compatible with the coproduct, so that `A` becomes
a filtered coalgebra: the coproduct carries degree `n` into the degree `n` part
`Submodule.tensorAntidiagonal` of `A ⊗ A`. As in the source, nothing is asked of the counit. So the
associated graded space need not be a coalgebra: the powers of `X` filter the polynomials in `X`,
with `X` group-like, and there the counit is `1` on every power. That it vanishes on `A₁` is the
further condition `Published5.HasFilteredCounit`. -/
structure IsCoalgebraFiltration (F : DecreasingFiltration K A) : Prop where
  /-- The coproduct sends `Aₙ` into `∑_{p+q=n} Aₚ ⊗ A_q`. -/
  comul_mem : ∀ n, ∀ a ∈ F n, Coalgebra.comul (R := K) a ∈ Submodule.tensorAntidiagonal (⇑F) n

end Coalgebra

section Bialgebra

variable [Ring A] [Bialgebra K A]

/-- A decreasing filtration of a bialgebra that makes it both a filtered algebra and a filtered
coalgebra: product, unit and coproduct respect it. As in the source, nothing is asked of the counit.
So the counit need not vanish on any `Aₖ`, as in the example of `IsCoalgebraFiltration`, and the
functionals that vanish on some `Aₖ` then form no bialgebra: the counit, their unit, is missing.
`Published5.HasFilteredCounit` excludes this.

See more: standard textbooks
See more: cdm-vassiliev-book p.477 -/
structure IsBialgebraFiltration (F : DecreasingFiltration K A) : Prop where
  /-- The filtration is compatible with the algebra structure. -/
  isAlgebraFiltration : F.IsAlgebraFiltration
  /-- The filtration is compatible with the coalgebra structure. -/
  isCoalgebraFiltration : F.IsCoalgebraFiltration

end Bialgebra

end DecreasingFiltration

variable {R : Type u} {A : Type v} {ι : Type w} [CommSemiring R] [DecidableEq ι] [AddMonoid ι]

/-- A graded coalgebra: a decomposition of a coalgebra into submodules indexed by an additive
monoid, preserved by the coproduct, with counit zero outside degree `0`. -/
class GradedCoalgebra [AddCommMonoid A] [Module R A] [Coalgebra R A] (𝒜 : ι → Submodule R A)
    extends DirectSum.Decomposition 𝒜 where
  /-- The coproduct sends `𝒜 n` into `∑_{k+l=n} 𝒜 k ⊗ 𝒜 l`. -/
  comul_mem : ∀ n, ∀ a ∈ 𝒜 n, Coalgebra.comul (R := R) a ∈ Submodule.tensorAntidiagonal 𝒜 n
  /-- The counit vanishes on `𝒜 k` for `k ≠ 0`. -/
  counit_eq_zero : ∀ k, k ≠ 0 → ∀ a ∈ 𝒜 k, Coalgebra.counit (R := R) a = 0

/-- A graded bialgebra: a bialgebra `A` with one grading `A = ⨁ᵢ 𝒜 i` which makes it both a graded
algebra (Mathlib's `GradedAlgebra 𝒜`, that is `GradedRing 𝒜`) and a graded coalgebra.

See more: standard textbooks
See more: cdm-vassiliev-book p.477
Convention: degrees lie in any additive monoid and the ground ring is any commutative semiring; degrees in `ℕ` over a field are the source's case, and the counit then vanishes in positive degree. -/
class GradedBialgebra [Semiring A] [Bialgebra R A] (𝒜 : ι → Submodule R A)
    extends GradedRing 𝒜, GradedCoalgebra 𝒜
