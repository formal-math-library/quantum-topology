import Canon.Published5.FilteredAlgebra
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Filtered bialgebras and filtered bases

## Main definitions

* `Published5.IsFilteredBialgebra F`: the filtration `F` of a bialgebra, decreasing or increasing,
  makes it a filtered algebra and a filtered coalgebra.
* `Published5.weightFiltration b w`: the decreasing filtration of a vector space by the weights `w`
  of the vectors of a basis `b`.
* `Published5.IsFilteredBasis b w`: the basis `b` with the weights `w` makes a bialgebra a filtered
  bialgebra, with a counit that respects the weights.
-/

universe u v w

namespace Published5

/-- A **filtered bialgebra**: the bialgebra `A` over the field `K` with a filtration `F`, decreasing
or increasing, that makes it a filtered algebra and a filtered coalgebra.  As in the source, nothing
is asked of the counit.  So for a decreasing filtration the associated graded space need not be a
bialgebra, and the linear forms that vanish on some step need not form one, as the counit, their
unit, may be missing: the powers of `X` filter the polynomials in `X`, with `X` group-like, and
there the counit is `1` on every power.  `Published5.HasFilteredCounit` excludes this.

See more: cdm-vassiliev-book p.477 -/
class IsFilteredBialgebra {K : Type u} {A : Type v} [Field K] [Ring A] [Bialgebra K A]
    (F : VectorSpaceFiltration K A) : Prop extends IsFilteredAlgebra F, IsFilteredCoalgebra F

/-- The **weight filtration** of a vector space `A` with a basis `b` whose vectors have weights
`w`: its step `n` is spanned by the basis vectors of weight at least `n`.  This is the canonical
decreasing filtration of the vector space `A`, graded by the weights.

See more: cdm-vassiliev-book p.476 -/
def weightFiltration {K : Type u} {A : Type v} {ι : Type w} [Field K] [AddCommGroup A]
    [Module K A] (b : Module.Basis ι K A) (w : ι → ℕ) : DecreasingFiltration K A where
  toFun n := Submodule.span K (b '' {i | n ≤ w i})
  zero_eq_top := by
    simp only [Nat.zero_le, Set.ofPred_true, Set.image_univ, b.span_eq]
  antitone _ _ h := Submodule.span_mono (Set.image_mono fun _ hi => h.trans hi)

/-- The basis `b` of the bialgebra `A`, whose vectors have weights `w`, is called filtered if all
operations of `A` respect the weights: the weight filtration makes `A` a filtered bialgebra, and the
counit vanishes on the vectors of positive weight.  The source asks the latter only of graded
coalgebras; without it the associated graded space of `A` need not be a bialgebra. -/
structure IsFilteredBasis {K : Type u} {A : Type v} {ι : Type w} [Field K] [Ring A] [Bialgebra K A]
    (b : Module.Basis ι K A) (w : ι → ℕ) : Prop
    extends IsFilteredBialgebra (.decreasing (weightFiltration b w)) where
  /-- The counit vanishes on the vectors of positive weight. -/
  counit_eq_zero : ∀ i, 0 < w i → Coalgebra.counit (R := K) (b i) = 0

end Published5
