/-
Knots that are closures of braids which differ deep in the pure braid group.
-/
import Canon.Braid.Closure
import Canon.Braid.Pure
import Mathlib.GroupTheory.Nilpotent

/-!
# Closed braids that differ by a pure braid

Stanford described the relation between knots that no Vassiliev invariant of order at most `n` tells
apart by closed braids: the knots are the closures of two braids which differ by an element of the
lower central series of the pure braid group.

## Main definition

* `Published3.Braid.ClosureGammaEquivalent n K₁ K₂`: the knots `K₁` and `K₂` are the closures of two
  braids that differ by an element of the `(n + 1)`-st term of the series.
-/

open scoped Manifold

namespace Published3.Braid

open _root_.Braid

/-- The knots `K₁` and `K₂` are presented as two closed braids that differ only by an element of the
`(n + 1)`-st term `γ_{n+1} P_m` of the lower central series of the pure braid group: there are a
braid `b` on some number `m` of strands and a pure braid `p` in `γ_{n+1} P_m` such that `K₁` is the
closure of `b` and `K₂` is the closure of `p * b`.

See more: habiro-claspers p.2
Convention: the series starts with `γ_1 P_m = P_m`, which is the term `0` of Mathlib's `Subgroup.lowerCentralSeries`; knots are taken in `ℝ³`. -/
def ClosureGammaEquivalent (n : ℕ)
    (K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∃ (m : ℕ) (b p : BraidGroup m), p ∈ (PureBraidGroup m).lowerCentralSeries n ∧
    IsClosure b K₁ ∧ IsClosure (p * b) K₂

end Published3.Braid
