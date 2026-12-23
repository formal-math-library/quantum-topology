/-
Statement of the volume conjecture (Kashaev's form) for the knot `5_2`.
-/
import Canon.Hyperbolic.Volume
import Canon.Kashaev.OfLink
import Canon.Knot.Complement
import Canon.Knot.Hyperbolic
import Canon.Knot.SmallTwistKnots
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The volume conjecture for the knot `5_2`: statement

The knot `5_2` is hyperbolic, and the growth rate of its Kashaev invariants is the hyperbolic
volume of its complement.

The knot is a smooth knot `K` in the 3-sphere, the unit sphere of `ℝ⁴`, that is the knot `5_2`
in the sense of `Knot.IsFiveTwo`; its Kashaev invariant `⟨K⟩_N` is `Kashaev.ofLink K N`.

* `VolumeConjecture.volumeConjecture_fiveTwo`: `K` is hyperbolic and `2π log |⟨K⟩_N| / N` tends
  to the hyperbolic volume of the complement of `K`.
-/

open scoped Manifold

namespace VolumeConjecture

/-- **Volume conjecture for the knot `5_2`.** Let `K` be the knot `5_2` in the 3-sphere and let
`⟨K⟩_N` be its Kashaev invariant.  Then `K` is a hyperbolic knot, and `2π log |⟨K⟩_N| / N` tends
to the hyperbolic volume of the complement of `K` as `N → ∞`.  In detail: `K` is hyperbolic, the
numbers `⟨K⟩_N` are nonzero for all large `N`, and `2π log |⟨K⟩_N| / N` converges to the volume.

Catalogue: qt-thm-volume-conjecture-holds-for-the-5-2-knot
Convention: K is a smooth knot in S³, the unit sphere of ℝ⁴, that is the knot 5_2 (either mirror image, as in the knot table); ⟨K⟩_N is Kashaev.ofLink K N, nonzero for large N; the volume is finite, K being hyperbolic, and read as a real.
First proved or stated (we believe): Kashaev, Yokota (unpublished preprint, by 2011), On the volume conjecture for the knot 5_2; Ohtsuki (2016), On the asymptotic expansion of the Kashaev invariant of the 5_2 knot. -/
theorem volumeConjecture_fiveTwo
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsFiveTwo K) :
    K.IsHyperbolic ∧
      (∀ᶠ N : ℕ in Filter.atTop, Kashaev.ofLink K N ≠ 0) ∧
      Filter.Tendsto
        (fun N : ℕ => 2 * Real.pi * Real.log ‖Kashaev.ofLink K N‖ / N)
        Filter.atTop (nhds (Hyperbolic.volume ↥K.complement).toReal) := sorry

end VolumeConjecture
