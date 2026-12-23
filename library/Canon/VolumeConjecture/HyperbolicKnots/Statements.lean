/-
Statement of Kashaev's volume conjecture.
-/
import Canon.Hyperbolic.Volume
import Canon.Kashaev.OfLink
import Canon.Knot.Complement
import Canon.Knot.Hyperbolic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Kashaev's volume conjecture: statement

Kashaev's conjecture is the statement usually called the volume conjecture: the Kashaev invariants
`⟨K⟩_N` of a hyperbolic knot `K` grow exponentially in `N`, at a rate given by the hyperbolic
volume of the complement of `K`.  It is open.

A knot is a smooth knot in the 3-sphere, the unit sphere of `ℝ⁴`, and `⟨K⟩_N` is
`Kashaev.ofLink K N`.  By the theorem of Murakami and Murakami it is a value of the coloured Jones
polynomial of `K` (`Kashaev.ofLink_eq_eval₂_ofLink`).

* `VolumeConjecture.kashaevVolumeConjecture`: the conjecture.

Murakami and Murakami extended the conjecture to all knots.  That is another statement,
`VolumeConjecture.generalVolumeConjecture`.
-/

open scoped Manifold

namespace VolumeConjecture

/-- **Kashaev's volume conjecture.** Let `K` be a hyperbolic knot in the 3-sphere and let `⟨K⟩_N` be
its Kashaev invariants.  Then `2π log |⟨K⟩_N| / N` tends to the hyperbolic volume of the complement
of `K` as `N → ∞`.  In detail: the numbers `⟨K⟩_N` are nonzero for all large `N`, and the sequence
converges to the volume.

Catalogue: qt-thm-w-kashaev-volume-conjecture
Convention: an open conjecture; K is a smooth knot in S³, the unit sphere of ℝ⁴; ⟨K⟩_N is Kashaev.ofLink K N, nonzero for large N; the volume is finite, K being hyperbolic, and read as a real. -/
theorem kashaevVolumeConjecture
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsHyperbolic) :
    (∀ᶠ N : ℕ in Filter.atTop, Kashaev.ofLink K N ≠ 0) ∧
      Filter.Tendsto
        (fun N : ℕ => 2 * Real.pi * Real.log ‖Kashaev.ofLink K N‖ / N)
        Filter.atTop (nhds (Hyperbolic.volume ↥K.complement).toReal) := sorry

end VolumeConjecture
