/-
Proof of the one-term relation for the symbols of Vassiliev invariants.
-/
import Canon.Vassiliev.Symbol.Statements
import Canon.Lemmas.Vassiliev.Bridge
import Canon.Lemmas.Vassiliev.OneTerm

/-!
# The one-term relation: proof

The symbol of a Vassiliev invariant of knots of order at most `n` vanishes on every chord diagram
of order `n` with an isolated chord. The proof follows the source: the crossings between the
two parts into which the isolated double point divides the singular knot are changed until the
two parts lie on the two sides of a plane through the double point, and there the two resolutions
of the double point are isotopic.

The work is done for plain periodic curves in `Canon.Lemmas.Vassiliev`; here the result is read
back for singular knots and their positive resolutions.
-/

open scoped Manifold

namespace Vassiliev

open Knot

/-- The symbol of a Vassiliev invariant of knots of order at most `n` takes the value `0` at every
chord diagram of order `n` with an isolated chord.

Route: the source's proof cites no numbered result; its three steps are followed. (1) The value
on a singular knot is the alternating sum over a positive resolution, which does not depend on
the resolution: `Vassiliev.cornerSum_eq_singVal`, through the bridge
`Vassiliev.isSymbolAt_zero_of_cornerSum_eq_zero` from singular knots to periodic curves.
(2) Crossing changes untangle the two parts of the knot without changing the value, because the
invariant has order at most the number of double points: one crossing change is
`Vassiliev.singVal_eq_of_event`, and `Vassiliev.singVal_add_height_eq` changes all the crossings
of a regular projection (`Vassiliev.exists_isRegularDir`, `Vassiliev.exists_finset_crossings`) to
those of the height function of `Vassiliev.exists_split_height`, for which the two parts lie on
the two sides of a plane through the double point. (3) In that position the two resolutions of
the double point are isotopic: `Vassiliev.singVal_eq_zero_of_split`. Departure: the source takes
the independence in (1) and the invariance in (2) from its Section 3.4 and from pictures; here
they are proved, by `Vassiliev.exists_isPosUnfOn_of_isCompact`. -/
theorem isSymbolAt_zero_of_hasIsolatedChord_proved (R : Type*) [CommRing R] (n : ℕ)
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R)
    (hv : v ∈ invariantsOfOrderLE R 1 n) (D : ChordDiagram.OnCircles 1) (hn : D.order = n)
    (hD : D.HasIsolatedChord) : IsSymbolAt v D 0 := by
  have hv' : Link.IsVassilievOfOrderLE n v := hv
  refine isSymbolAt_zero_of_cornerSum_eq_zero hn hD hv' fun a b X j₀ hab hX hj => ?_
  exact cornerSum_eq_zero_of_isIsolatedChord (isIsotopyInvariant_curveVal hv'.1)
    (hasOrderLE_curveVal hv') hab hX hj one_pos (by norm_num)

end Vassiliev
