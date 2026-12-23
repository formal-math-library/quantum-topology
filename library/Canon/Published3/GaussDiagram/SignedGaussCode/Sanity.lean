import Canon.Published3.GaussDiagram.SignedGaussCode
import Canon.Diagram.SphereProjection.Sanity
import Canon.GaussDiagram.BasedRealizable.Sanity
import Canon.GaussDiagram.States.Sanity
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.LinkPoly.JonesUnique
import Canon.Lemmas.Links3.GaussDiagram.CodeJones
import Canon.Lemmas.Links3.GaussDiagram.CutOpen

/-!
# Tests for signed Gauss codes

* `Published3.SignedGaussCodeTests.exists_isSignedGaussCode`: every knot has a signed Gauss code.
* `Published3.SignedGaussCodeTests.exists_iff_isRealizable`: the codes of knots are the realizable
  words.
* `Published3.SignedGaussCodeTests.isSignedGaussCode_congr`,
  `Published3.SignedGaussCodeTests.isSignedGaussCode_rotate_iff`: neither the direction of the knot
  nor the starting point matters.
* `Published3.SignedGaussCodeTests.unorientedEquivalent_unknot`: a knot with a code with at most two
  crossings is trivial.
* `Published3.SignedGaussCodeTests.isSignedGaussCode_leftTrefoil`: a code of the left-handed
  trefoil.
* `Published3.SignedGaussCodeTests.jones_eq`: a code determines the Jones polynomial of the knot.
* `Published3.SignedGaussCodeTests.not_isSignedGaussCode_leftTrefoil_unknot`: the code of the
  trefoil is not one of the trivial knot.
-/

namespace Published3.SignedGaussCodeTests

open scoped Manifold
open BasedGaussDiagram Knot LaurentPolynomial Diagram.SphereProjectionSanity

variable {w : BasedGaussDiagram}
  {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Every knot in the 3-sphere has a signed Gauss code. -/
theorem exists_isSignedGaussCode
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ w, IsSignedGaussCode w K := by
  obtain ⟨D, hD⟩ := exists_isDiagramOfSphere K
  obtain ⟨G, hG⟩ := Diagram.PlaneDiagram.exists_hasGaussDiagram D
  obtain ⟨w, hw⟩ := exists_isCutOf G
  exact ⟨w, D, G, hD, hG, hw⟩

/-- A word is a signed Gauss code of some knot exactly when it is realizable. -/
theorem exists_iff_isRealizable : (∃ K, IsSignedGaussCode w K) ↔ w.IsRealizable := by
  refine ⟨fun ⟨_, D, G, _, hG, hw⟩ => ⟨G, hw, D, hG⟩, fun ⟨G, hw, D, hG⟩ => ?_⟩
  obtain ⟨K, hK⟩ := isDiagramOfSphere_exists D
  exact ⟨K, D, G, hK, hG, hw⟩

/-- The two crossed arrows are not a signed Gauss code of any knot. -/
theorem not_isSignedGaussCode_crossedPair (s t : ℤˣ) : ¬ IsSignedGaussCode (crossedPair s t) K :=
  fun h => not_isRealizable_crossedPair s t (exists_iff_isRealizable.1 ⟨K, h⟩)

/-- A knot and its reverse have the same signed Gauss codes, and so have isotopic knots. -/
theorem isSignedGaussCode_congr (h : K.UnorientedEquivalent K') :
    IsSignedGaussCode w K ↔ IsSignedGaussCode w K' :=
  exists_congr fun _ => exists_congr fun _ => and_congr_left' (isDiagramOfSphere_congr h)

/-- The starting point does not matter. -/
theorem isSignedGaussCode_rotate_iff :
    IsSignedGaussCode (Tests.rotate w) K ↔ IsSignedGaussCode w K :=
  exists_congr fun _ => exists_congr fun G => and_congr_right' (and_congr_right'
    (isCutOf_rotate_iff w G))

/-- A knot that has a signed Gauss code with at most two crossings is trivial. -/
theorem unorientedEquivalent_unknot (h : IsSignedGaussCode w K) (hw : w.arrows ≤ 2) :
    K.UnorientedEquivalent unknot.toSphere := by
  obtain ⟨D, G, hD, hG, hcut⟩ := h
  obtain ⟨e, -, -⟩ := exists_equiv_of_cut hcut
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hcard
  have := Diagram.PlaneDiagram.HasGaussDiagram.arrows_eq_crossingNumber hG
  exact isDiagramOfSphere_unorientedEquivalent hD (isDiagramOfSphere_toSphere
    (D.isDiagramOf_unknot_of_crossingNumber_le_two (by omega)))

/-- The word with three negative crossings, over and under in turn, each met again after three
steps, is a signed Gauss code of the left-handed trefoil. -/
theorem isSignedGaussCode_leftTrefoil :
    IsSignedGaussCode Tests.leftTrefoil leftTrefoil.toSphere :=
  ⟨_, GaussDiagramB.trefoilDiagram (-1), trefoilPlane_isDiagramOfSphere.1,
    GaussDiagramB.hasGaussDiagram_trefoilPlane,
    ![GaussDiagramB.tail 0, GaussDiagramB.head 1, GaussDiagramB.tail 2, GaussDiagramB.head 0,
      GaussDiagramB.tail 1, GaussDiagramB.head 2], rfl, by decide⟩

/-- **The Jones polynomial.** A signed Gauss code of a knot determines its Jones polynomial. -/
theorem jones_eq {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : IsSignedGaussCode w L.toSphere)
    {G : GaussDiagramB 1} (hG : w.IsCutOf G) {P : Diagram.PD} {o : P.Orientation}
    (hP : P.IsDiagramOf o L) :
    eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit (LinkPoly.jones P o) =
      (((-1 : ℤˣ) ^ G.writhe : ℤˣ) : ℤ) • (T (3 * G.writhe) *
        ∑ s : G.State, T (-G.stateWeight s) * (-T (-2) - T 2) ^ (G.stateCircles s - 1)) := by
  obtain ⟨D, G', hD, hG', hcut⟩ := h
  exact jones_eq_sum_states hD (hasGaussDiagram_of_isCutOf hG' hcut hG) hP

/-- The word of the left-handed trefoil is not a signed Gauss code of the trivial knot. -/
theorem not_isSignedGaussCode_leftTrefoil_unknot :
    ¬ IsSignedGaussCode Tests.leftTrefoil unknot.toSphere := fun h => by
  obtain ⟨D, hD, -⟩ := exists_isDiagramOf_unknot_crossingNumber_eq_zero
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_presents D
  have hd : P.IsDiagramOf o unknot := ⟨D, hP, hD⟩
  have he := jones_eq h (G := GaussDiagramB.trefoilDiagram (-1)) ⟨![GaussDiagramB.tail 0,
    GaussDiagramB.head 1, GaussDiagramB.tail 2, GaussDiagramB.head 0, GaussDiagramB.tail 1,
    GaussDiagramB.head 2], rfl, by decide⟩ hd
  rw [LinkPoly.jones_eq_one_of_isDiagramOf_unknot hd, map_one,
    GaussDiagramB.stateSum_trefoilDiagram] at he
  have h2 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) he
  simp only [map_one, map_add, map_sub, eval₂_T] at h2
  norm_num at h2

end Published3.SignedGaussCodeTests
