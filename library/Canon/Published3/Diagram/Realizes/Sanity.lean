import Canon.Published3.Diagram.Realizes
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.ProjectionCrossings

/-!
# Tests for links that realize a diagram

* A code is a diagram of a link exactly when an isotopic link realizes it; two links that realize
  one diagram are equivalent; every diagram is realized, and every link in general position realizes
  a diagram.
* The double points of the projection are as many as the crossings of the diagram, and the sign of a
  crossing is the sign of the cross product of the two tangent vectors of the shadow, the one of the
  higher branch first.
* The standard trefoil realizes the diagram with three crossings.  The round circle of the plane
  realizes the diagram without crossings, but not the diagram of the unknot with one kink.
-/

noncomputable section

namespace Published3.RealizesTest

open Diagram Diagram.Example
open scoped Manifold

variable {k : ℕ} {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
  {P : PD} {o : P.Orientation}

/-- A code is a diagram of a link when a link isotopic to it realizes the code. -/
theorem isDiagramOf_iff : P.IsDiagramOf o L ↔ ∃ L', L.IsotopicB L' ∧ Realizes L' P o :=
  ⟨fun ⟨D, h, L', hL, hD⟩ => ⟨L', hL, D, h, hD⟩, fun ⟨L', hL, D, h, hD⟩ => ⟨D, h, L', hL, hD⟩⟩

/-- Two links that realize one oriented diagram are isotopic, up to the numbering of their
components. -/
theorem equivalent_of_realizes (h : Realizes L P o) (h' : Realizes L' P o) : L.Equivalent L' :=
  (isDiagramOf_iff.2 ⟨L, Knot.Link.IsotopicB.refl L, h⟩).equivalent
    (isDiagramOf_iff.2 ⟨L', Knot.Link.IsotopicB.refl L', h'⟩)

/-- A link whose vertical projection is a plane diagram realizes some diagram, and every code of a
plane diagram is realized by a link. -/
theorem exists_realizes (D : PlaneDiagram k) :
    (D.IsProjectionOf L → ∃ (P : PD) (o : P.Orientation), Realizes L P o) ∧
      (P.Presents o D →
        ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
          Realizes L P o) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨P, o, hP⟩ := PD.exists_presents D
    exact ⟨P, o, D, hP, h⟩
  · obtain ⟨L, hL⟩ := D.exists_isProjectionOf
    exact ⟨L, D, h, hL⟩

/-- The crossings of the diagram are as many as the points of the plane over which the link has two
points. -/
theorem ncard_doublePoints (h : Realizes L P o) :
    {p | ∃ i j s t, vertProj (L i s) = p ∧ vertProj (L j t) = p ∧ ¬ SameParam i j s t}.ncard =
      P.numCrossings := by
  obtain ⟨D, hP, hD⟩ := h
  rw [hP.numCrossings_eq, PlaneDiagram.crossingNumber, PlaneDiagram.crossings]
  simp only [hD.1]

/-- The sign of a crossing: over it lie a higher and a lower point of the link, and the sign is that
of the cross product of the tangent vectors of the shadow there. -/
theorem exists_sign_eq (h : Realizes L P o) (c : P.Crossing) :
    ∃ i s j t, vertProj (L i s) = vertProj (L j t) ∧ L j t 2 < L i s 2 ∧
      (P.sign o c : ℝ) =
        Real.sign (planeDet (deriv (vertProj ∘ L i) s) (deriv (vertProj ∘ L j) t)) := by
  obtain ⟨D, ⟨comp, par, hm⟩, hD⟩ := h
  have hfun (i : Fin k) : vertProj ∘ L i = D i := funext fun t => (hD.1 i t).symm
  have key {i j : Fin k} {s t : ℝ} (heq : D i s = D j t) (hne : ¬ SameParam i j s t)
      (ho : D.IsOver i s) (hc : D.localWrithe (D i s) = P.sign o c) :
      vertProj (L i s) = vertProj (L j t) ∧ L j t 2 < L i s 2 ∧ (P.sign o c : ℝ) =
        Real.sign (planeDet (deriv (vertProj ∘ L i) s) (deriv (vertProj ∘ L j) t)) := by
    refine ⟨by rw [← hD.1, ← hD.1, heq], (hD.2 i j s t heq hne).1 ho, ?_⟩
    rw [hfun, hfun, ← hc, D.localWrithe_of_over heq hne ho]
    rcases lt_or_gt_of_ne (D.planeDet_deriv_ne_zero heq hne) with h | h
    · rw [if_neg h.not_gt, Real.sign_of_neg h]
      norm_num
    · rw [if_pos h, Real.sign_of_pos h]
      norm_num
  have heq := hm.apply_eq c
  have hne := hm.not_sameParam c
  have hw := hm.localWrithe_eq c
  by_cases ho : D.IsOver (comp (c, 0)) (par (c, 0))
  · exact ⟨_, _, _, _, key heq hne ho hw⟩
  · exact ⟨_, _, _, _, key heq.symm (fun h => hne h.symm)
      (not_not.1 fun h => ho ((D.isOver_xor heq hne).2 h)) (heq ▸ hw)⟩

/-- Example. The standard left-handed trefoil realizes the code with three crossings. -/
theorem realizes_leftTrefoil : Realizes Knot.leftTrefoil trefoilLeft trefoilLeftOrientation :=
  ⟨trefoilPlane, ⟨fun _ => 0, fun d => trefoilParam (trefoilSlot d),
    fun d => ⟨rfl, congrArg trefoilParam (trefoilSlot_opp d)⟩,
    fun c => trefoilPlane_trefoilParam_eq 0 0 (trefoilSlot_zero_one c).1,
    fun c => ⟨fun _ => z_trefoilParam_of_even (trefoilSlot_zero_one c).2, fun _ => rfl⟩,
    fun c => ⟨fun _ => lt_of_lt_of_eq (by norm_num)
      (planeDet_deriv_trefoilPlane 0 0 (trefoilSlot_zero_one c).2 (trefoilSlot_zero_one c).1).symm,
      fun _ => rfl⟩,
    bijOn_trefoilPlane 0,
    fun d hd => ⟨Real.pi / 3, by positivity, sameParam_trefoilParam (trefoilSlot_edge d hd),
      trefoilPlane_not_mem_crossings 0 _⟩,
    card_trefoilPlane_free.symm⟩, trefoilPlane_isProjectionOf⟩

/-- Example. A diagram that the round circle of the plane realizes has no crossings. -/
theorem numCrossings_eq_zero_of_realizes_unknot {P : PD} {o : P.Orientation}
    (h : Realizes Knot.unknot P o) : P.numCrossings = 0 := by
  rw [← ncard_doublePoints h]
  simp only [← roundPlane_isProjectionOf_unknot.1]
  rw [← PlaneDiagram.crossings, roundPlane_crossings, Set.ncard_empty]

/-- Non-example. Some diagram of the unknot has one crossing, and the round circle does not realize
it. -/
theorem exists_isDiagramOf_not_realizes :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o Knot.unknot ∧ P.numCrossings = 1 ∧
      ¬ Realizes Knot.unknot P o := by
  obtain ⟨P, o, hP⟩ := PD.exists_presents kinkPlane
  obtain ⟨L, hL⟩ := kinkPlane.exists_isDiagramOf
  have h1 : P.numCrossings = 1 := hP.numCrossings_eq.trans kinkPlane_crossingNumber
  refine ⟨P, o, ⟨kinkPlane, hP,
    hL.of_isotopic (hL.isotopic_unknot_of_crossingNumber_le_two ?_)⟩, h1, fun h => ?_⟩
  · rw [kinkPlane_crossingNumber]
    norm_num
  · exact absurd ((numCrossings_eq_zero_of_realizes_unknot h).symm.trans h1) zero_ne_one

end Published3.RealizesTest

end
