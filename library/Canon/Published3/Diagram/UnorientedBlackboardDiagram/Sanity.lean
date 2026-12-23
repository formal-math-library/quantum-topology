/-
Tests for unoriented blackboard diagrams.
-/
import Canon.Published3.Diagram.UnorientedBlackboardDiagram
import Canon.Published3.Knot.FramedReversal.Sanity
import Canon.Diagram.BlackboardDiagram.Sanity
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Knot.Curl

/-!
# Tests for unoriented blackboard diagrams

The relation depends only on the unoriented framed link.  The code without crossings and with one
loop is a diagram of the round unknot with the horizontal and with the vertical field, and not of
the horizontally framed curl, of which the kink is a diagram.
-/

namespace Published3.UnorientedBlackboardDiagramSanity

open scoped Manifold ContDiff
open Diagram Diagram.PD Diagram.Example Diagram.PD.BlackboardDiagramSanity
open Published3.FramedLink

variable {k : ℕ} {P : PD} {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}

/-- The blackboard framing of a diagram is that of the diagram with some components reversed. -/
theorem isBlackboardProjectionOf_reorient {D : PlaneDiagram k}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} (h : D.IsBlackboardProjectionOf K)
    (ε : Fin k → Bool) : (D.reorient ε).IsBlackboardProjectionOf (reorient K ε) := by
  refine ⟨h.1.reorient ε, fun i t => ?_⟩
  cases hi : ε i
  · rw [(FramedLink.Sanity.reorient_of_false K hi).1, (FramedLink.Sanity.reorient_of_false K hi).2]
    exact h.2 i t
  · rw [FramedLink.Sanity.deriv_reorient_of_true K hi, inner_neg_right]
    have e : (reorient K ε).framing i t = K.framing i (-t) := by
      show K.framing i (Knot.Link.flip (ε i) t) = _
      rw [hi, Knot.Link.flip_true]
    rw [e, (h.2 i (-t)).2, neg_zero]
    exact ⟨(h.2 i (-t)).1, rfl⟩

/-- A diagram of a framed link is, without directions, a diagram of the framed link with some
components reversed. -/
theorem reorient_right (h : IsUnorientedBlackboardDiagramOf P L) (ε : Fin k → Bool) :
    IsUnorientedBlackboardDiagramOf P (reorient L ε) := by
  obtain ⟨o, e, K, D, comp, par, hLK, hD, hm, he⟩ := h
  obtain ⟨o', ho'⟩ := hm.exists_orientation_reorient ε
  exact ⟨o', e, reorient K ε, D.reorient ε, comp, _, FramedLink.Sanity.isotopic_reorient hLK ε,
    isBlackboardProjectionOf_reorient hD ε, hm.reorient ε ho', he⟩

/-- **The relation depends only on the unoriented framed link.** -/
theorem of_unorientedEquivalent (h : IsUnorientedBlackboardDiagramOf P L)
    (hL : UnorientedEquivalent L L') : IsUnorientedBlackboardDiagramOf P L' := by
  obtain ⟨ε, hε⟩ := hL
  obtain ⟨σ, hσ⟩ := Knot.FramedLink.equivalent_iff.1 hε
  obtain ⟨o, e, h⟩ := reorient_right h ε
  exact ⟨o, _, isBlackboardDiagramOf_of_isotopic (BlackboardDiagramSanity.reindex h σ) hσ.symm⟩

/-- The unoriented diagrams of a framed link are those that, with some directions, are diagrams of
the framed link with some components reversed. -/
theorem iff_exists_reorient :
    IsUnorientedBlackboardDiagramOf P L ↔
      ∃ (o : P.Orientation) (ε : Fin k → Bool) (e : P.Component ≃ Fin k),
        P.IsBlackboardDiagramOf o (reorient L ε) e := by
  constructor
  · rintro ⟨o, e, h⟩
    exact ⟨o, fun _ => false, e, by rwa [FramedLink.Sanity.reorient_false]⟩
  · rintro ⟨o, ε, e, h⟩
    have h1 := reorient_right ⟨o, e, h⟩ ε
    rw [FramedLink.Sanity.reorient_reorient] at h1
    simpa [FramedLink.Sanity.reorient_false] using h1

/-- The code without crossings and with one loop is a diagram of the round unknot with the field
that points to the centre. -/
theorem isUnorientedBlackboardDiagramOf_inwardUnknot :
    IsUnorientedBlackboardDiagramOf (unlink 1) inwardUnknot :=
  ⟨⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩, circleComponents,
    isBlackboardDiagramOf_inwardUnknot _⟩

/-- It is also a diagram of the round unknot with the vertical field, whose vectors are not
parallel to the plane of the diagram: only the isotopy class of the framed link counts. -/
theorem isUnorientedBlackboardDiagramOf_verticalUnknot :
    IsUnorientedBlackboardDiagramOf (unlink 1) verticalUnknot :=
  of_unorientedEquivalent isUnorientedBlackboardDiagramOf_inwardUnknot
    (FramedLink.Sanity.unorientedEquivalent_of_equivalent
      (Knot.FramedLink.Sanity.equivalent_of_isotopic
        (roundCircle_isProjectionOf_unknot.blackboard_isotopic_horizontalFramed).symm))

/-- It is not a diagram of the horizontally framed curl, an unknot with the framing `1`. -/
theorem not_isUnorientedBlackboardDiagramOf_horizontalCurl :
    ¬ IsUnorientedBlackboardDiagramOf (unlink 1) horizontalCurl :=
  fun ⟨o, e, h⟩ => not_isBlackboardDiagramOf_horizontalCurl o e h

/-- The kink is a diagram of some framed knot of which the code without crossings is none. -/
theorem exists_isUnorientedBlackboardDiagramOf_kink :
    ∃ L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      IsUnorientedBlackboardDiagramOf kink L ∧ ¬ IsUnorientedBlackboardDiagramOf (unlink 1) L := by
  obtain ⟨L, e, h, h'⟩ := exists_isBlackboardDiagramOf_kink
  exact ⟨L, ⟨_, e, h⟩, fun ⟨o, e', h''⟩ => h' o e' h''⟩

end Published3.UnorientedBlackboardDiagramSanity
