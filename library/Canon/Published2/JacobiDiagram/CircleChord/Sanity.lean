import Canon.Published2.JacobiDiagram.CircleChord
import Canon.Jacobi.ChordSpace
import Canon.Jacobi.FramingIndependence
import Canon.ChordDiagram.ExpTheta
import Canon.Lemmas.Jacobi.GlueStrut
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.VertexFree

/-!
# Tests for the circle with one chord

The chord diagram with one chord, the diagrams without trivalent vertices on the circle, the degree,
and the framing independence relation.
-/

namespace Published2.JacobiDiagram.CircleChordSanity

open Jacobi TangleDiagram

variable (k : Type*) [CommRing k]

/-- It is the chord diagram `Θ` with one chord, read as a closed Jacobi diagram. -/
theorem ofChordSpace_theta :
    ofChordSpace k (ChordDiagram.Space.of k ChordDiagram.theta) = circleChord k := by
  rw [ChordDiagram.theta, ofChordSpace_of_mk]
  exact of_chordTangle_theta k _

/-- It is the class of every closed diagram without trivalent vertices that has two legs. -/
theorem of_eq_circleChord (D : TangleDiagram Unit) (hV : Fintype.card D.V = 0)
    (hL : Fintype.card D.L = 2) : TangleSpace.of k _ D = circleChord k :=
  TangleSpace.of_iso (SmallDiagram.iso_strut_of_card _ D hV hL)

/-- It has degree one. -/
theorem circleChord_mem_degreePart :
    circleChord k ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) 1 :=
  TangleSpace.of_mem_degreePart k _ SmallDiagram.strut

/-- It does not vanish. -/
theorem circleChord_ne_zero : circleChord ℚ ≠ 0 :=
  TangleSpace.of_ne_zero_of_card_eq_zero ℚ _ SmallDiagram.strut rfl

/-- Its chord is isolated: the framing independence relation sets it equal to zero. -/
theorem FIQuotient_circleChord :
    ClosedSpace.FIQuotient.mk k 1 ⟨circleChord k, circleChord_mem_degreePart k⟩ = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨SmallDiagram.strut, ?_, ?_, rfl⟩)
  · rfl
  · exact ⟨(0 : Fin 2), (1 : Fin 2), [], rfl, List.IsRotated.refl _⟩

end Published2.JacobiDiagram.CircleChordSanity
