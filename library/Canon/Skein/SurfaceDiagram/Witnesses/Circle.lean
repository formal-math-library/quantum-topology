/-
A round circle in the closed half-plane: a link diagram, an isotopy.
-/
import Canon.Lemmas.SurfaceDiagram.Circle

/-!
# Diagrams of round circles in the closed half-plane

The round circle of radius `1` about the point `(2, a)` of the closed half-plane is a link
diagram.  Two distant circles form a diagram, and sliding the half-plane along its boundary is
an isotopy carrying one circle to another.

## Main definitions and results

* `Skein.SurfaceDiagram.Circle.circleDiagram`, `twoCircles`, `emptyDiagram`: link diagrams.
* `Skein.SurfaceDiagram.Circle.isotopic_circleDiagram`: two circles are isotopic diagrams.
* `Skein.SurfaceDiagram.Circle.not_isotopic_circleDiagram_emptyDiagram`,
  `not_isotopic_twoCircles_circleDiagram`: what the circle is not isotopic to.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.SurfaceDiagram.Circle

/-! ### The diagrams -/

section Diagrams

variable (B : Set (EuclideanHalfSpace 2))

/-- The link diagram on the half-plane consisting of the round circle about `(2, a)`; it has no
crossings and nothing is marked. -/
def circleDiagram (a : ℝ) : SurfaceDiagram B :=
  ofArcs B (circle a) (isCompact_circle a) fun _ hp => isArcAt_circle hp

/-- The curve of the diagram of one circle is the circle. -/
theorem circleDiagram_carrier (a : ℝ) : (circleDiagram B a).carrier = circle a :=
  rfl

/-- The diagram of one circle marks nothing. -/
theorem circleDiagram_mark (a : ℝ) (p : EuclideanHalfSpace 2) :
    (circleDiagram B a).mark p =
      ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop) :=
  rfl

/-- The link diagram on the half-plane consisting of the two disjoint round circles about
`(2, 0)` and `(2, 3)`. -/
def twoCircles : SurfaceDiagram B :=
  ofArcs B (circle 0 ∪ circle 3) ((isCompact_circle 0).union (isCompact_circle 3)) (by
    rintro p (hp | hp)
    · exact isArcAt_union_left (isClosed_circle 3)
        (fun h3 => Set.disjoint_left.1 disjoint_circle_zero_three hp h3) (isArcAt_circle hp)
    · exact isArcAt_union_right (isClosed_circle 0)
        (fun h0 => Set.disjoint_left.1 disjoint_circle_zero_three h0 hp) (isArcAt_circle hp))

/-- The curves of the diagram of two circles are the two circles. -/
theorem twoCircles_carrier : (twoCircles B).carrier = circle 0 ∪ circle 3 :=
  rfl

/-- The diagram of two circles marks nothing. -/
theorem twoCircles_mark (p : EuclideanHalfSpace 2) :
    (twoCircles B).mark p =
      ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop) :=
  rfl

/-- The empty link diagram on the half-plane. -/
def emptyDiagram : SurfaceDiagram B :=
  ofArcs B ∅ isCompact_empty fun _ hp => absurd hp (notMem_empty _)

/-- The empty diagram has no curves. -/
theorem emptyDiagram_carrier : (emptyDiagram B).carrier = ∅ :=
  rfl

/-- The diagram of one circle has no crossings. -/
theorem crossings_circleDiagram (a : ℝ) : (circleDiagram B a).crossings = ∅ :=
  crossings_ofArcs _ _ _ _

/-- The diagram of two circles has no crossings. -/
theorem crossings_twoCircles : (twoCircles B).crossings = ∅ :=
  crossings_ofArcs _ _ _ _

end Diagrams

/-! ### Sliding along the boundary -/

/-- Sliding the half-plane along its boundary carries the circle about `(2, a)` to the circle
about `(2, a')`: the two diagrams are isotopic. -/
theorem isotopic_circleDiagram (a a' : ℝ) :
    (circleDiagram ∅ a).IsotopicB (circleDiagram ∅ a') := by
  have hv : (!₂[0, a' - a] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
  rw [isotopic_iff]
  refine ⟨slide _ hv, fun x => rfl, fun p => ?_, fun t b hb => absurd hb (notMem_empty b), ?_⟩
  · exact Prod.ext rfl (Subtype.ext (by simp [slide_apply, slideMap]))
  · have hc : Continuous fun p : EuclideanHalfSpace 2 => (slide _ hv (1, p)).2 :=
      continuous_snd.comp ((slide _ hv).continuous.comp (Continuous.prodMk_right 1))
    refine isImage_of_mark_eq_false hc (fun _ => rfl) (fun _ => rfl) ?_
    ext y
    simp only [circleDiagram_carrier, mem_image, mem_circle_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [slide_apply, slideMap, one_smul, PiLp.add_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [← hx]
      ring
    · intro hy
      refine ⟨⟨y.1 - !₂[0, a' - a], by simpa using y.2⟩, ?_, ?_⟩
      · simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← hy]
        ring
      · apply Subtype.ext
        simp [slide_apply, slideMap]

/-- The diagram of one circle is not isotopic to the empty diagram. -/
theorem not_isotopic_circleDiagram_emptyDiagram (B : Set (EuclideanHalfSpace 2)) (a : ℝ) :
    ¬ (circleDiagram B a).IsotopicB (emptyDiagram B) := by
  rintro ⟨Φ, -, -, -, him, -⟩
  rw [circleDiagram_carrier, emptyDiagram_carrier, image_eq_empty] at him
  exact (him ▸ loop_one_mem_circle a : loop a 1 ∈ (∅ : Set (EuclideanHalfSpace 2)))

/-- The diagram of two circles is not isotopic to the diagram of one circle: an isotopy would
carry the connected circle onto the union of the two disjoint circles. -/
theorem not_isotopic_twoCircles_circleDiagram (B : Set (EuclideanHalfSpace 2)) (a : ℝ) :
    ¬ (twoCircles B).IsotopicB (circleDiagram B a) := by
  intro h
  obtain ⟨Φ, -, -, -, him, -⟩ := h.symm
  rw [circleDiagram_carrier, twoCircles_carrier] at him
  have hc : Continuous fun p : EuclideanHalfSpace 2 => (Φ (1, p)).2 :=
    continuous_snd.comp (Φ.continuous.comp (Continuous.prodMk_right 1))
  have hconn : IsPreconnected (circle 0 ∪ circle 3) := by
    rw [← him]
    exact (isConnected_circle a).isPreconnected.image _ hc.continuousOn
  obtain ⟨y, -, hy0, hy3⟩ := isPreconnected_closed_iff.1 hconn (circle 0) (circle 3)
    (isClosed_circle 0) (isClosed_circle 3) Subset.rfl
    ⟨loop 0 1, Or.inl (loop_one_mem_circle 0), loop_one_mem_circle 0⟩
    ⟨loop 3 1, Or.inr (loop_one_mem_circle 3), loop_one_mem_circle 3⟩
  exact Set.disjoint_left.1 disjoint_circle_zero_three hy0 hy3

end Skein.SurfaceDiagram.Circle
