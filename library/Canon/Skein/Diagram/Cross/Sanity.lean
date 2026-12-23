import Canon.Skein.Diagram.Cross
import Canon.Lemmas.CurveDiagram.CrossedArcs
import Canon.Lemmas.CurveDiagram.LensArcs
import Canon.Lemmas.CurveDiagram.PuncturedPlane

/-!
# Tests for the set of crossings of a curve diagram

The finite set `Cross(D)` has the points of `D.cross` as its elements; a crossing is a point over
which exactly two parameters of the diagram lie, it is on the diagram, off the marked points and
off the boundary; the empty diagram has no crossing and the two diameters of the disc have one,
the centre; a segment and a parabola through it have two; a loop with a kink has one, a crossing
of the loop with itself, and a round loop has none.
-/

namespace CurveDiagram

open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} [Fact (Module.finrank ℝ E = 2)]

/-- The elements of `Cross(D)` are the crossing points of `D`: the finite set and the set
`D.cross` are one set of points. -/
theorem coe_crossFinset (D : CurveDiagram I S P) : (D.crossFinset : Set S) = D.cross :=
  Finite.coe_toFinset _

/-- A point lies in `Cross(D)` exactly when two distinct parameters of the diagram, neither an
end of an arc, are sent to it. -/
theorem mem_crossFinset {D : CurveDiagram I S P} {x : S} :
    x ∈ D.crossFinset ↔ ∃ a b : (Fin D.nA ⊕ Fin D.nL) × ℝ, a ≠ b ∧ a.2 ∈ openDom a.1 ∧
      b.2 ∈ openDom b.1 ∧ D.path a.1 a.2 = x ∧ D.path b.1 b.2 = x := by
  rw [← Finset.mem_coe, coe_crossFinset]
  rfl

/-- A diagram has no crossing in `Cross(D)` exactly when its set of crossing points is empty. -/
theorem crossFinset_eq_empty_iff {D : CurveDiagram I S P} : D.crossFinset = ∅ ↔ D.cross = ∅ := by
  rw [← Finset.coe_eq_empty, coe_crossFinset]

/-- The number of crossings is the cardinality of the set of crossing points. -/
theorem card_crossFinset (D : CurveDiagram I S P) : D.crossFinset.card = D.cross.ncard := by
  rw [← coe_crossFinset, ncard_coe_finset]

/-- The empty diagram has no crossing. -/
theorem crossFinset_empty : (empty I S P).crossFinset = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ h =>
    let ⟨a, _⟩ := mem_crossFinset.1 h
    a.1.elim Fin.elim0 Fin.elim0

/-- A crossing is a double point and no more: exactly two parameters of the diagram, the ends of
the arcs left out, lie over it. -/
theorem ncard_parameters_of_mem_crossFinset {D : CurveDiagram I S P} {x : S}
    (hx : x ∈ D.crossFinset) :
    {a : (Fin D.nA ⊕ Fin D.nL) × ℝ | a.2 ∈ openDom a.1 ∧ D.path a.1 a.2 = x}.ncard = 2 := by
  obtain ⟨a, b, hne, ha, hb, hxa, hxb⟩ := mem_crossFinset.1 hx
  have h : {a : (Fin D.nA ⊕ Fin D.nL) × ℝ | a.2 ∈ openDom a.1 ∧ D.path a.1 a.2 = x} = {a, b} := by
    ext d
    constructor
    · rintro ⟨hd, hxd⟩
      rcases D.simple a b d ha hb hd (hxa.trans hxb.symm) (hxa.trans hxd.symm) with h | h | h
      · exact absurd h hne
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro (rfl | rfl)
      · exact ⟨ha, hxa⟩
      · exact ⟨hb, hxb⟩
  rw [h, ncard_pair hne]

/-- A crossing is transverse: the two branches of the diagram through a point of `Cross(D)` have
independent velocities there. -/
theorem exists_transverse_of_mem_crossFinset {D : CurveDiagram I S P} {x : S}
    (hx : x ∈ D.crossFinset) :
    ∃ a b : (Fin D.nA ⊕ Fin D.nL) × ℝ, a ≠ b ∧ D.path a.1 a.2 = x ∧ D.path b.1 b.2 = x ∧
      LinearIndependent ℝ
        ![(mfderiv (modelWithCornersSelf ℝ ℝ) I (D.path a.1) a.2 (1 : ℝ) : E),
          mfderiv (modelWithCornersSelf ℝ ℝ) I (D.path b.1) b.2 (1 : ℝ)] := by
  obtain ⟨a, b, hne, ha, hb, hxa, hxb⟩ := mem_crossFinset.1 hx
  exact ⟨a, b, hne, hxa, hxb, D.transverse a b ha hb hne (hxa.trans hxb.symm)⟩

/-- A crossing is not a marked point. -/
theorem disjoint_crossFinset_marks (D : CurveDiagram I S P) : Disjoint D.crossFinset P := by
  refine Finset.disjoint_left.2 fun x hx hP => ?_
  obtain ⟨a, -, -, ha, -, hxa, -⟩ := mem_crossFinset.1 hx
  exact D.notMem a.1 a.2 ha (Or.inr (hxa ▸ hP))

/-- A crossing is not on the boundary of the surface. -/
theorem notMem_boundary_of_mem_crossFinset {D : CurveDiagram I S P} {x : S}
    (hx : x ∈ D.crossFinset) : x ∉ I.boundary S := by
  obtain ⟨a, -, -, ha, -, hxa, -⟩ := mem_crossFinset.1 hx
  exact fun hb => D.notMem a.1 a.2 ha (Or.inl (hxa ▸ hb))

/-- A crossing is a point of the diagram. -/
theorem crossFinset_subset_support (D : CurveDiagram I S P) :
    (D.crossFinset : Set S) ⊆ D.support := by
  intro x hx
  obtain ⟨a, -, -, ha, -, hxa, -⟩ := mem_crossFinset.1 hx
  refine mem_iUnion.2 ⟨a.1, a.2, ?_, hxa⟩
  obtain ⟨c | c, s⟩ := a
  · exact Ioo_subset_Icc_self ha
  · exact mem_univ _

end General

section CrossedArcs

open Complex

variable [Fact (Module.finrank ℝ ℂ = 2)]

/-- The two diameters of the unit disc have one crossing, the centre. -/
theorem crossFinset_crossedArcs : crossedArcs.crossFinset = {(0 : ℂ)} := by
  rw [← Finset.coe_inj, coe_crossFinset, cross_crossedArcs, Finset.coe_singleton]

/-- The two diameters of the unit disc cross once. -/
theorem card_crossFinset_crossedArcs : crossedArcs.crossFinset.card = 1 := by
  rw [crossFinset_crossedArcs, Finset.card_singleton]

/-- Non-instance: the end `1` of the horizontal diameter, a marked point at which the diagram
passes once, is not a crossing. -/
theorem one_notMem_crossFinset_crossedArcs : (1 : ℂ) ∉ crossedArcs.crossFinset := by
  rw [crossFinset_crossedArcs, Finset.mem_singleton]
  exact one_ne_zero

/-- Non-instance: the point `1/2` of the horizontal diameter, through which the diagram passes
once, is not a crossing. -/
theorem half_notMem_crossFinset_crossedArcs : (1 / 2 : ℂ) ∉ crossedArcs.crossFinset := by
  rw [crossFinset_crossedArcs, Finset.mem_singleton]
  norm_num

end CrossedArcs

section Loops

open Complex

/-- A curve that crosses itself: the loop `s ↦ exp (2πis) + exp (2πis) ^ 2` round the marked
point `1` has one crossing, the point `-1`, through which this single curve passes twice. -/
theorem crossFinset_kinkedLoop : kinkedLoop.crossFinset = {(-1 : ℂ)} := by
  rw [← Finset.coe_inj, coe_crossFinset, cross_kinkedLoop, Finset.coe_singleton]

/-- The loop with a kink crosses itself once. -/
theorem card_crossFinset_kinkedLoop : kinkedLoop.crossFinset.card = 1 := by
  rw [crossFinset_kinkedLoop, Finset.card_singleton]

/-- A round loop, the circle `s ↦ 1 + exp (2πis)` round the marked point `1`, has no crossing:
its base point, the image of the parameters `0` and `1`, is passed once and is not counted. -/
theorem crossFinset_coreLoop : coreLoop.crossFinset = ∅ :=
  crossFinset_eq_empty_iff.2 cross_coreLoop

/-- Non-instance: the base point `2` of the round loop is not a crossing. -/
theorem two_notMem_crossFinset_coreLoop : (2 : ℂ) ∉ coreLoop.crossFinset := by
  rw [crossFinset_coreLoop]
  exact Finset.notMem_empty _

variable [Fact (Module.finrank ℝ ℂ = 2)]

/-- Two arcs that cross twice: the segment of the real axis from `-3` to `3` and the arc of the
parabola `y = 1 - x ^ 2` over it have the crossings `1` and `-1`. -/
theorem crossFinset_lensArcs : lensArcs.crossFinset = {(1 : ℂ), -1} := by
  rw [← Finset.coe_inj, coe_crossFinset, cross_lensArcs, Finset.coe_insert, Finset.coe_singleton]

/-- The segment and the parabola cross twice. -/
theorem card_crossFinset_lensArcs : lensArcs.crossFinset.card = 2 := by
  rw [crossFinset_lensArcs, Finset.card_pair]
  norm_num

end Loops

end CurveDiagram
