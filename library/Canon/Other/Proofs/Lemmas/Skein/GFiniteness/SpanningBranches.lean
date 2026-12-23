import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RegionClass
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningLayouts
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningRows
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture

/-!
# The top of a branching layout

Above its ramps a branching layout is a row of vertical strands. Also parts of unions of pictures.

## Main statements

* `Canon.Skein.BranchShape.restrict_topSlab`: the top of the layout of a branching diagram.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

universe u v

namespace RibbonPicture

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The part in a region of two pictures together. -/
lemma restrict_union (P Q : RibbonPicture κ Coupon I M) (U : Set M) :
    (P.union Q).restrict U = (P.restrict U).union (Q.restrict U) :=
  Prod.ext (Set.ext fun _ => or_and_right) (Set.ext fun _ => or_and_right)

/-- The part of a picture in a region that it does not meet is empty. -/
lemma restrict_eq_empty {P : RibbonPicture κ Coupon I M} {U : Set M} (h : Disjoint P.points U) :
    P.restrict U = (∅, ∅) := by
  refine Prod.ext (eq_empty_iff_forall_notMem.2 fun d hd => ?_)
    (eq_empty_iff_forall_notMem.2 fun q hq => ?_)
  · exact h.notMem_of_mem_left (.inl ⟨d, hd.1, rfl⟩) hd.2
  · obtain ⟨hq, p, hp⟩ := hq
    exact h.notMem_of_mem_left (.inr (mem_iUnion₂.2 ⟨q, hq, p, rfl⟩)) hp

/-- A picture inside a region is its part there. -/
lemma restrict_eq_self {P : RibbonPicture κ Coupon I M} {U : Set M} (h : P.points ⊆ U) :
    P.restrict U = P := by
  refine Prod.ext (Set.ext fun d => and_iff_left_of_imp fun hd => h (.inl ⟨d, hd, rfl⟩))
    (Set.ext fun q => and_iff_left_of_imp fun hq => ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, ?_⟩)
  exact h (.inr (mem_iUnion₂.2 ⟨q, hq, _, rfl⟩))

/-- A picture together with an empty one is itself. -/
lemma union_empty (P : RibbonPicture κ Coupon I M) :
    P.union (∅, ∅) = P ∧ RibbonPicture.union (∅, ∅) P = P :=
  ⟨Prod.ext (Set.union_empty _) (Set.union_empty _),
    Prod.ext (Set.empty_union _) (Set.empty_union _)⟩

end RibbonPicture

open RibbonExamples (Space)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace BranchShape

variable {x y : TangleEnd κ} {l r : List (TangleEnd κ)} (L : BranchShape l.length r.length)
  {ν : ℝ} (hν : 0 < ν)

/-- The places on the top face, from left to right. -/
def topPlace : Fin (l ++ r).length → ℝ :=
  Fin.append L.leftPlace L.rightPlace ∘ Fin.cast List.length_append

/-- The places on the top face are in their order. -/
lemma topPlace_strictMono : StrictMono L.topPlace := by
  intro i j hij
  obtain ⟨i, rfl⟩ : ∃ i', Fin.cast List.length_append.symm i' = i :=
    ⟨Fin.cast List.length_append i, rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j', Fin.cast List.length_append.symm j' = j :=
    ⟨Fin.cast List.length_append j, rfl⟩
  simp only [topPlace, comp_apply, Fin.cast_cast, Fin.cast_eq_self]
  have hij' : i < j := hij
  revert i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) <;> intro _ h <;>
    simp only [Fin.append_left, Fin.append_right]
  · exact L.leftPlace_strictMono h
  · exact (L.leftPlace_mem i).2.trans (L.rightPlace_mem j).1
  · exact absurd h (by simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega)
  · exact L.rightPlace_strictMono (by simp only [Fin.lt_def, Fin.val_natAdd] at h ⊢; omega)

/-- The places on the top face lie inside it. -/
lemma topPlace_mem (i : Fin (l ++ r).length) : L.topPlace i ∈ Ioo (-1 : ℝ) 1 := by
  simp only [topPlace, comp_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast List.length_append i)
  · simp only [Fin.append_left]
    exact ⟨(L.leftPlace_mem j).1, (L.leftPlace_mem j).2.trans L.wall_mem.2⟩
  · simp only [Fin.append_right]
    exact ⟨L.wall_mem.1.trans (L.rightPlace_mem j).1, (L.rightPlace_mem j).2⟩

/-- Above the ramps the layout of a branching diagram is a row of vertical strands. -/
theorem restrict_topSlab (e : Coupon [] [x, y]) (f : Coupon [x] l) (g : Coupon [y] r) {ε : ℝ}
    (hε : L.rampEnd ≤ 1 - ε) :
    (stepPicture (L.strand hν x y) (L.square e f g)).restrict (topSlab ε) =
      (rowPicture (l ++ r) hν L.topPlace : SpacePicture κ Coupon).restrict (topSlab ε) := by
  have key : ∀ {ι ι' : Type} (S : ι → StepStrand κ) (Q : ι' → FlatSquare κ Coupon),
      stepPicture S Q = layoutPicture (fun _ => id) S (fun _ => id) Q := fun S Q => by
    rw [← map_stepPicture_eq]
    exact Prod.ext (by simp [RibbonPicture.map, tangentMap_id]) (by simp [RibbonPicture.map])
  rw [rowPicture, key, key]
  have hget : ∀ i : Fin (l.length + r.length), (l ++ r).get (Fin.cast List.length_append.symm i) =
      Fin.append l.get r.get i := by
    refine Fin.addCases (fun i => ?_) fun i => ?_
    · simp [List.getElem_append_left]
    · simp [List.getElem_append_right]
  have hplace : ∀ i : Fin (l.length + r.length),
      L.topPlace (Fin.cast List.length_append.symm i) = Fin.append L.leftPlace L.rightPlace i :=
    fun i => by simp [topPlace]
  refine restrict_layoutPicture_eq (fun i t ht hU => ?_) (fun i t _ hU => ?_)
    (fun c hc => ?_) fun c => c.elim
  · have ht1 : t ∈ Icc (1 - ε) 1 := by
      obtain ⟨hbox, hlow⟩ := hU
      exact ⟨by simpa using hlow, (abs_le.1 (by simpa using hbox 1)).2⟩
    have hA : ∀ A, A < L.rampEnd → heightRamp A L.rampEnd t = 1 ∧
        deriv (heightRamp A L.rampEnd) t = 0 := fun A hA =>
      ⟨heightRamp_of_ge hA (hε.trans ht1.1), deriv_heightRamp hA (.inr (hε.trans ht1.1))⟩
    rcases i with k | i | i
    · exfalso
      have h2 : t ≤ L.bottom k := ht.2
      linarith [L.height_pos k, L.top_lt k, hε.trans ht1.1]
    all_goals
      obtain ⟨hr1, hd1⟩ := hA _ (L.top_lt _)
    · refine ⟨Fin.cast List.length_append.symm (Fin.castAdd _ i), rfl, ?_, rfl, ?_, ?_, ?_⟩
      · simp only [StepStrand.tip, StepStrand.vertical, hget, Fin.append_left]
        rfl
      · exact ⟨by show (-2 : ℝ) ≤ t; linarith [ht1.1, (L.bottom_pos false), (L.height_pos false),
          L.top_lt false], by show t ≤ 2; linarith [ht1.2]⟩
      · rw [StepStrand.vertical_point, strand, rampStrand_point, hr1, hplace, Fin.append_left]
        simp
      · ext k
        fin_cases k <;> simp [StepStrand.slope, StepStrand.vertical, strand, rampStrand,
          deriv_const_add, deriv_const_mul_field', hd1]
    · refine ⟨Fin.cast List.length_append.symm (Fin.natAdd _ i), rfl, ?_, rfl, ?_, ?_, ?_⟩
      · simp only [StepStrand.tip, StepStrand.vertical, hget, Fin.append_right]
        rfl
      · exact ⟨by show (-2 : ℝ) ≤ t; linarith [ht1.1, (L.bottom_pos true), (L.height_pos true),
          L.top_lt true], by show t ≤ 2; linarith [ht1.2]⟩
      · rw [StepStrand.vertical_point, strand, rampStrand_point, hr1, hplace, Fin.append_right]
        simp
      · ext k
        fin_cases k <;> simp [StepStrand.slope, StepStrand.vertical, strand, rampStrand,
          deriv_const_add, deriv_const_mul_field', hd1]
  · have ht1 : t ∈ Icc (1 - ε) 1 := by
      obtain ⟨hbox, hlow⟩ := hU
      exact ⟨by simpa [StepStrand.vertical] using hlow,
        (abs_le.1 (by simpa [StepStrand.vertical] using hbox 1)).2⟩
    have hA : ∀ A, A < L.rampEnd → heightRamp A L.rampEnd t = 1 ∧
        deriv (heightRamp A L.rampEnd) t = 0 := fun A hA =>
      ⟨heightRamp_of_ge hA (hε.trans ht1.1), deriv_heightRamp hA (.inr (hε.trans ht1.1))⟩
    obtain ⟨i, rfl⟩ : ∃ i', Fin.cast List.length_append.symm i' = i :=
      ⟨Fin.cast List.length_append i, rfl⟩
    revert i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) <;> intro _ _ <;>
      obtain ⟨hr1, hd1⟩ := hA _ (L.top_lt _)
    · refine ⟨.inr (.inl i), rfl, ?_, rfl, ?_, ?_, ?_⟩
      · simp only [StepStrand.tip, StepStrand.vertical, hget, Fin.append_left]
        rfl
      · exact ⟨by show L.bottom false + L.height false ≤ t; linarith [ht1.1, L.top_lt false],
          by show t ≤ 2; linarith [ht1.2]⟩
      · rw [StepStrand.vertical_point, strand, rampStrand_point, hr1, hplace, Fin.append_left]
        simp
      · ext k
        fin_cases k <;> simp [StepStrand.slope, StepStrand.vertical, strand, rampStrand,
          deriv_const_add, deriv_const_mul_field', hd1]
    · refine ⟨.inr (.inr i), rfl, ?_, rfl, ?_, ?_, ?_⟩
      · simp only [StepStrand.tip, StepStrand.vertical, hget, Fin.append_right]
        rfl
      · exact ⟨by show L.bottom true + L.height true ≤ t; linarith [ht1.1, L.top_lt true],
          by show t ≤ 2; linarith [ht1.2]⟩
      · rw [StepStrand.vertical_point, strand, rampStrand_point, hr1, hplace, Fin.append_right]
        simp
      · ext k
        fin_cases k <;> simp [StepStrand.slope, StepStrand.vertical, strand, rampStrand,
          deriv_const_add, deriv_const_mul_field', hd1]
  · exfalso
    obtain ⟨p, -, hlow⟩ := hc
    have h1 := (((L.square e f g c).map_mem p).2.1).2
    rcases c with _ | _ | _ <;> simp [square, centredSquare] at h1 hlow <;>
      linarith [L.top_lt false, L.top_lt true, L.bottom_pos false, L.height_pos false]

end BranchShape

end Canon.Skein

end
