import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.BoxGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Site

/-!
# The box round the last legs of the model graph

When the layout ends with the points of a grading sphere, the box round their legs meets the graph
in the lines over their places in the plane, in their order.

## Main definitions

* `Canon.JohnsonModel.boxStep`, `Canon.JohnsonModel.boxMid`: the size and the middle of the box.

## Main results

* `Canon.JohnsonModel.boxMap_slot`, `Canon.JohnsonModel.boxMap_mem_graph_iff_slotSet`
* `Canon.JohnsonModel.exists_differential_boxMap_slice`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open DecoratedSurface (gradingSlots gradingCoordinate)
open SphereHandle (slice slice_apply slotSet)
open StandardSurface (Space)

universe u v

variable (l : Layout)

/-- The step of the box round the last legs: half a step of the tracks when only two are boxed. -/
def boxStep (k : ℤ) : ℝ :=
  if k = 0 then 1 / (4 * ((l.points : ℝ) + 1)) else 1 / (2 * ((l.points : ℝ) + 1))

/-- The middle of the box round the last legs. -/
def boxMid (k : ℤ) : ℝ := l.pointTrack (l.points - 1) - boxStep l k

lemma boxStep_pos (k : ℤ) : 0 < boxStep l k := by
  unfold boxStep
  split_ifs <;> positivity

variable {l} {k : ℤ} {n : ℕ}

lemma one_le_points (hn : l.points = n + (gradingSlots k).length) : 2 ≤ l.points := by
  by_cases hk : k = 0 <;> simp [gradingSlots, hk] at hn <;> omega

lemma pointTrack_pred (hn : l.points = n + (gradingSlots k).length) :
    l.pointTrack (l.points - 1) = (l.points : ℝ) / (2 * ((l.points : ℝ) + 1)) := by
  have h : 1 ≤ l.points := le_trans one_le_two (one_le_points hn)
  rw [Layout.pointTrack, Nat.cast_sub h, Nat.cast_one, sub_add_cancel]

/-- The box lies over the strip of the tracks. -/
lemma boxMid_mem (hn : l.points = n + (gradingSlots k).length) :
    -(1 / 2) ≤ boxMid l k - 3 / 2 * boxStep l k ∧ boxMid l k + 3 / 2 * boxStep l k ≤ 1 := by
  have h2 : (2 : ℝ) ≤ l.points := by exact_mod_cast one_le_points hn
  have hs : 0 < boxStep l k := boxStep_pos l k
  have hle : boxStep l k ≤ 1 / 6 := by
    unfold boxStep
    split_ifs <;> exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ht : (l.points : ℝ) / (2 * ((l.points : ℝ) + 1)) ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩
  rw [boxMid, pointTrack_pred hn]
  constructor <;> linarith [ht.1, ht.2]

/-- The tracks are at whole steps from the middle of the box. -/
lemma exists_int_boxMid (hn : l.points = n + (gradingSlots k).length) (j : ℕ) :
    ∃ z : ℤ, l.pointTrack j = boxMid l k + z * boxStep l k := by
  rw [boxMid, pointTrack_pred hn, boxStep, Layout.pointTrack]
  split_ifs
  · exact ⟨2 * ((j : ℤ) - l.points) + 3, by push_cast; field_simp; ring⟩
  · exact ⟨(j : ℤ) - l.points + 2, by push_cast; field_simp; ring⟩

/-- The places are at whole steps in the span of the box. -/
lemma boxSpan_gradingCoordinate (j : Fin 3) :
    3 / 2 * boxSpan (gradingCoordinate j 0) = (j.1 : ℝ) - 1 := by
  have h0 : gradingCoordinate j 0 = ![-(1 / 2 : ℝ), 0, 1 / 2] j := by
    fin_cases j <;> simp [gradingCoordinate, neg_div]
  rw [h0]
  fin_cases j <;> dsimp
  · rw [boxSpan_neg, boxSpan_half]; norm_num
  · rw [boxSpan_zero]; norm_num
  · rw [boxSpan_half]; norm_num

lemma gradingSlots_val {k : ℤ} (i : Fin (gradingSlots k).length) :
    (((gradingSlots k).get i).1 : ℝ) = if k = 0 then 2 * (i.1 : ℝ) else i.1 := by
  obtain ⟨i, hi⟩ := i
  by_cases hk : k = 0 <;> simp [gradingSlots, hk] at hi ⊢ <;> interval_cases i <;> simp

/-- The track of a slot is over its place. -/
lemma pointTrack_slot (hn : l.points = n + (gradingSlots k).length)
    (i : Fin (gradingSlots k).length) :
    l.pointTrack (n + i) = boxMid l k +
      3 / 2 * boxStep l k * boxSpan (gradingCoordinate ((gradingSlots k).get i) 0) := by
  rw [mul_right_comm, boxSpan_gradingCoordinate, gradingSlots_val, boxMid, pointTrack_pred hn,
    boxStep, Layout.pointTrack]
  by_cases hk : k = 0 <;> simp [gradingSlots, hk] at hn ⊢ <;>
    · rw [hn]
      push_cast
      field_simp
      ring

/-- The place of a slot in the box is the crossing of its leg. -/
theorem boxMap_slot (hn : l.points = n + (gradingSlots k).length)
    (i : Fin (gradingSlots k).length) :
    boxMap (boxMid l k) (boxStep l k) (slice (gradingCoordinate ((gradingSlots k).get i))) =
      crossPlace l (n + i) := by
  rw [slice_apply, boxMap_axis _ _ _ (by simp [gradingCoordinate]), crossPlace,
    pointTrack_slot hn i]
  simp [boxRise, lift_three_tenths]

/-- The box takes the first direction of a slice to a positive multiple of that of the row. -/
theorem exists_differential_boxMap_slice {mid w : ℝ} (hw : 0 < w) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ a : ℝ, 0 < a ∧
      (differential (𝓡 3) (𝓡 3) (boxMap mid w) (slice x) (slice (EuclideanSpace.single 0 1)) :
        Space) = a • EuclideanSpace.single 0 1 := by
  obtain ⟨d, hd, hspan⟩ : ∃ d, 0 < d ∧ HasDerivAt boxSpan d (x 0) := by
    refine ⟨_, ?_, (ratio_facts (c := 5 / 16) (by norm_num) (x 0)).2⟩
    positivity
  refine ⟨3 / 2 * w * d, by positivity, ?_⟩
  have hcd : ContDiff ℝ ∞ (boxMap mid w) :=
    contMDiff_iff_contDiff.1 (boxMap_chart (mid := mid) hw).1.contMDiff
  set v : Space := slice (EuclideanSpace.single 0 1) with hv
  have hline : HasDerivAt (fun t : ℝ => slice x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (slice x)
  have h0 : slice x + (0 : ℝ) • v = slice x := by simp
  have h1 := ((hcd.differentiable (by simp) (slice x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
    h0.symm)
  rw [differential, mfderiv_eq_fderiv]
  have hspan' : HasDerivAt (fun t : ℝ => boxSpan (x 0 + t)) d 0 :=
    HasDerivAt.comp_const_add (x 0) 0 (by simpa using hspan)
  have e : boxMap mid w ∘ (fun t : ℝ => slice x + t • v) = fun t : ℝ =>
      boxMap mid w (slice x) +
        (3 / 2 * w * (boxSpan (x 0 + t) - boxSpan (x 0))) • (EuclideanSpace.single 0 1 : Space) :=
          by
    funext t
    ext i
    fin_cases i <;> simp [boxMap, hv, slice_apply]
    ring
  rw [e] at h1
  refine h1.unique ?_
  simpa using ((((hspan'.sub_const (boxSpan (x 0))).const_mul (3 / 2 * w))).smul_const
    (EuclideanSpace.single 0 1 : Space)).const_add (boxMap mid w (slice x))

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (C : Colouring l κ) (B : Boxes C Coupon)

/-- The box meets the graph in the lines over the places of the slots. -/
theorem boxMap_mem_graph_iff_slotSet (hn : l.points = n + (gradingSlots k).length) (y : Space) :
    boxMap (boxMid l k) (boxStep l k) y ∈ (graph C B).1.image ↔
      (!₂[y 1, y 2] : EuclideanSpace ℝ (Fin 2)) ∈ slotSet k := by
  rw [boxMap_mem_graph_iff C B (boxStep_pos l k)]
  constructor
  · rintro ⟨j, hy, hj⟩
    have hmem := (boxMap_mem (mid := boxMid l k) (boxStep_pos l k) y).1
    rw [show boxMap (boxMid l k) (boxStep l k) y 0 = l.pointTrack j by simp [boxMap, hj]] at hmem
    have hlo : n ≤ j.1 := by
      by_contra hlt
      have hn0 : (j.1 : ℝ) + 1 ≤ n := by exact_mod_cast not_le.1 hlt
      have h1 := hmem.1
      rw [boxMid, pointTrack_pred hn, boxStep, Layout.pointTrack] at h1
      by_cases hk : k = 0 <;> simp [gradingSlots, hk] at hn
      · have hR : (l.points : ℝ) = n + 2 := by exact_mod_cast hn
        simp only [hk, if_true, hR] at h1
        field_simp at h1
        linarith
      · have hR : (l.points : ℝ) = n + 3 := by exact_mod_cast hn
        simp only [hk, if_false, hR] at h1
        field_simp at h1
        linarith
    refine ⟨⟨j - n, by omega⟩, ?_⟩
    have ht := pointTrack_slot hn ⟨j - n, by omega⟩
    rw [Nat.add_sub_cancel' hlo, hj] at ht
    have hy1 := strictMono_boxSpan.injective (mul_left_cancel₀
      (by linarith [boxStep_pos l k] : 3 / 2 * boxStep l k ≠ 0) (add_left_cancel ht))
    ext m
    fin_cases m
    · simpa using hy1.symm
    · simp [gradingCoordinate, hy]
  · rintro ⟨i, hi⟩
    have h1 : y 1 = gradingCoordinate ((gradingSlots k).get i) 0 := by
      simpa using (congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) hi).symm
    have h2 : y 2 = 0 := by
      simpa [gradingCoordinate] using (congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) hi).symm
    exact ⟨⟨n + i, by omega⟩, h2, by rw [h1]; exact pointTrack_slot hn i⟩

end Canon.JohnsonModel

end
