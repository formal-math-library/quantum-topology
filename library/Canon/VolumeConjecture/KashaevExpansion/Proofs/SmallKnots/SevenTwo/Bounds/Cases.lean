import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Bounds.BoxTest

/-!
# The boxes of the bounds of the continued rate of `7₂`

The cases are the real points of the frontier and outside the polytope, the six shifted polytopes
and the contour over the frontier.  The level lies below the real part at the saddle; the tests run
in the kernel.

## Main definitions

* `VolumeConjecture.Expansion.SevenTwo.realCase`, `lineCase`, `contourCase`.

## Main results

* `majorant_real_lt`, `majorant_line_lt`, `majorant_contour_lt`: the bounds of the majorant.
* `realValue_lt_level`: the bound outside the polytope.
-/

open Set
open scoped Real

namespace VolumeConjecture.Expansion.SevenTwo

open BoundCase

/-- The level, in units of `2⁻³⁰`. -/
def level : ℤ := 569000000

/-- The height along an axis, in units of `2⁻²⁰`. -/
def axisStep : Fin 3 → ℤ := ![249856, 98304, 114688]

/-- The affine bounds at the least arguments on the real points and the contour. -/
def baseEdge : Fin 3 → ℤ × ℤ :=
  ![(-42000000, 2270000000), (-42000000, 2270000000), (-86000000, 2330000000)]

/-- The affine bounds at the least arguments on the shifted polytopes. -/
def lineEdge : Fin 3 → Fin 3 → ℤ × ℤ :=
  ![![(-78000000, 2385000000), (-171000000, 3374000000), (-151700000, 3374000000)],
    ![(-142000000, 2800000000), (-171000000, 3374000000), (-114000000, 2550000000)],
    ![(-134500000, 2730000000), (-134500000, 2730000000), (-106500000, 2472000000)]]

/-- The changes of the four arguments along an axis. -/
def axisArgs : Fin 3 → Fin 4 → ℤ := ![![1, 0, 0, 1], ![-1, 0, 1, 0], ![1, -1, 1, 1]]

/-- The case of the real points. -/
def realCase : BoundCase where
  offset _ := (0, 0)
  slope := 0
  edge := baseEdge
  extra := 0
  level := level

/-- The case of the shift along an axis, with the sign `σ`. -/
def lineCase (j : Fin 3) (σ : ℤ) : BoundCase where
  offset i := (σ * axisArgs j i * axisStep j, σ * axisArgs j i * axisStep j)
  slope := 0
  edge := lineEdge j
  extra := axisStep j
  level := level

/-- The case of the contour. -/
def contourCase : BoundCase where
  offset := contourOffset
  slope := 3072
  edge := baseEdge
  extra := 0
  level := level

/-- The polytope in steps of the grid. -/
def regionBox : ArgBox := ⟨(-36, 210), (-36, 210), (-23, 210), (128, 252)⟩

/-- The boxes that cover the frontier. -/
def frontierBoxes : List ArgBox :=
  [⟨(-36, 210), (-36, 210), (-23, 210), (128, 128)⟩,
    ⟨(-36, 210), (-36, 210), (-23, 210), (252, 252)⟩,
    ⟨(-36, -36), (-36, 210), (-23, 210), (128, 252)⟩,
    ⟨(210, 210), (-36, 210), (-23, 210), (128, 252)⟩,
    ⟨(-36, 210), (-36, -36), (-23, 210), (128, 252)⟩,
    ⟨(-36, 210), (210, 210), (-23, 210), (128, 252)⟩,
    ⟨(-36, 210), (-36, 210), (-23, -23), (128, 252)⟩,
    ⟨(-36, 210), (-36, 210), (210, 210), (128, 252)⟩]

/-- The boxes that cover the range of the sum outside the polytope. -/
def outerBoxes : List ArgBox :=
  [⟨(0, 256), (0, 256), (0, 256), (0, 128)⟩, ⟨(0, 256), (0, 256), (0, 256), (252, 256)⟩,
    ⟨(210, 256), (0, 256), (0, 256), (0, 256)⟩, ⟨(0, 256), (210, 256), (0, 256), (0, 256)⟩,
    ⟨(0, 256), (0, 256), (210, 256), (0, 256)⟩]

theorem check_realCase : (frontierBoxes ++ outerBoxes).all (realCase.check 24) = true := by
  decide +kernel

theorem check_contourCase_first : (frontierBoxes.take 4).all (contourCase.check 24) = true := by
  decide +kernel

theorem check_contourCase_second : (frontierBoxes.drop 4).all (contourCase.check 24) = true := by
  decide +kernel

theorem check_contourCase : frontierBoxes.all (contourCase.check 24) = true := by
  rw [← List.take_append_drop 4 frontierBoxes, List.all_append, check_contourCase_first,
    check_contourCase_second]
  rfl

theorem check_line_pos0 : (lineCase 0 1).check 32 regionBox = true := by decide +kernel

theorem check_line_neg0 : (lineCase 0 (-1)).check 32 regionBox = true := by decide +kernel

theorem check_line_pos1 : (lineCase 1 1).check 32 regionBox = true := by decide +kernel

theorem check_line_neg1 : (lineCase 1 (-1)).check 32 regionBox = true := by decide +kernel

theorem check_line_pos2 : (lineCase 2 1).check 32 regionBox = true := by decide +kernel

theorem check_line_neg2 : (lineCase 2 (-1)).check 32 regionBox = true := by decide +kernel

theorem check_lineCase (j : Fin 3) :
    ((lineCase j 1).check 32 regionBox && (lineCase j (-1)).check 32 regionBox) = true := by
  rw [Bool.and_eq_true_iff]
  fin_cases j
  exacts [⟨check_line_pos0, check_line_neg0⟩, ⟨check_line_pos1, check_line_neg1⟩,
    ⟨check_line_pos2, check_line_neg2⟩]

theorem lineEdge_le_baseEdge : ∀ i j, (lineEdge i j).1 ≤ (baseEdge j).1 := by decide +kernel

variable {x y : Fin 3 → ℝ}

theorem mem_regionBox (hx : x ∈ region) : regionBox.Mem x := by
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, h3, h3'⟩ := hx
  simp only [ArgBox.Mem, Within, regionBox]
  push_cast
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩

theorem exists_mem_frontierBoxes (hx : x ∈ frontier region) :
    ∃ b ∈ frontierBoxes, b.Mem x := by
  obtain ⟨hm, h⟩ := frontier_cases hx
  obtain ⟨⟨a0, a0'⟩, ⟨a1, a1'⟩, ⟨a2, a2'⟩, a3, a3'⟩ := hm
  simp only [frontierBoxes, List.exists_mem_cons_iff, ArgBox.Mem, Within]
  push_cast
  rcases h with h | h | h | h | h | h | h | h
  · refine .inl ?_; and_intros <;> linarith
  · refine .inr (.inl ?_); and_intros <;> linarith
  · refine .inr (.inr (.inl ?_)); and_intros <;> linarith
  · refine .inr (.inr (.inr (.inl ?_))); and_intros <;> linarith
  · refine .inr (.inr (.inr (.inr (.inl ?_)))); and_intros <;> linarith
  · refine .inr (.inr (.inr (.inr (.inr (.inl ?_))))); and_intros <;> linarith
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))); and_intros <;> linarith
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))); and_intros <;> linarith

theorem fits_realCase (x : Fin 3 → ℝ) : realCase.Fits x 0 := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp [realCase, Within, argMap]
  · simp [realCase, Within]

theorem fits_lineCase (x : Fin 3 → ℝ) (j : Fin 3) (σ : ℤ) :
    (lineCase j σ).Fits x (((σ : ℝ) * axisHeight j) • axisDir j) := by
  have e : ∀ i : Fin 3,
      argMap (axisDir j) i = (axisArgs j i.castSucc : ℝ) := fun i => by
    fin_cases j <;> fin_cases i <;> simp [argMap, axisDir, axisArgs]
  have e' : axisDir j 0 = (axisArgs j (Fin.last 3) : ℝ) := by
    fin_cases j <;> simp [axisDir, axisArgs, Fin.last]
  have eY : axisHeight j * 2 ^ 20 = (axisStep j : ℝ) := by
    fin_cases j <;> norm_num [axisStep, axisHeight]
  have em : ∀ i, argMap (((σ : ℝ) * axisHeight j) • axisDir j) i =
      (σ : ℝ) * axisHeight j * argMap (axisDir j) i := fun i => by
    fin_cases i <;> simp [argMap, mul_sub]
  refine ⟨fun i => ?_, ?_⟩ <;>
    simp only [Within, lineCase, em, e, e', Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_zero,
      zero_mul, sub_zero] <;>
    constructor <;> (rw [← eY]; exact le_of_eq (by ring))

/-- On the frontier the majorant is below the level at real points. -/
theorem majorant_real_lt (hx : x ∈ frontier region) :
    majorant realCase.edgeBound x 0 < (level : ℝ) / 2 ^ 30 := by
  obtain ⟨b, hb, hm⟩ := exists_mem_frontierBoxes hx
  have h := majorant_lt (List.all_eq_true.1 check_realCase b (List.mem_append_left _ hb)) hm
    (fits_realCase x)
  simpa [realCase] using h

/-- On the frontier the majorant is below the level on the contour. -/
theorem majorant_contour_lt (hx : x ∈ frontier region) (hy : contourCase.Fits x y) :
    majorant contourCase.edgeBound x y < (level : ℝ) / 2 ^ 30 := by
  obtain ⟨b, hb, hm⟩ := exists_mem_frontierBoxes hx
  have h := majorant_lt (List.all_eq_true.1 check_contourCase b hb) hm hy
  simpa [contourCase] using h

/-- On the shifted polytopes the majorant is below the level plus the linear term. -/
theorem majorant_line_lt (hx : x ∈ region) (j : Fin 3) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    majorant (lineCase j σ).edgeBound x (((σ : ℝ) * axisHeight j) • axisDir j) -
      2 * π * axisHeight j < (level : ℝ) / 2 ^ 30 := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (check_lineCase j)
  have e : ((lineCase j σ).extra : ℝ) / 2 ^ 20 = axisHeight j := by
    fin_cases j <;> norm_num [lineCase, axisStep, axisHeight]
  have hc : (lineCase j σ).check 32 regionBox = true := by
    rcases hσ with rfl | rfl
    exacts [h1, h2]
  have h := majorant_lt hc (mem_regionBox hx) (fits_lineCase x j σ)
  rw [e] at h
  exact h

/-- With all arguments in `[0, 1]` the real value is the majorant at the real point. -/
theorem realValue_eq_majorant {l : Fin 3 → ℝ × ℝ}
    (hj : ∀ j, (sumData.term j).realArg x ∈ Icc (0 : ℝ) 1) :
    sumData.realValue x = majorant l x 0 := by
  have e : ∀ j : Fin 4, ![x 0, x 0 - x 1, x 2, x 1 - x 2] j ∈ Icc (0 : ℝ) 1 := fun j => by
    rw [← realArg_eq x j]
    exact hj j
  have e0 := e 0
  have e1 := (e 1).1
  have e2 := (e 2).1
  have e3 := (e 3).1
  simp at e0 e1 e2 e3
  have hz : argMap (0 : Fin 3 → ℝ) = 0 := by
    funext j
    fin_cases j <;> simp [argMap]
  have hb : ∀ {c a : ℝ} {p : ℝ × ℝ}, 0 ≤ a → argBound c p a 0 = termHeight a 0 := fun ha => by
    rw [argBound, if_neg ha.not_gt, ite_self]
  have hnum : numBound (x 0) 0 = -3 * termHeight (x 0) 0 := by
    rw [numBound, termHeight_one_sub e0]
    split_ifs <;> ring
  rw [DilogData.realValue, majorant, hz, Fin.sum_univ_three]
  simp only [Pi.zero_apply, hnum, hb (a := argMap x 0) (by simp [argMap]; linarith),
    hb (a := argMap x 1) (by simp [argMap]; linarith),
    hb (a := argMap x 2) (by simp [argMap]; linarith), ← termHeight_zero_right]
  show -(∑ j : Fin 4, _) = _
  simp only [realArg_eq, Fin.sum_univ_four]
  simp [linPart, argMap, sumData]
  ring

/-- Outside the polytope the real value is below the level. -/
theorem realValue_lt_level (hj : ∀ j, (sumData.term j).realArg x ∈ Icc (0 : ℝ) 1)
    (hx : x ∉ interior region) : sumData.realValue x < (level : ℝ) / 2 ^ 30 := by
  have e : ∀ j : Fin 4, ![x 0, x 0 - x 1, x 2, x 1 - x 2] j ∈ Icc (0 : ℝ) 1 := fun j => by
    rw [← realArg_eq x j]
    exact hj j
  obtain ⟨n0, n1⟩ := e 0
  obtain ⟨a0, a1⟩ := e 1
  obtain ⟨b0, b1⟩ := e 2
  obtain ⟨c0, c1⟩ := e 3
  simp at n0 n1 a0 a1 b0 b1 c0 c1
  have h : ∃ b ∈ outerBoxes, b.Mem x := by
    simp only [outerBoxes, List.exists_mem_cons_iff, ArgBox.Mem, Within]
    push_cast
    rcases le_or_gt (x 0) (1 / 2) with hn | hn
    · refine .inl ?_; and_intros <;> linarith
    rcases le_or_gt (63 / 64) (x 0) with hn' | hn'
    · refine .inr (.inl ?_); and_intros <;> linarith
    rcases le_or_gt (105 / 128) (x 0 - x 1) with ha | ha
    · refine .inr (.inr (.inl ?_)); and_intros <;> linarith
    rcases le_or_gt (105 / 128) (x 2) with hb | hb
    · refine .inr (.inr (.inr (.inl ?_))); and_intros <;> linarith
    rcases le_or_gt (105 / 128) (x 1 - x 2) with hc | hc
    · refine .inr (.inr (.inr (.inr (.inl ?_)))); and_intros <;> linarith
    exact absurd (mem_interior_region ⟨hn, hn'⟩ ⟨by linarith, ha⟩ ⟨by linarith, hb⟩
      ⟨by linarith, hc⟩) hx
  obtain ⟨b, hb, hm⟩ := h
  have h := majorant_lt (List.all_eq_true.1 check_realCase b (List.mem_append_right _ hb)) hm
    (fits_realCase x)
  rw [realValue_eq_majorant (l := realCase.edgeBound) hj]
  simpa [realCase] using h

end VolumeConjecture.Expansion.SevenTwo
