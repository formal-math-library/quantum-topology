import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Bounds.Cases
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Bounds.Concave
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Bounds.Edge
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Bounds.Level

/-!
# The bounds of the continued rate of `7₂` around its saddle

The majorant is convex along the imaginary rays from the real points, so its bounds at the real
points, on the shifted polytopes and on the contour bound the continued rate on the sides and on
the segments towards the contour.

## Main results

* `upperRate_frontier_lt`, `realValue_lt_of_notMem_interior`, `upperRate_line_lt`,
  `upperRate_side_lt`, `upperRate_segment_lt`
-/

noncomputable section

open Complex Set
open scoped Real

namespace VolumeConjecture.Expansion.SevenTwo

open GridTable BoundCase

/-- The step and the height, in units of `2⁻²³`, of the tangent behind an affine bound. -/
def edgeTangent : Option (Fin 3) → Fin 3 → ℕ × ℕ
  | none => ![(36, 3014656), (36, 3014656), (23, 1245184)]
  | some i => ![![(36, 1998848), (36, 0), (23, 0)], ![(36, 786432), (36, 0), (23, 786432)],
      ![(36, 917504), (36, 917504), (23, 917504)]] i

/-- The affine bounds of a case. -/
def edgeOf : Option (Fin 3) → Fin 3 → ℤ × ℤ
  | none => baseEdge
  | some i => lineEdge i

/-- The affine bound follows from the bounds of the height and of its slope at the tangent. -/
def edgePasses (e : ℤ × ℤ) (cw : ℕ × ℕ) : Bool :=
  (((heightLower cw.1 cw.2).bind fun h => (angleLower cw.1 cw.2).bind fun l =>
    (angleUpper cw.1 cw.2).map fun u => decide (u * cw.2 - h * 2 ^ 23 ≤ e.1 * 2 ^ 23) &&
      decide (piUp - l * 2 ^ 10 ≤ e.2 * 2 ^ 10))).getD false

theorem check_edges :
    ((([none, some 0, some 1, some 2] : List (Option (Fin 3))).all fun o =>
      (List.finRange 3).all fun j => edgePasses (edgeOf o j) (edgeTangent o j))) = true := by
  decide +kernel

theorem lowEnd_eq (o : Option (Fin 3)) (j : Fin 3) :
    lowEnd j = -(((edgeTangent o j).1 : ℝ) / 256) := by
  rcases o with - | i
  · fin_cases j <;> norm_num [lowEnd, edgeTangent]
  · fin_cases i <;> fin_cases j <;> norm_num [lowEnd, edgeTangent]

/-- The affine bounds of all cases hold. -/
theorem termHeight_lowEnd_le (o : Option (Fin 3)) (j : Fin 3) (b : ℝ) :
    termHeight (lowEnd j) b ≤
      ((edgeOf o j).1 : ℝ) / 2 ^ 30 + ((edgeOf o j).2 : ℝ) / 2 ^ 30 * |b| := by
  have hc := check_edges
  simp only [List.all_eq_true] at hc
  have h := hc o (by rcases o with - | i <;> [simp; (fin_cases i <;> simp)]) j (List.mem_finRange j)
  have hm := lowEnd_mem j
  rw [lowEnd_eq o j] at hm ⊢
  set p := edgeTangent o j
  set e := edgeOf o j
  simp only [edgePasses, Option.getD_eq_iff, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, and_false, or_false] at h
  obtain ⟨v, hv, l, hl, u, hu, h1, h2⟩ := h
  have hU : ((GridTable.unit : ℕ) : ℝ) = 2 ^ 30 := by norm_num [GridTable.unit]
  have a1 := heightLower_le hv
  have a2 := angleLower_le hl
  have a3 := le_angleUpper hu
  rw [hU, ← le_div_iff₀ (by positivity)] at a3
  rw [hU, ← div_le_iff₀ (by positivity)] at a1 a2
  refine (termHeight_neg_le_affine (B := (p.2 : ℝ) / 2 ^ 23)
    ⟨by linarith [hm.2], by linarith [hm.1]⟩ (by positivity) a1 a2 a3 b).trans ?_
  have k1 : (u : ℝ) / 2 ^ 30 * (p.2 / 2 ^ 23) - v / 2 ^ 30 ≤ e.1 / 2 ^ 30 := by
    have : ((u * p.2 - v * 2 ^ 23 : ℤ) : ℝ) ≤ ((e.1 * 2 ^ 23 : ℤ) : ℝ) := Int.cast_le.2 h1
    push_cast at this
    linarith
  have k2 : π - (l : ℝ) / 2 ^ 30 ≤ e.2 / 2 ^ 30 := by
    have : ((piUp - l * 2 ^ 10 : ℤ) : ℝ) ≤ ((e.2 * 2 ^ 10 : ℤ) : ℝ) := Int.cast_le.2 h2
    push_cast at this
    linarith [pi_bounds.2]
  exact add_le_add k1 (mul_le_mul_of_nonneg_right k2 (abs_nonneg b))

variable {u : ℂ} {x : Fin 3 → ℝ}

theorem level_le (hu : saddleRoot.IsRoot u) :
    (level : ℝ) / 2 ^ 30 ≤ (sumData.potential (saddleData.point u)).re :=
  le_re_potential_saddle hu

theorem upperRate_le_case (o : Option (Fin 3)) (hx : x ∈ region) (y : Fin 3 → ℝ) :
    sumData.upperRate (complexPoint x y) ≤
      majorant (fun j => (((edgeOf o j).1 : ℝ) / 2 ^ 30, ((edgeOf o j).2 : ℝ) / 2 ^ 30)) x y := by
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, h3, h3'⟩ := hx
  refine upperRate_le_majorant (termHeight_lowEnd_le o) ⟨h0, by linarith⟩ fun j => ?_
  fin_cases j <;> constructor <;> simp [argMap, lowEnd] <;> linarith

/-- The majorant bounds the continued rate with the affine bounds of the real points. -/
theorem upperRate_le_base (hx : x ∈ region) (y : Fin 3 → ℝ) :
    sumData.upperRate (complexPoint x y) ≤ majorant realCase.edgeBound x y :=
  upperRate_le_case none hx y

/-- The majorant bounds the continued rate with the affine bounds of an axis. -/
theorem upperRate_le_line (hx : x ∈ region) (i : Fin 3) (σ : ℤ) (y : Fin 3 → ℝ) :
    sumData.upperRate (complexPoint x y) ≤ majorant (lineCase i σ).edgeBound x y :=
  upperRate_le_case (some i) hx y

/-- **On the frontier** the continued rate at real points is below the saddle value. -/
theorem upperRate_frontier_lt (hu : saddleRoot.IsRoot u) (hx : x ∈ frontier region) :
    sumData.upperRate (complexPoint x 0) < (sumData.potential (saddleData.point u)).re :=
  (upperRate_le_base (frontier_cases hx).1 0).trans_lt
    ((majorant_real_lt hx).trans_le (level_le hu))

/-- **Outside the polytope** the real value is below the saddle value. -/
theorem realValue_lt_of_notMem_interior (hu : saddleRoot.IsRoot u)
    (hj : ∀ j, (sumData.term j).realArg x ∈ Icc (0 : ℝ) 1) (hx : x ∉ interior region) :
    sumData.realValue x < (sumData.potential (saddleData.point u)).re :=
  (realValue_lt_level hj hx).trans_le (level_le hu)

/-- A height along an axis is a multiple of the largest one of its sign. -/
theorem exists_smul_axis {y : ℝ} {i : Fin 3} (hy : |y| ≤ axisHeight i) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ |y| / axisHeight i ∈ Icc (0 : ℝ) 1 ∧
      y • axisDir i = (|y| / axisHeight i) • (((σ : ℝ) * axisHeight i) • axisDir i) := by
  have hY : 0 < axisHeight i := by fin_cases i <;> norm_num [axisHeight]
  have hmem : |y| / axisHeight i ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hY).2 hy⟩
  rcases le_total 0 y with h | h
  · refine ⟨1, .inl rfl, hmem, ?_⟩
    rw [smul_smul, Int.cast_one, one_mul, div_mul_cancel₀ _ hY.ne', abs_of_nonneg h]
  · refine ⟨-1, .inr rfl, hmem, ?_⟩
    rw [smul_smul, Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg, div_mul_cancel₀ _ hY.ne',
      abs_of_nonpos h, neg_neg]

/-- **On a shifted polytope** the continued rate is below the saddle value plus the linear term. -/
theorem upperRate_line_lt (hu : saddleRoot.IsRoot u) (hx : x ∈ region) {i : Fin 3} {y : ℝ}
    (hy : |y| = axisHeight i) :
    sumData.upperRate (complexPoint x (y • axisDir i)) - 2 * π * axisHeight i <
      (sumData.potential (saddleData.point u)).re := by
  obtain ⟨σ, hσ, -, e⟩ := exists_smul_axis hy.le
  have hY : axisHeight i ≠ 0 := by fin_cases i <;> norm_num [axisHeight]
  rw [e, hy, div_self hY, one_smul]
  have := upperRate_le_line hx i σ (((σ : ℝ) * axisHeight i) • axisDir i)
  linarith [majorant_line_lt hx i hσ, level_le hu]

/-- **On the sides** the continued rate is below the saddle value plus the linear term. -/
theorem upperRate_side_lt (hu : saddleRoot.IsRoot u) (hx : x ∈ frontier region) {i : Fin 3}
    {y : ℝ} (hy : |y| ≤ axisHeight i) :
    sumData.upperRate (complexPoint x (y • axisDir i)) - 2 * π * |y| <
      (sumData.potential (saddleData.point u)).re := by
  obtain ⟨σ, hσ, hs, e⟩ := exists_smul_axis hy
  have hm := (frontier_cases hx).1
  have hY : axisHeight i ≠ 0 := by fin_cases i <;> norm_num [axisHeight]
  rw [e]
  set s := |y| / axisHeight i with hs'
  have h1 := (upperRate_le_line hm i σ _).trans
    (majorant_smul_le (y := ((σ : ℝ) * axisHeight i) • axisDir i) (by linarith [hm.1.2]) hs)
  have h0 : majorant (lineCase i σ).edgeBound x 0 < (level : ℝ) / 2 ^ 30 :=
    (majorant_zero_mono fun j => div_le_div_of_nonneg_right
      (Int.cast_le.2 (lineEdge_le_baseEdge i j)) (by positivity)).trans_lt (majorant_real_lt hx)
  have h2 := majorant_line_lt hm i hσ
  have hl := level_le hu
  have habs : |y| = s * axisHeight i := (div_mul_cancel₀ _ hY).symm
  rcases hs.1.eq_or_lt with h | h
  · rw [← h] at h1 habs ⊢
    rw [habs]
    simp only [sub_zero, zero_mul, one_mul, add_zero, mul_zero] at h1 ⊢
    linarith
  · have k1 := mul_lt_mul_of_pos_left h2 h
    have k2 := mul_le_mul_of_nonneg_left h0.le (sub_nonneg.2 hs.2)
    rw [habs]
    linarith

/-- The contour fits the offsets of its case. -/
theorem fits_contour (hu : saddleRoot.IsRoot u) (x : Fin 3 → ℝ) :
    contourCase.Fits x (contour u x) := by
  obtain ⟨r0, r0'⟩ := re_saddle_mem hu 0
  obtain ⟨r1, r1'⟩ := re_saddle_mem hu 1
  obtain ⟨r2, r2'⟩ := re_saddle_mem hu 2
  obtain ⟨i0, i0'⟩ := im_saddle_mem hu 0
  obtain ⟨i1, i1'⟩ := im_saddle_mem hu 1
  obtain ⟨i2, i2'⟩ := im_saddle_mem hu 2
  rw [show reBox 2 = 67738 from rfl] at r2 r2'
  rw [show imBox 2 = -104237 from rfl] at i2 i2'
  norm_num [reBox] at r0 r0' r1 r1' r2 r2'
  norm_num [imBox] at i0 i0' i1 i1' i2 i2'
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> constructor <;>
      simp [contourCase, contourOffset, planeOffset, reBox, imBox, argMap, contour] <;> linarith
  · constructor <;>
      simp [contourCase, contourOffset, planeOffset, reBox, imBox, contour, Fin.last] <;> linarith

/-- **On the segments** towards the contour over the frontier the continued rate is below the
saddle value. -/
theorem upperRate_segment_lt (hu : saddleRoot.IsRoot u) (hx : x ∈ frontier region) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    sumData.upperRate (complexPoint x (s • contour u x)) <
      (sumData.potential (saddleData.point u)).re := by
  have hm := (frontier_cases hx).1
  refine lt_of_le_of_lt ((upperRate_le_base hm _).trans
    (majorant_smul_le (by linarith [hm.1.2]) hs)) (lt_of_lt_of_le ?_ (level_le hu))
  have h0 := majorant_real_lt hx
  have h1 : majorant realCase.edgeBound x (contour u x) < (level : ℝ) / 2 ^ 30 :=
    majorant_contour_lt hx (fits_contour hu x)
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, sub_zero, one_mul, zero_mul, add_zero]
    exact h0
  · have k1 := mul_lt_mul_of_pos_left h1 h
    have k2 := mul_le_mul_of_nonneg_left h0.le (sub_nonneg.2 hs.2)
    linarith

end VolumeConjecture.Expansion.SevenTwo

end
