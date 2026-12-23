import Canon.Other.Proofs.Lemmas.Skein.LocalModel.BallHalfSpace

/-!
# A level of the turned ball

The ball turned to the half space and straightened at the origin carries the vertical segments
near the axis to arcs of circles. Near the level of the image of the origin these show only their
straight parts and, far to the right, one further vertical piece for each segment below the
origin.

## Main definitions

* `Canon.Skein.BallHalfSpace.rightBranch`: the place of that piece.

## Main results

* `Canon.Skein.BallHalfSpace.linear_or_right_of_level`
* `Canon.Skein.BallHalfSpace.exists_right`
* `Canon.Skein.BallHalfSpace.right_branch`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped ContDiff

namespace Canon.Skein.BallHalfSpace

open StarCube (denom)

variable {u : Space} {a y : ℝ}

/-- The turned ball is the lower half space. -/
lemma halfSpaceMap_one_neg_iff (hd : denom u ≠ 0) : halfSpaceMap u 1 < 0 ↔ ‖u‖ < 1 := by
  have hpos : 0 < denom u := (denom_nonneg u).lt_of_ne' hd
  rw [(halfSpaceMap_apply u).2.1, div_lt_iff₀ hpos, zero_mul, sub_neg,
    ← sq_lt_one_iff₀ (norm_nonneg u), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- A point in the open ball is not the pole. -/
lemma denom_ne_zero_of_norm_lt (hu : ‖u‖ < 1) : denom u ≠ 0 := fun h => by
  rw [denom_eq_zero_iff.1 h] at hu
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three] at hu

/-- The place at height `y` of the right branch of the segment at place `a`. -/
def rightBranch (a y : ℝ) : ℝ := 1 / a + √((1 / a) ^ 2 - (1 - y) ^ 2)

/-- The right branch is far to the right. -/
lemma le_rightBranch (a y : ℝ) : 1 / a ≤ rightBranch a y :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

/-- The right branch depends continuously on the height. -/
lemma continuous_rightBranch (a : ℝ) : Continuous (rightBranch a) := by
  unfold rightBranch; fun_prop

/-- Segments further to the left have their right branches further to the right. -/
lemma rightBranch_lt_of_lt {a' : ℝ} (ha : 0 < a) (h : a < a') :
    rightBranch a' y < rightBranch a y :=
  add_lt_add_of_lt_of_le (one_div_lt_one_div_of_lt ha h) <| Real.sqrt_le_sqrt <|
    sub_le_sub_right (pow_le_pow_left₀ (by have := ha.trans h; positivity)
      (one_div_le_one_div_of_le ha h.le) 2) _

/-- A point low on a segment at place `a` is carried to the right branch, downwards. -/
theorem right_branch (hu : u 2 = 0) (ha : 0 < u 0) (hball : ‖u‖ < 1) (ht : u 1 < -1 + u 0) :
    halfSpaceMap u 2 = 0 ∧ halfSpaceMap u 0 = rightBranch (u 0) (halfSpaceMap u 1) ∧
      fderiv ℝ halfSpaceMap u (EuclideanSpace.single 1 1) 1 < 0 := by
  have hd := denom_ne_zero_of_norm_lt hball
  have hlow : -1 < u 1 :=
    (abs_lt.1 ((PiLp.norm_apply_le u 1).trans_lt hball)).1
  have hW : (u 1 + 1) ^ 2 < u 0 ^ 2 := by nlinarith
  have hD : denom u = u 0 ^ 2 + (u 1 + 1) ^ 2 := by simp [denom, hu]
  obtain ⟨h0, h1, h2⟩ := halfSpaceMap_apply u
  refine ⟨by rw [h2, hu]; simp, ?_, ?_⟩
  · have hpos : 0 < denom u := (denom_nonneg u).lt_of_ne' hd
    have hge : 1 / u 0 ≤ halfSpaceMap u 0 := by
      rw [h0, div_le_div_iff₀ ha hpos]
      nlinarith
    have hsq : (halfSpaceMap u 0 - 1 / u 0) ^ 2 =
        (1 / u 0) ^ 2 - (1 - halfSpaceMap u 1) ^ 2 := by
      rw [h0, h1, hu, hD]
      have := hD ▸ hd
      field_simp
      ring
    rw [rightBranch, ← hsq, Real.sqrt_sq (sub_nonneg.2 hge)]
    ring
  · rw [(fderiv_halfSpaceMap_apply hu hd (v := EuclideanSpace.single 1 1) (by simp)).2.1]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_ne_zero hd)
    simp
    linarith

/-- Each height below zero is taken on the right branch. -/
theorem exists_right (ha : 0 < a) (hy : y < 0) (hy' : 1 - y < 1 / a) :
    ∃ t, ‖(!₂[a, t, 0] : Space)‖ < 1 ∧ t < -1 + a ∧
      halfSpaceMap !₂[a, t, 0] = !₂[rightBranch a y, y, 0] := by
  set X := rightBranch a y
  have hXa : 1 / a ≤ X := le_rightBranch a y
  have hX : 0 < X := (one_div_pos.2 ha).trans_le hXa
  have hsq : (X - 1 / a) ^ 2 = (1 / a) ^ 2 - (1 - y) ^ 2 := by
    have hle : (1 - y) ^ 2 ≤ (1 / a) ^ 2 := pow_le_pow_left₀ (by linarith) hy'.le 2
    simp only [X, rightBranch, add_sub_cancel_left]
    exact Real.sq_sqrt (by linarith)
  refine ⟨a * (1 - y) / X - 1, ?_, ?_, ?_⟩
  all_goals set u : Space := !₂[a, a * (1 - y) / X - 1, 0] with hu
  case refine_2 =>
    rw [neg_add_eq_sub, sub_lt_sub_iff_right, div_lt_iff₀ hX]
    exact mul_lt_mul_of_pos_left (hy'.trans_le hXa) ha
  all_goals
    have hden : denom u = 2 * a / X := by
      simp [hu, denom]
      field_simp at hsq ⊢
      linear_combination (norm := (field_simp; ring_nf)) hsq / a
    have hd : denom u ≠ 0 := by rw [hden]; positivity
    have key : halfSpaceMap u = !₂[X, y, 0] := by
      obtain ⟨h0, h1, h2⟩ := halfSpaceMap_apply u
      ext i
      fin_cases i
      · show halfSpaceMap u 0 = X
        rw [h0, hden]
        simp [hu]
        field_simp
      · have e : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1 = denom u - 2 * (u 1 + 1) := by
          simp [denom]; ring
        simp [h1, e, hden]
        simp [hu]
        field_simp
        ring
      · show halfSpaceMap u 2 = 0
        rw [h2]
        simp [hu]
  · refine (halfSpaceMap_one_neg_iff hd).1 ?_
    rw [key]
    simpa using hy
  · exact key

section Straightened

variable {ρ : ℝ} {Ψ : AmbientIsotopy} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 100)
  (hfix : ∀ u : Space, 2 * ρ ≤ ‖u‖ → Ψ.toFun 1 u = u)
  (hlin : ∀ u : Space, ‖u‖ ≤ ρ → halfSpaceMap (Ψ.toFun 1 u) = centre + (2 : ℝ) • u)
  (hnear : ∀ u : Space, ‖u‖ ≤ 3 * ρ → ‖Ψ.toFun 1 u‖ ≤ 5 * ρ ∧
    ‖fderiv ℝ (halfSpaceMap ∘ Ψ.toFun 1) u - (2 : ℝ) • ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4)

include hρ hρ' hlin hnear in
/-- Near the origin the straightened map is close to the doubling. -/
lemma norm_sub_linear_le (hu : ‖u‖ ≤ 3 * ρ) :
    ‖halfSpaceMap (Ψ.toFun 1 u) - (centre + (2 : ℝ) • u)‖ ≤ ‖u‖ / 4 := by
  have hΨ : ContDiff ℝ ∞ (Ψ.toFun 1) := Ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have h := (convex_closedBall (0 : Space) (3 * ρ)).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (f := halfSpaceMap ∘ Ψ.toFun 1) (φ := (2 : ℝ) • ContinuousLinearMap.id ℝ Space)
    (fun x hx => ((contDiffAt_halfSpaceMap (denom_ne_zero_of_norm_lt ?_)).differentiableAt
      (by simp)).comp x (hΨ.differentiable (by simp) x))
    (fun x hx => (hnear x (mem_closedBall_zero_iff.1 hx)).2)
    (mem_closedBall_self (by linarith)) (mem_closedBall_zero_iff.2 hu)
  · rw [comp_apply, comp_apply, hlin 0 (by simpa using hρ.le)] at h
    refine le_of_eq_of_le ?_ (h.trans_eq (by rw [sub_zero]; ring))
    congr 1
    simp
    abel
  · exact ((hnear x (mem_closedBall_zero_iff.1 hx)).1).trans_lt (by linarith)

include hρ hρ' hfix hlin hnear in
/-- At a small distance from the level of the origin a point of a segment is either close to the
origin or low on the segment. -/
theorem linear_or_right_of_level (hu : u 2 = 0) (ha : ρ / 8 ≤ u 0) (ha' : u 0 ≤ ρ / 2)
    (hball : ‖u‖ < 1) (hy : |halfSpaceMap (Ψ.toFun 1 u) 1 + 1| ≤ ρ ^ 2 / 100) :
    ‖u‖ < ρ ∨ 2 * ρ < ‖u‖ ∧ u 1 < -1 + u 0 := by
  refine or_iff_not_imp_left.2 fun hge => ?_
  have hge : ρ ≤ ‖u‖ := not_lt.1 hge
  have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu]
  have hρsq : ρ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ hρ.le hge 2
  have hasq : u 0 ^ 2 ≤ ρ ^ 2 / 4 := by nlinarith
  by_cases h3 : ‖u‖ ≤ 3 * ρ
  · exfalso
    have hd := (PiLp.norm_apply_le _ 1).trans (norm_sub_linear_le hρ hρ' hlin hnear h3)
    simp [centre] at hd
    have h2 : ‖u‖ ≤ 2 * |u 1| := by nlinarith [sq_abs (u 1), norm_nonneg u, abs_nonneg (u 1)]
    rcases abs_cases (u 1) with ⟨he, -⟩ | ⟨he, -⟩ <;> nlinarith [abs_le.1 hd, abs_le.1 hy]
  have h3 : 3 * ρ < ‖u‖ := not_le.1 h3
  refine ⟨by linarith, ?_⟩
  rw [hfix u (by linarith)] at hy
  have hden := denom_ne_zero_of_norm_lt hball
  have hpos : 0 < denom u := (denom_nonneg u).lt_of_ne' hden
  have hle : denom u ≤ 4 := by
    simp only [denom, hu]
    nlinarith [(abs_lt.1 ((PiLp.norm_apply_le u 1).trans_lt hball)).2]
  have he : halfSpaceMap u 1 + 1 = 2 * (u 0 ^ 2 + u 1 ^ 2 + u 1) / denom u := by
    rw [(halfSpaceMap_apply u).2.1, div_add_one hden]
    congr 1
    simp only [denom, hu]
    ring
  have hsmall : |u 0 ^ 2 + u 1 ^ 2 + u 1| ≤ ρ ^ 2 / 50 := by
    rw [he, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul, abs_two] at hy
    nlinarith
  obtain ⟨hl, hr⟩ := abs_le.1 hsmall
  have h8 : (2 * ρ) ^ 2 ≤ u 1 ^ 2 := by nlinarith
  by_contra hlow
  have hlow : -1 + u 0 ≤ u 1 := not_lt.1 hlow
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  rcases le_total 0 (u 1) with ht | ht
  · rw [mul_pow] at h8
    linarith [sq_nonneg (u 0)]
  have ht2 : u 1 ≤ -(2 * ρ) := by
    have := sq_le_sq.1 h8
    rw [abs_of_pos (by linarith), abs_of_nonpos ht] at this
    linarith
  -- a convex quadratic below its chord
  have p1 : (u 1 + 2 * ρ) * (u 1 + 1 - u 0) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have p2 : (u 1 + 1 - u 0) * (u 0 - 2 * ρ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have p3 : u 0 * (4 * u 0 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have p4 : ρ * ρ ≤ 1 / 100 * ρ := mul_le_mul_of_nonneg_right hρ' hρ.le
  linarith

end Straightened

end Canon.Skein.BallHalfSpace

end
