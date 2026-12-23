import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Progress
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.GraphFamily

/-!
# The stages of straightening a saddle

The graph of a saddle first goes straight to the one of its tilt and form at the centre; later
these follow a given path to the model, and last the centre moves to the origin and the intervals
to given ones, the last coordinate at the squared rate.  Every stage is the graph of a saddle
again, naturally in the simplex.

## Main definitions

* `TangleGeneral.Higher.SaddleGraph.StraightPath`: paths of tilts and forms to the model.
* `TangleGeneral.Higher.SaddleGraph.staged`: the saddle at a progress.
* `TangleGeneral.Higher.movedIntervals`: the intervals at a progress.

## Main results

* `TangleGeneral.Higher.SaddleGraph.staged_upTo_zero`, `staged_spatial`: start and naturality.
-/

open Set Function HigherBord
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j l m : ℕ}

/-- **A coordinate off the rows is less than the gap**: there are at most `n` rows. -/
theorem abs_lt_of_weighted_sum {k n j : ℕ} (hj : j ≤ n) (a : Fin (k + n) → ℝ) {M Y h : ℝ}
    (hrows : ∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j → |a r| ≤ M) (hY : 0 < Y) (hM : M ≤ 3 * Y)
    (hh : ∑ r, morseWeight k n j r * a r ^ 2 = h) (hhY : h ≤ 3 * Y ^ 2) {i : Fin (k + n)}
    (hi : ¬ k + n ≤ (i : ℕ) + j) : |a i| < Y := by
  let S := Finset.univ.filter fun r : Fin (k + n) ↦ k + n ≤ (r : ℕ) + j
  have hS : (S.card : ℝ) ≤ n := by
    have hc : S.card ≤ j := (Finset.card_le_card_of_injOn (t := Finset.range j)
      (fun r : Fin (k + n) ↦ k + n - 1 - (r : ℕ))
      (fun r hr ↦ Finset.mem_coe.2 (Finset.mem_range.2 (by
        show k + n - 1 - (r : ℕ) < j
        have := (Finset.mem_filter.1 hr).2
        have := r.isLt
        omega)))
      fun r _ r' _ e ↦ Fin.ext (by
        have := r.isLt
        have := r'.isLt
        simp only at e
        omega)).trans (Finset.card_range j).le
    exact_mod_cast hc.trans hj
  have hle : ∀ r, (if r = i then 40 * ((n : ℝ) + 1) * a r ^ 2 else 0) ≤
      morseWeight k n j r * a r ^ 2 + if r ∈ S then 27 * Y ^ 2 else 0 := fun r ↦ by
    by_cases hr : k + n ≤ (r : ℕ) + j
    · rw [if_neg fun e ↦ hi (by rw [← e]; exact hr), morseWeight_row hj hr,
        if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩)]
      have h₁ : |a r| ≤ 3 * Y := (hrows r hr).trans hM
      nlinarith [sq_abs (a r), abs_nonneg (a r)]
    · rw [morseWeight_other hj hr, if_neg (show r ∉ S by simp [S, hr]), add_zero]
      split_ifs
      · rfl
      · positivity
  have h := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hle r
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hh] at h
  refine abs_lt_of_sq_lt_sq ?_ hY.le
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [sq_pos_of_pos hY]

namespace SaddleGraph

variable (Γ : SaddleGraph k n j l)

/-- **Paths of tilts and forms** from those of a saddle at the centre to those of an end which is
narrow off the rows, as the model over its plane is. -/
structure StraightPath where
  /-- The tilts. -/
  tilt : ℝ → ExtSimplex l → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)
  /-- The forms. -/
  form : ℝ → ExtSimplex l → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ
  /-- The tilts move smoothly. -/
  contDiff_tilt : ContDiff ℝ ∞ fun p : ℝ × (Fin (l + 1) → ℝ) ↦ tilt p.1 (toSimplex p.2)
  /-- So do the forms. -/
  contDiff_form : ContDiff ℝ ∞ fun p : ℝ × (Fin (l + 1) → ℝ) ↦ form p.1 (toSimplex p.2)
  /-- The tilts have no coordinates along the plane. -/
  leftInverse_tilt : ∀ u s z, leftInverse (Γ.frame s) (tilt u s z) = 0
  /-- They are horizontal. -/
  tilt_last : ∀ u s z, tilt u s z (Fin.last (k + n)) = 0
  /-- The forms are symmetric. -/
  form_symm : ∀ u s a b, form u s a b = form u s b a
  /-- They are positive where the rows vanish. -/
  form_pos : ∀ u s z, z ≠ 0 → z ∈ Γ.others s → 0 < form u s z z
  /-- They are negative on the complement. -/
  form_neg : ∀ u s z, z ≠ 0 → (∀ y ∈ Γ.others s, form u s z y = 0) → form u s z z < 0
  /-- The tilts start at that of the saddle. -/
  tilt_zero : ∀ s, tilt 0 s = Γ.restSlope 0 s
  /-- The forms start at the Hessian. -/
  form_zero : ∀ s, form 0 s = Γ.hessian s 0
  /-- Below the top index at the end low points over the rows are narrow off them. -/
  end_other : j ≤ n → ∀ s v Y, 0 < Y →
    (∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j → |Γ.frame s v r.castSucc| ≤ 3 * Y) →
      2⁻¹ * form 1 s v v ≤ 3 * Y ^ 2 → ∀ r : Fin (k + n), ¬ k + n ≤ (r : ℕ) + j →
        |Γ.frame s v r.castSucc + tilt 1 s v r.castSucc| < Y
  /-- There at the end the folds fall with the squares of the rows. -/
  end_fold : j ≤ n → ∀ s v, (∀ z ∈ Γ.others s, form 1 s v z = 0) → ∀ i : Fin (k + n),
    k + n ≤ (i : ℕ) + j → 2⁻¹ * form 1 s v v ≤ -3 * Γ.frame s v i.castSucc ^ 2

namespace StraightPath

variable {Γ} (P : Γ.StraightPath)

/-- The path over a map of vertices. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) : (Γ.spatial f).StraightPath where
  tilt u s := P.tilt u (ExtSimplex.map f s)
  form u s := P.form u (ExtSimplex.map f s)
  contDiff_tilt := by
    have h : ∀ y : Fin (m + 1) → ℝ, ExtSimplex.map f (toSimplex y) =
        toSimplex (ExtSimplex.pushforward f (toSimplex y).1) := fun y ↦
      (toSimplex_val (ExtSimplex.map f (toSimplex y))).symm
    simp only [h]
    exact P.contDiff_tilt.comp (contDiff_fst.prodMk
      ((ExtSimplex.pushforward f).contDiff.comp (contDiff_toSimplex.comp contDiff_snd)))
  contDiff_form := by
    have h : ∀ y : Fin (m + 1) → ℝ, ExtSimplex.map f (toSimplex y) =
        toSimplex (ExtSimplex.pushforward f (toSimplex y).1) := fun y ↦
      (toSimplex_val (ExtSimplex.map f (toSimplex y))).symm
    simp only [h]
    exact P.contDiff_form.comp (contDiff_fst.prodMk
      ((ExtSimplex.pushforward f).contDiff.comp (contDiff_toSimplex.comp contDiff_snd)))
  leftInverse_tilt u _ := P.leftInverse_tilt u _
  tilt_last u _ := P.tilt_last u _
  form_symm u _ := P.form_symm u _
  form_pos u _ := P.form_pos u _
  form_neg u _ := P.form_neg u _
  tilt_zero _ := P.tilt_zero _
  form_zero _ := P.form_zero _
  end_other h _ := P.end_other h _
  end_fold h _ := P.end_fold h _

end StraightPath

variable (P : Γ.StraightPath) (ξ : Progress l)

/-- The displacement at a progress. -/
def stagedRest (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) : Fin (k + (n + 1)) → ℝ :=
  (1 - ξ.step 0 s) • Γ.rest v s + ξ.step 0 s • (P.tilt (ξ.step 3 s) s v +
    (2⁻¹ * P.form (ξ.step 3 s) s v v) • lastUnit k n)

/-- The centre at a progress. -/
def stagedCentre (s : ExtSimplex l) (i : Fin (k + (n + 1))) : ℝ :=
  (1 - if i = Fin.last (k + n) then ξ.step 4 s * ξ.step 4 s else ξ.step 4 s) * Γ.centre s i

/-- The height at a progress. -/
theorem stagedRest_last (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    Γ.stagedRest P ξ v s (Fin.last (k + n)) =
      (1 - ξ.step 0 s) * Γ.height s v + ξ.step 0 s * (2⁻¹ * P.form (ξ.step 3 s) s v v) := by
  simp [stagedRest, height, P.tilt_last, lastUnit]

/-- The differential of the height at a progress. -/
theorem fderiv_stagedRest_last (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    fderiv ℝ (fun w ↦ Γ.stagedRest P ξ w s (Fin.last (k + n))) v =
      (1 - ξ.step 0 s) • fderiv ℝ (Γ.height s) v + ξ.step 0 s • P.form (ξ.step 3 s) s v := by
  simp only [stagedRest_last]
  refine HasFDerivAt.fderiv ?_
  refine ((((Γ.contDiff_height s).differentiable (by simp) v).hasFDerivAt).const_mul _).add ?_
  have h := ((P.form (ξ.step 3 s) s).hasFDerivAt (x := v)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) v)
  refine ((h.const_mul (2⁻¹ : ℝ)).const_mul _).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  have := P.form_symm (ξ.step 3 s) s w v
  simp [this]
  ring

/-- The Hessians at a progress. -/
theorem hessian_stagedRest (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    fderiv ℝ (fderiv ℝ fun w ↦ Γ.stagedRest P ξ w s (Fin.last (k + n))) v =
      (1 - ξ.step 0 s) • Γ.hessian s v + ξ.step 0 s • P.form (ξ.step 3 s) s := by
  rw [funext fun w ↦ Γ.fderiv_stagedRest_last P ξ w s]
  exact (((((Γ.contDiff_height s).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
    ).differentiable one_ne_zero v).hasFDerivAt.const_smul (1 - ξ.step 0 s)).add
      ((P.form (ξ.step 3 s) s).hasFDerivAt.const_smul (ξ.step 0 s))).fderiv

/-- **The saddle at a progress.** -/
def staged : SaddleGraph k n j l where
  centre := Γ.stagedCentre ξ
  frame := Γ.frame
  rest := Γ.stagedRest P ξ
  smooth_centre i := by
    unfold stagedCentre
    split_ifs
    exacts [((ExtSimplex.isSmooth_const 1).sub ((ξ.smooth 4).mul (ξ.smooth 4))).mul
      (Γ.smooth_centre i), ((ExtSimplex.isSmooth_const 1).sub (ξ.smooth 4)).mul
      (Γ.smooth_centre i)]
  smooth_frame := Γ.smooth_frame
  injective_frame := Γ.injective_frame
  frame_last := Γ.frame_last
  exists_row_axis := Γ.exists_row_axis
  contDiff_rest := by
    have h₀ := (contDiff_toSimplex_of_isSmooth (ξ.smooth 0)).comp
      (contDiff_snd (E := Fin (n + 1) → ℝ))
    have h₃ := (contDiff_toSimplex_of_isSmooth (ξ.smooth 3)).comp
      (contDiff_snd (E := Fin (n + 1) → ℝ))
    exact ((contDiff_const.sub h₀).smul Γ.contDiff_rest).add (h₀.smul
      (((P.contDiff_tilt.comp (h₃.prodMk contDiff_snd)).clm_apply contDiff_fst).add
        ((contDiff_const.mul (((P.contDiff_form.comp (h₃.prodMk contDiff_snd)).clm_apply
          contDiff_fst).clm_apply contDiff_fst)).smul contDiff_const)))
  leftInverse_rest s v := by
    simp [stagedRest, Γ.leftInverse_rest, P.leftInverse_tilt,
      leftInverse_lastUnit_of_last (Γ.frame_last s)]
  rest_zero s := by simp [stagedRest, Γ.rest_zero]
  fderiv_last_zero s := by
    rw [fderiv_stagedRest_last, Γ.fderiv_height_zero, smul_zero, map_zero, smul_zero, add_zero]
  hessian_pos s v z hz hrow := by
    rw [hessian_stagedRest]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have h₁ := Γ.hessian_pos s v z hz hrow
    have h₂ := P.form_pos (ξ.step 3 s) s z hz hrow
    change 0 < Γ.hessian s v z z at h₁
    rcases (ξ.mem_Icc 0 s).1.eq_or_lt with h | h
    · rw [← h]
      simpa using h₁
    · linarith [mul_nonneg (sub_nonneg.2 (ξ.mem_Icc 0 s).2) h₁.le, mul_pos h h₂]
  hessian_neg s v z hz horth := by
    simp only [hessian_stagedRest, add_apply, smul_apply, smul_eq_mul] at horth ⊢
    obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 0 s
    rcases eq_or_ne (ξ.step 3 s) 0 with h₃ | h₃
    · rw [h₃, P.form_zero] at horth ⊢
      have hperp : ∀ y ∈ Γ.others s, Γ.hessian s 0 z y = 0 := fun y hy ↦ by
        have := horth y hy
        rwa [← add_mul, sub_add_cancel, one_mul] at this
      have hv : Γ.hessian s v z z < 0 := Γ.hessian_neg s v z hz hperp
      have h0 : Γ.hessian s 0 z z < 0 := Γ.hessian_neg s 0 z hz hperp
      rcases h₀.eq_or_lt with h | h
      · rw [← h]
        simpa using hv
      · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h₁) hv.le,
          mul_neg_of_pos_of_neg h h0]
    · rw [ξ.eq_one_of_ne_zero (i := 0) (j := 3) (by decide) h₃] at horth ⊢
      simp only [sub_self, zero_mul, one_mul, zero_add] at horth ⊢
      exact P.form_neg _ s z hz horth

/-- **The stages start at the saddle.** -/
theorem staged_upTo_zero : Γ.staged P (Progress.upTo l 0) = Γ := by
  have hc : Γ.stagedCentre (Progress.upTo l 0) = Γ.centre :=
    funext fun s ↦ funext fun i ↦ by simp [stagedCentre, Progress.upTo]
  have hr : Γ.stagedRest P (Progress.upTo l 0) = Γ.rest :=
    funext fun v ↦ funext fun s ↦ by simp [stagedRest, Progress.upTo]
  obtain ⟨c, e, r⟩ := Γ
  exact SaddleGraph.mk.injEq .. ▸ ⟨hc, rfl, hr⟩

/-- **The stages commute with maps of vertices.** -/
theorem staged_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (Γ.staged P ξ).spatial f = (Γ.spatial f).staged (P.spatial f) (ξ.spatial f) :=
  rfl

/-- At the end the centre is the origin. -/
theorem centre_staged_upTo_five (s : ExtSimplex l) :
    (Γ.staged P (Progress.upTo l 5)).centre s = 0 := by
  funext i
  simp [staged, stagedCentre, Progress.upTo]

/-- **At the end the saddle is that of the end of the path.** -/
theorem rest_staged_upTo_five (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    (Γ.staged P (Progress.upTo l 5)).rest v s =
      P.tilt 1 s v + (2⁻¹ * P.form 1 s v v) • lastUnit k n := by
  simp [staged, stagedRest, Progress.upTo]

end SaddleGraph

/-- **The intervals at a progress**: moved to given ones, the last coordinate at the squared
rate. -/
def movedIntervals {K : Fin (k + (n + 1)) → ℕ} (ξ : Progress l)
    (I J : ∀ i, IntSimplex (K i) l) (i : Fin (k + (n + 1))) : IntSimplex (K i) l :=
  if i = Fin.last (k + n) then
    blendIntervals (fun s ↦ ξ.step 4 s * ξ.step 4 s) ((ξ.smooth 4).mul (ξ.smooth 4))
      (fun s ↦ ⟨mul_nonneg (ξ.mem_Icc 4 s).1 (ξ.mem_Icc 4 s).1,
        mul_le_one₀ (ξ.mem_Icc 4 s).2 (ξ.mem_Icc 4 s).1 (ξ.mem_Icc 4 s).2⟩) (I i) (J i)
  else blendIntervals (ξ.step 4) (ξ.smooth 4) (ξ.mem_Icc 4) (I i) (J i)

end TangleGeneral.Higher

end
