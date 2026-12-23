import Canon.TangleGeneral.Higher.Proofs.Meets.TopFramingPath
import Canon.TangleGeneral.Higher.Proofs.Meets.TopLiftProduct
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkClass
import Canon.TangleGeneral.Higher.Proofs.Members.Frame
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.DataPath

/-!
# Paths of marks in the class of the births at the top axis

Between two marks in the class at a point of the axis, with the same weights and signs of the
determinants of their covectors, a path runs in three thirds.  First the product grows along the
axis until it pairs the axis positively with the last dual vectors of both marks.  Then the
covectors move so that their dual framing follows the path of framings through a vector killed by
the timed rows.  Last the product moves straight to that of the second mark.

## Main definitions

* `TangleGeneral.Higher.topCovectorPath V ξ w w'`: the covectors on the way.
* `TangleGeneral.Higher.topLiftMark V w w'`: the first mark with the grown product.
* `TangleGeneral.Higher.topMarkPath V ξ w w'`: **the path of marks.**

## Main results

* `TangleGeneral.Higher.topMarkPath_of_nonpos`, `topMarkPath_of_one_le`: its ends.
* `TangleGeneral.Higher.IsTopBirthMark.topMarkPath`: **the marks stay in the class.**
* `TangleGeneral.Higher.continuous_topMarkPath`, `continuous_topLiftMark`: continuity.
-/

open Set Matrix Function CobordismGeneral
open CobordismGeneral.Generation (Coord)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

section Path

variable (V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)) (ξ : Coord (n + 2))
  (w w' : Mark k (n + 1))

/-- **The covectors on the way**: straight, corrected on the velocities to the dual framings. -/
def topCovectorPath (u : ℝ) (a : Fin (n + 2)) : Fin (k + (n + 2)) → ℝ :=
  (1 - clampUnit u) • w.1 a + clampUnit u • w'.1 a +
    ((topFramingPath ξ (covectorValues w V) (covectorValues w' V) (clampUnit u))⁻¹ -
      ((1 - clampUnit u) • covectorValues w V + clampUnit u • covectorValues w' V)) a ᵥ*
        (leftInverse V).toLinearMap.toMatrix'

/-- The first mark with its product grown along the axis for the second mark. -/
def topLiftMark : Mark k (n + 1) :=
  (w.1, liftProduct (V (Pi.single (Fin.last (n + 1)) 1))
    (V ((covectorValues w' V)⁻¹ *ᵥ Pi.single (Fin.last (n + 1)) 1)) (axisDir k (n + 1)) w.2.1,
    w.2.2)

/-- **The path of marks** in three thirds: the product grows, the covectors move, the product
moves. -/
def topMarkPath (u : ℝ) : Mark k (n + 1) :=
  (topCovectorPath V ξ w w' (3 * u - 1),
    (lineMark (lineMark w (topLiftMark V w w') (3 * u)) w' (3 * u - 2)).2)

variable {V ξ w w'} {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

/-- A second mark with the same weights pairs positively with the scaled frame of the first. -/
private theorem pairing_pos_of_weights_eq (h' : IsTopBirthMark g V w') (ht : w'.2.2 = w.2.2) :
    ∀ i u, u ≠ 0 → (covectorValues w' V *ᵥ u) 0 = 0 → 0 < ∑ a : Fin (n + 1),
      (g i *ᵥ markFrame w V u) (Fin.natAdd k a) * (covectorValues w' V *ᵥ u) a.succ := by
  simpa only [markFrame, ht] using h'.isTopMark.pairing_pos

variable (h : IsTopBirthMark g V w) (h' : IsTopBirthMark g V w') (ht : w'.2.2 = w.2.2)
  {i : ι} (hξ : ξ ≠ 0)
  (hker : ∀ a : Fin (n + 1), (g i *ᵥ markFrame w V ξ) (Fin.natAdd k a) = 0)
include h h' ht hξ hker

omit h' ht hξ hker in
/-- The velocities of a mark of a birth are independent. -/
theorem injective_velocity_of_isTopBirthMark : Injective V := by
  refine (injective_iff_map_eq_zero V).2 fun τ hτ ↦ ?_
  refine mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h.isUnit_det)
    ((funext fun a ↦ ?_).trans (mulVec_zero _).symm)
  rw [covectorValues_mulVec, hτ, dotProduct_zero]
  rfl

omit h' ht hξ hker in
/-- **The values of the covectors on the way** are those inverse to the framings on the way. -/
theorem covectorValues_topMarkPath (u : ℝ) :
    covectorValues (topMarkPath V ξ w w' u) V =
      (topFramingPath ξ (covectorValues w V) (covectorValues w' V) (clampUnit (3 * u - 1)))⁻¹ := by
  refine Matrix.ext fun a b ↦ ?_
  have hP : (leftInverse V).toLinearMap.toMatrix' *ᵥ V (Pi.single b 1) = Pi.single b 1 := by
    rw [LinearMap.toMatrix'_mulVec]
    exact leftInverse_apply (injective_velocity_of_isTopBirthMark h) _
  show topCovectorPath V ξ w w' (3 * u - 1) a ⬝ᵥ V (Pi.single b 1) = _
  rw [topCovectorPath, add_dotProduct, ← dotProduct_mulVec, hP, add_dotProduct,
    smul_dotProduct, smul_dotProduct, dotProduct_single, mul_one]
  simp [covectorValues]

/-- **The path starts at the first mark.** -/
theorem topMarkPath_of_nonpos {u : ℝ} (hu : u ≤ 0) : topMarkPath V ξ w w' u = w := by
  have he := (topFramingPath_ends (Γ := covectorValues w V) (Γ' := covectorValues w' V) hξ hker
    h.isUnit_det h.isTopMark.pairing_pos h'.isUnit_det (pairing_pos_of_weights_eq h' ht)).1
  refine Prod.ext (funext fun a ↦ ?_) ?_
  · simp [topMarkPath, topCovectorPath, clampUnit_of_nonpos (show 3 * u - 1 ≤ 0 by linarith), he,
      nonsing_inv_nonsing_inv _ h.isUnit_det]
    exact zero_vecMul _
  · simp [topMarkPath, lineMark_of_nonpos _ _ (show 3 * u - 2 ≤ 0 by linarith),
      lineMark_of_nonpos _ _ (show 3 * u ≤ 0 by linarith)]

/-- **It ends at the second.** -/
theorem topMarkPath_of_one_le {u : ℝ} (hu : 1 ≤ u) : topMarkPath V ξ w w' u = w' := by
  have he := (topFramingPath_ends (Γ := covectorValues w V) (Γ' := covectorValues w' V) hξ hker
    h.isUnit_det h.isTopMark.pairing_pos h'.isUnit_det (pairing_pos_of_weights_eq h' ht)).2
  refine Prod.ext (funext fun a ↦ ?_) ?_
  · simp [topMarkPath, topCovectorPath, clampUnit_of_one_le (show 1 ≤ 3 * u - 1 by linarith), he,
      nonsing_inv_nonsing_inv _ h'.isUnit_det]
    exact zero_vecMul _
  · simp [topMarkPath, lineMark_of_one_le _ _ (show 1 ≤ 3 * u - 2 by linarith)]

variable (hone : ∃ i, g i = 1)
  (hax : V (Pi.single (Fin.last (n + 1)) 1) (axisDir k (n + 1)) = 1)
  (hsign : 0 < (covectorValues w V).det * (covectorValues w' V).det)
include hone hax hsign

/-- **The marks stay in the class of the births**, all along the path. -/
theorem IsTopBirthMark.topMarkPath (u : ℝ) :
    IsTopBirthMark g V (topMarkPath V ξ w w' u) := by
  set p := Fin.last (n + 1) with hp
  set Γ := covectorValues w V
  set Γ' := covectorValues w' V
  set c := clampUnit (3 * u - 1) with hc
  set x : Coord (n + 2) := Pi.single p 1 with hx
  have hL' := pairing_pos_of_weights_eq h' ht
  have hcI := clampUnit_mem (3 * u - 1)
  set A := topFramingPath ξ Γ Γ' c
  have hA : IsUnit A.det :=
    isUnit_det_topFramingPath hξ hker h.isUnit_det h.isTopMark.pairing_pos h'.isUnit_det hL' hsign
      hcI
  -- the covectors on the velocities
  have hcov : covectorValues (TangleGeneral.Higher.topMarkPath V ξ w w' u) V = A⁻¹ :=
    covectorValues_topMarkPath h u
  -- the weights
  have hw : (TangleGeneral.Higher.topMarkPath V ξ w w' u).2.2 = w.2.2 := by
    simp [TangleGeneral.Higher.topMarkPath, lineMark, topLiftMark, ht, ← add_smul]
  have hD : markFrame (TangleGeneral.Higher.topMarkPath V ξ w w' u) V = markFrame w V := by
    rw [markFrame, markFrame, hw]
  refine ⟨⟨hcov ▸ (isUnit_nonsing_inv_det _ hA).ne_zero, fun j v hv hv0 ↦ ?_⟩, ?_,
    fun j ↦ hD ▸ h.rise_pos j⟩
  · rw [hcov] at hv0 ⊢
    rw [hD]
    exact pairing_pos_topFramingPath hξ hker h.isUnit_det h.isTopMark.pairing_pos h'.isUnit_det
      hL' hsign hcI j hv hv0
  have hx0 : x 0 = 0 := Pi.single_eq_of_ne (by simp [p, Fin.ext_iff]) _
  rw [hcov, nonsing_inv_nonsing_inv _ hA,
    topFramingPath_mulVec hξ hker h.isUnit_det h.isTopMark.pairing_pos h'.isUnit_det hL' hsign hcI
      hx0,
    map_add, map_smul, map_smul]
  show 0 < weightedDot (lineMark (lineMark w (topLiftMark V w w') (3 * u)) w' (3 * u - 2)).2.1
    (V x) ((1 - c) • V (Γ⁻¹ *ᵥ x) + c • V (Γ'⁻¹ *ᵥ x))
  obtain ⟨hlift', hlift⟩ := weightedDot_liftProduct_pos (v := V x) (u := V (Γ'⁻¹ *ᵥ x))
    (a := axisDir k (n + 1)) w.2.1 hax (axisCoord_dual_pos hone h'.isTopMark)
  have hliftw : 0 < weightedDot (topLiftMark V w w').2.1 (V x) (V (Γ⁻¹ *ᵥ x)) :=
    hlift _ (axisCoord_dual_pos hone h.isTopMark).le h.product_pos
  have hline : ∀ (v v' : Mark k (n + 1)) (y : Fin (k + (n + 2)) → ℝ) (t : ℝ),
      0 < weightedDot v.2.1 (V x) y → 0 < weightedDot v'.2.1 (V x) y →
        0 < weightedDot (lineMark v v' t).2.1 (V x) y := fun v v' y t e e' ↦ by
    simp only [weightedDot, lineMark, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    exact (convex_Ioi (0 : ℝ)) e e' (sub_nonneg.2 (clampUnit_mem t).2) (clampUnit_mem t).1
      (sub_add_cancel 1 _)
  rcases le_total (3 * u) 1 with hu | hu
  · rw [lineMark_of_nonpos _ _ (show 3 * u - 2 ≤ 0 by linarith),
      show c = 0 from clampUnit_of_nonpos (sub_nonpos.2 hu), sub_zero, one_smul, zero_smul,
      add_zero]
    exact hline _ _ _ _ h.product_pos hliftw
  rcases le_total (3 * u) 2 with hu' | hu'
  · rw [lineMark_of_nonpos _ _ (sub_nonpos.2 hu'), lineMark_of_one_le _ _ hu]
    simp only [weightedDot, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact (convex_Ioi (0 : ℝ)) hliftw hlift' (sub_nonneg.2 hcI.2) hcI.1 (sub_add_cancel 1 _)
  · rw [lineMark_of_one_le w _ hu, show c = 1 from clampUnit_of_one_le (by linarith), sub_self,
      zero_smul, one_smul, zero_add]
    exact hline _ _ _ _ hlift' h'.product_pos

end Path

section Continuity

variable {Y : Type*} [TopologicalSpace Y]

/-- Inverses of invertible matrices are continuous. -/
theorem continuous_inv_of_forall_isUnit_det {d : ℕ} {B : Y → Matrix (Fin d) (Fin d) ℝ}
    (hB : Continuous B) (hU : ∀ y, IsUnit (B y).det) : Continuous fun y ↦ (B y)⁻¹ :=
  continuous_iff_continuousAt.2 fun y ↦ ContinuousAt.comp (g := fun A ↦ A⁻¹)
    (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hU y).ne_zero)) hB.continuousAt

/-- The values of the covectors are continuous in mark and frame. -/
theorem continuous_covectorValues {Vy : Y → Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)}
    {wy : Y → Mark k (n + 1)} (hV : Continuous Vy) (hw : Continuous wy) :
    Continuous fun y ↦ covectorValues (wy y) (Vy y) :=
  continuous_matrix fun a _ ↦
    ((continuous_apply a).comp hw.fst).dotProduct (hV.clm_apply continuous_const)

/-- **The lifted marks are continuous** where the last dual vectors of the second marks rise along
the axis. -/
theorem continuous_topLiftMark {Vy : Y → Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)}
    {wy wy' : Y → Mark k (n + 1)} (hV : Continuous Vy) (hw : Continuous wy) (hw' : Continuous wy')
    (hU : ∀ y, IsUnit (covectorValues (wy' y) (Vy y)).det)
    (hne : ∀ y, Vy y ((covectorValues (wy' y) (Vy y))⁻¹ *ᵥ Pi.single (Fin.last (n + 1)) 1)
      (axisDir k (n + 1)) ≠ 0) :
    Continuous fun y ↦ topLiftMark (Vy y) (wy y) (wy' y) := by
  have hlast := hV.clm_apply ((continuous_inv_of_forall_isUnit_det
    (continuous_covectorValues hV hw') hU).matrix_mulVec
      (continuous_const (y := Pi.single (Fin.last (n + 1)) (1 : ℝ))))
  refine hw.fst.prodMk (Continuous.prodMk (Continuous.subtype_mk ?_ _) hw.snd.snd)
  have hG := continuous_subtype_val.comp hw.snd.fst
  refine hG.add (Continuous.matrix_diagonal (continuous_pi fun b ↦ ?_))
  simp only [Pi.single_apply]
  split_ifs
  · exact continuous_liftFactor hG (hV.clm_apply continuous_const) hlast hne
  · exact continuous_const

variable {ι : Type*}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {Vy : Y → Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)} {ξy : Y → Coord (n + 2)}
  {wy wy' : Y → Mark k (n + 1)} {uy : Y → ℝ} {i : ι}
  (hV : Continuous Vy) (hξ : Continuous ξy) (hw : Continuous wy) (hw' : Continuous wy')
  (hu : Continuous uy) (h : ∀ y, IsTopBirthMark g (Vy y) (wy y))
  (h' : ∀ y, IsTopBirthMark g (Vy y) (wy' y)) (ht : ∀ y, (wy' y).2.2 = (wy y).2.2)
  (hξ0 : ∀ y, ξy y ≠ 0)
  (hker : ∀ y (a : Fin (n + 1)), (g i *ᵥ markFrame (wy y) (Vy y) (ξy y)) (Fin.natAdd k a) = 0)
  (hone : ∃ i, g i = 1)
  (hsign : ∀ y, 0 < (covectorValues (wy y) (Vy y)).det * (covectorValues (wy' y) (Vy y)).det)
include hV hξ hw hw' hu h h' ht hξ0 hker hone hsign

/-- **The paths are continuous in their data.** -/
theorem continuous_topMarkPath :
    Continuous fun y ↦ topMarkPath (Vy y) (ξy y) (wy y) (wy' y) (uy y) := by
  have hΓ : ∀ {v : Y → Mark k (n + 1)}, Continuous v →
      Continuous fun y ↦ covectorValues (v y) (Vy y) := fun hv ↦ continuous_covectorValues hV hv
  have hinv : ∀ {B : Y → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}, Continuous B →
      (∀ y, IsUnit (B y).det) → Continuous fun y ↦ (B y)⁻¹ := fun hB hU ↦
    continuous_inv_of_forall_isUnit_det hB hU
  have hN : ∀ {B : Y → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}, Continuous B →
      (∀ y, IsUnit (B y).det) → Continuous fun y ↦ killedFrame (ξy y) (B y) := fun hB hU ↦
    (hinv hB hU).matrix_updateCol 0 hξ
  have hd := fun y ↦ pairing_pos_of_weights_eq (h' y) (ht y)
  have hN₀ := hN (hΓ hw) fun y ↦ (h y).isUnit_det
  have hN₁ := hN (hΓ hw') fun y ↦ (h' y).isUnit_det
  have hline := fun y {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) ↦ isUnit_det_killedFrame_line (hξ0 y)
    (hker y) (h y).isUnit_det (h y).isTopMark.pairing_pos (h' y).isUnit_det (hd y) hc
  have hc : Continuous fun y ↦ clampUnit (3 * uy y - 1) :=
    continuous_clampUnit.comp ((hu.const_mul 3).sub continuous_const)
  have hA : Continuous fun y ↦ topFramingPath (ξy y) (covectorValues (wy y) (Vy y))
      (covectorValues (wy' y) (Vy y)) (clampUnit (3 * uy y - 1)) :=
    (((continuous_const.sub hc).smul hN₀).add (hc.smul hN₁)).matrix_mul
      (((continuous_const.sub hc).smul ((hinv hN₀ fun y ↦ by
          simpa using hline y (left_mem_Icc.2 zero_le_one)).matrix_mul
            (hinv (hΓ hw) fun y ↦ (h y).isUnit_det))).add
        (hc.smul ((hinv hN₁ fun y ↦ by
          simpa using hline y (right_mem_Icc.2 zero_le_one)).matrix_mul
            (hinv (hΓ hw') fun y ↦ (h' y).isUnit_det))))
  have hAu : ∀ y, IsUnit (topFramingPath (ξy y) (covectorValues (wy y) (Vy y))
      (covectorValues (wy' y) (Vy y)) (clampUnit (3 * uy y - 1))).det := fun y ↦
    isUnit_det_topFramingPath (hξ0 y) (hker y) (h y).isUnit_det (h y).isTopMark.pairing_pos
      (h' y).isUnit_det (hd y) (hsign y) (clampUnit_mem _)
  have hP : Continuous fun y ↦ (leftInverse (Vy y)).toLinearMap.toMatrix' := by
    have hl : Continuous fun y ↦ leftInverse (Vy y) := continuous_iff_continuousAt.2 fun y ↦
      (continuousAt_leftInverse (injective_velocity_of_isTopBirthMark (h y))).comp
        hV.continuousAt
    refine continuous_matrix fun a b ↦ ?_
    simp only [LinearMap.toMatrix'_apply]
    exact (continuous_apply a).comp (hl.clm_apply continuous_const)
  have hlift := continuous_topLiftMark hV hw hw' (fun y ↦ (h' y).isUnit_det) fun y ↦
    (axisCoord_dual_pos hone (h' y).isTopMark).ne'
  refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (continuous_lineMark
    (continuous_lineMark hw hlift (hu.const_mul 3)) hw'
      ((hu.const_mul 3).sub continuous_const)).snd
  exact ((((continuous_const.sub hc).smul ((continuous_apply a).comp hw.fst)).add
    (hc.smul ((continuous_apply a).comp hw'.fst))).add
      (((continuous_apply a).comp ((hinv hA hAu).sub (((continuous_const.sub hc).smul (hΓ hw)).add
        (hc.smul (hΓ hw'))))).matrix_vecMul hP))

end Continuity

end TangleGeneral.Higher

end
