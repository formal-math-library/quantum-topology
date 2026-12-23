import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndMove

/-!
# The sign of the rows at the end at the top axis

The framing at the end leads with the vector of the line, with the sign of its chirality against
the rows, and goes on with the dual framing, which the rows with times read by a matrix with
positive quadratic form.  So on the frame of the plane the rows at the end have that chirality, and
a mark whose covectors have it on the lifts of the frame has the sign of the mark at the end.

## Main results

* `TangleGeneral.Higher.det_pos_of_dotProduct_mulVec_pos`: matrices with positive quadratic forms
  have positive determinants.
* `TangleGeneral.Higher.IsTopEndFields.chirality_mul_det_rows_pos`: **the sign of the rows.**
* `TangleGeneral.Higher.IsTopEndFields.det_mul_det_topEndMark_pos`: **the sign at the end.**
-/

open Matrix CobordismGeneral
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Generation (chirality)

noncomputable section

namespace TangleGeneral.Higher

/-- **A matrix with positive quadratic form has positive determinant**, symmetric or not: the way
to the identity keeps the form positive. -/
theorem det_pos_of_dotProduct_mulVec_pos {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ z, z ≠ 0 → 0 < z ⬝ᵥ M *ᵥ z) : 0 < M.det := by
  set f : ℝ → ℝ := fun t ↦ ((1 - t) • (1 : Matrix (Fin m) (Fin m) ℝ) + t • M).det with hf
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht h ↦ by
    obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 h
    have e' := congrArg (z ⬝ᵥ ·) e
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_zero] at e'
    have hzz : 0 < z ⬝ᵥ z := by simpa using dotProduct_self_star_pos_iff.2 hz
    rcases ht.1.eq_or_lt with rfl | ht₀
    · simp only [sub_zero, one_mul, zero_mul, add_zero] at e'
      exact hzz.ne' e'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hzz.le)
        (mul_pos ht₀ (hM z hz))).ne' e'
  have hcont : Continuous f :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).matrix_det
  have h₁ : f 1 = M.det := by simp [hf]
  refine h₁ ▸ (hne 1 ⟨zero_le_one, le_rfl⟩).lt_or_gt.resolve_left fun hlt ↦ ?_
  obtain ⟨t, ht, h₀⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨hlt.le, by simp [hf]⟩)
  exact hne t ht h₀

variable {k n : ℕ}

/-- **The framing at the end has the chirality against the frame of its plane.** -/
theorem chirality_mul_det_topEndFraming_pos (b : Bool)
    {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {δ : ℝ}
    (hD : Function.Injective D)
    (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) (Fin.last (n + 1)) 1 D L z) (hδ : 0 < δ) :
    ∃ C : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, 0 < chirality b * C.det ∧
      LinearMap.toMatrix' D.toLinearMap * C = topEndFraming b D L δ := by
  set κ := rowCofactors D
  set t := δ * (chirality b * lineScale D / (3 * ((n : ℝ) + 2))) with ht
  set C : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := Matrix.of fun j i ↦
    if i = 0 then t * κ j else L (Pi.single (rowAt (Fin.last (n + 1)) i) 1) j with hC
  refine ⟨C, ?_, ?_⟩
  · have haxis := topAxisVector_ne_zero b hD h1
    have hκ : κ ≠ 0 := fun e ↦ haxis (by
      simp [topAxisVector, lineVector, show rowCofactors D = 0 from e])
    have hκκ : 0 < κ ⬝ᵥ κ := by simpa using dotProduct_self_star_pos_iff.2 hκ
    set Q := Matrix.of (Matrix.vecCons κ (rowMatrix D))
    have hQ : Q.det = κ ⬝ᵥ κ := (sum_mul_rowCofactors D κ).symm
    have hscale : 0 < lineScale D := by
      have hne : lineVector D ≠ 0 := fun e ↦ haxis (by simp [topAxisVector, e])
      have hpos : 0 < ∑ r, lineVector D r ^ 2 := by
        simpa [dotProduct, sq] using dotProduct_self_star_pos_iff.2 hne
      exact div_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hpos)
    have hcol : ∀ a : Fin (n + 1), (Q * C) a.succ 0 = 0 := fun a ↦ by
      have e := congrFun (readRows_lineVector D) a.succ
      rw [lineVector, readRows_succ_eq, Pi.zero_apply] at e
      show ∑ j, rowMatrix D a j * C j 0 = 0
      simp only [hC, Matrix.of_apply, if_pos, mul_left_comm _ t]
      rw [← Finset.mul_sum, e, mul_zero]
    have h00 : (Q * C) 0 0 = t * (κ ⬝ᵥ κ) := by
      show ∑ j, κ j * C j 0 = _
      simp only [hC, Matrix.of_apply, if_pos, mul_left_comm _ t, ← Finset.mul_sum, dotProduct]
    have hM : 0 < ((Q * C).submatrix Fin.succ Fin.succ).det := by
      refine det_pos_of_dotProduct_mulVec_pos _ fun z hz ↦ ?_
      have hq : rowCount (Fin.last (n + 1)) = n + 1 := by simp [rowCount]
      have hidx : ∀ c : Fin (rowCount (Fin.last (n + 1))),
          rowIndex (Fin.last (n + 1)) c = (Fin.cast hq c).succ := fun c ↦
        Fin.ext (by simp [rowIndex, rowCount])
      set z' : Fin (rowCount (Fin.last (n + 1))) → ℝ := z ∘ Fin.cast hq
      have hz' : z' ≠ 0 := fun e ↦ hz (funext fun a ↦ congrFun e (Fin.cast hq.symm a))
      have hL : ∀ j, ∑ a : Fin (n + 1), C j a.succ * z a = L z' j := fun j ↦ by
        conv_rhs => rw [pi_eq_sum_univ' z']
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine (Fintype.sum_equiv (finCongr hq) _ _ fun c ↦ ?_).symm
        rw [hC, Matrix.of_apply, if_neg (Fin.succ_ne_zero _)]
        simp [z', ← hidx, rowAt_rowIndex_top, mul_comm]
      refine (h1 z' hz').trans_eq ?_
      rw [meetPairing, dotProduct]
      refine Fintype.sum_equiv (finCongr hq) _ _ fun c ↦ ?_
      rw [one_mulVec, ← readRows_rowIndex (Fin.last (n + 1)) c (D (L z')), hidx, readRows_succ_eq,
        mul_comm (z _)]
      refine congrArg (· * _) ?_
      simp only [mulVec, dotProduct, submatrix_apply, finCongr_apply]
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hL j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm
    have e : Q.det * C.det = t * (κ ⬝ᵥ κ) * ((Q * C).submatrix Fin.succ Fin.succ).det := by
      rw [← det_mul, det_succ_column_zero, Fin.sum_univ_succ,
        Finset.sum_eq_zero fun a _ ↦ by rw [hcol a, mul_zero, zero_mul], add_zero, h00,
        Fin.succAbove_zero, Fin.val_zero, pow_zero, one_mul]
    rw [hQ] at e
    have hb : 0 < chirality b * t := by
      rw [ht, show chirality b * (δ * (chirality b * lineScale D / (3 * ((n : ℝ) + 2)))) =
        chirality b * chirality b * (δ * (lineScale D / (3 * ((n : ℝ) + 2)))) by ring,
        show chirality b * chirality b = 1 by cases b <;> simp [chirality], one_mul]
      positivity
    refine pos_of_mul_pos_right (lt_of_lt_of_eq (mul_pos (mul_pos hb hκκ) hM) ?_) hκκ.le
    linear_combination -(chirality b) * e
  · ext r i
    have hmul : ∀ x : Fin (n + 2) → ℝ,
        ∑ j, LinearMap.toMatrix' D.toLinearMap r j * x j = D x r := fun x ↦
      congrFun (LinearMap.toMatrix'_mulVec D.toLinearMap x) r
    rw [Matrix.mul_apply]
    refine (hmul fun j ↦ C j i).trans ?_
    simp only [hC, Matrix.of_apply, topEndFraming]
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [if_pos]
      rw [show (fun j ↦ t * κ j) = t • κ from rfl, map_smul]
      simp [topAxisVector, lineVector, ht, κ]
      ring
    · simp only [if_neg hi]

namespace IsTopEndFields

variable {l : ℕ} {ι : Type*} [Fintype ι]
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {F : TopFields k (n + 1) n l}
  {D : (Fin (l + 1) → ℝ) → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {L : (Fin (l + 1) → ℝ) →
    (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
  {δ : (Fin (l + 1) → ℝ) → ℝ} (h : IsTopEndFields g F D L δ) (hone : ∃ i, g i = 1) (b : Bool)
  (u : Fin (l + 1) → ℝ)
include h hone

/-- **On the frame of the plane the rows at the end have the chirality.** -/
theorem chirality_mul_det_rows_pos : 0 < chirality b *
    ((F.withEndFraming b D L δ).rows u * LinearMap.toMatrix' (D u).toLinearMap).det := by
  obtain ⟨i, hi⟩ := id hone
  obtain ⟨C, hC, e⟩ := chirality_mul_det_topEndFraming_pos b (h.injective u)
    (fun z hz ↦ hi ▸ h.isMeetDual u i z hz) (h.factor_pos u)
  have e₁ : (F.withEndFraming b D L δ).rows u * LinearMap.toMatrix' (D u).toLinearMap * C = 1 := by
    rw [Matrix.mul_assoc, e]
    exact (h.isTopFields hone b).rows_framing u
  have e₂ := congrArg Matrix.det e₁
  rw [det_mul, det_one] at e₂
  refine pos_of_mul_pos_left ?_ hC.le
  rw [show chirality b * ((F.withEndFraming b D L δ).rows u *
      LinearMap.toMatrix' (D u).toLinearMap).det * (chirality b * C.det) =
    chirality b * chirality b * (((F.withEndFraming b D L δ).rows u *
      LinearMap.toMatrix' (D u).toLinearMap).det * C.det) by ring, e₂,
    show chirality b * chirality b = 1 by cases b <;> simp [chirality], one_mul]
  exact one_pos

/-- **A mark whose covectors have the chirality on the lifts of the frame has the sign of the mark
at the end** on the velocities of the chart. -/
theorem det_mul_det_topEndMark_pos {ax : Fin (k + (n + 1))} (hax : ax = Fin.last (k + n)) (a : ℝ)
    {w : Mark k (n + 1)} (hw : w.2.2 = 0)
    (hsign : 0 < chirality b *
      (Matrix.of fun c i ↦ w.1 c ⬝ᵥ (slopeLift ax a *ᵥ D u (Pi.single i 1))).det) :
    0 < (covectorValues w (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a)).det *
      (covectorValues (topEndMark (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a)
        ((F.withEndFraming b D L δ).rows u) w)
          (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a)).det := by
  obtain ⟨i, hi⟩ := id hone
  set V := topEndVelocity b (D u) (L u) (δ u) (F.axis u) a with hV
  set B := (F.withEndFraming b D L δ).rows u
  set T := (horizontal k (n + 1)).comp V
  set C := LinearMap.toMatrix' ((leftInverse (D u)).comp T).toLinearMap
  obtain ⟨hinj, hmem, -⟩ := h.topEndVelocity_spec hone b u a hw
  have hDC : ∀ τ, D u (C *ᵥ τ) = horizontal k (n + 1) (V τ) := fun τ ↦ by
    obtain ⟨z, hz⟩ := hmem τ
    obtain ⟨x, hx⟩ : topEndFraming b (D u) (L u) (δ u) *ᵥ z ∈ LinearMap.range (D u).toLinearMap :=
      range_topEndFraming b (h.injective u) (fun z hz ↦ hi ▸ h.isMeetDual u i z hz)
        (h.factor_pos u) ▸ ⟨z, rfl⟩
    have e : D u x = horizontal k (n + 1) (V τ) := hx.trans hz
    rw [LinearMap.toMatrix'_mulVec]
    show D u (leftInverse (D u) (horizontal k (n + 1) (V τ))) = _
    rw [← e, leftInverse_apply (h.injective u)]
  have ew : covectorValues w V =
      (Matrix.of fun c i ↦ w.1 c ⬝ᵥ (slopeLift ax a *ᵥ D u (Pi.single i 1))) * C := by
    refine Matrix.ext_of_mulVec_single fun j ↦ funext fun c ↦ ?_
    rw [covectorValues_mulVec, ← mulVec_mulVec,
      show V (Pi.single j 1) = slopeLift ax a *ᵥ D u (C *ᵥ Pi.single j 1) by
        rw [hDC]; exact topEndVelocity_eq_slopeLift _ _ _ _ _ hax a _]
    set x := C *ᵥ Pi.single j 1
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
    rfl
  have ee : covectorValues (topEndMark V B w) V =
      B * LinearMap.toMatrix' (D u).toLinearMap * C := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [covectorValues_topEndMark_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe, hDC]
  have hne : C.det ≠ 0 := fun e ↦
    ((h.isTopFields hone b).isUnit_det_covectorValues_topEndMark hinj hmem (w := w)).ne_zero
      (show (covectorValues (topEndMark V B w) V).det = 0 by rw [ee, det_mul, e, mul_zero])
  rw [ew, ee, det_mul, det_mul]
  have key := mul_pos (mul_pos hsign (h.chirality_mul_det_rows_pos hone b u))
    (mul_self_pos.2 hne)
  refine key.trans_eq ?_
  rw [show ∀ x y : ℝ, chirality b * x * (chirality b * y) * (C.det * C.det) =
    chirality b * chirality b * (x * C.det * (y * C.det)) from fun x y ↦ by ring,
    show chirality b * chirality b = 1 by cases b <;> simp [chirality], one_mul]

end IsTopEndFields

end TangleGeneral.Higher

end
