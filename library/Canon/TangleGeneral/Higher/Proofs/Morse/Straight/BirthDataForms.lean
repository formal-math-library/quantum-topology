import Canon.CobordismGeneral.Generation.Proofs.Data.BirthFraming
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Conditions
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.BirthForms

/-!
# Aligned births and their forms

At a birth of the indices `i` and `i + 1` the `i + 1` rows of the framing make the Hessian an
aligned birth form, whose axis is the kernel on the side of the dual vector of the last row where
the cubic term rises.  Conversely data with such a form whose labels are the rows on their span
are a birth.

## Main definitions

* `TangleGeneral.Higher.dualRow B b`: the vector of the span dual to a row.

## Main results

* `TangleGeneral.Higher.isBirth_of_isAlignedBirthForm`: the data of such forms.
* `TangleGeneral.Higher.exists_isAlignedBirthForm_of_isBirth`: the forms of the class.
* `TangleGeneral.Higher.isMorseSlope_iff_of_isBirth`: the slope at a birth.
-/

open Matrix Module CobordismGeneral
open CobordismGeneral.CriticalData (lineProjection lineProjection_mulVec transpose_lineProjection)
open CobordismGeneral.Generation (rowDir)

noncomputable section

namespace TangleGeneral.Higher

variable {d j i : ℕ}

/-- The vector of the span on which the rows take the values of a unit vector. -/
def dualRow (B : Matrix (Fin j) (Fin d) ℝ) (b : Fin j) : Fin d → ℝ :=
  Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ Pi.single b 1)

/-- The rows take these values on it. -/
theorem mulVec_dualRow {B : Matrix (Fin j) (Fin d) ℝ} (hB : IsUnit (B * Bᵀ).det) (b : Fin j) :
    B *ᵥ dualRow B b = Pi.single b 1 := by
  rw [dualRow, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]

/-- It lies in the span. -/
theorem rowProjection_mulVec_dualRow {B : Matrix (Fin j) (Fin d) ℝ} (hB : IsUnit (B * Bᵀ).det)
    (b : Fin j) : rowProjection B *ᵥ dualRow B b = dualRow B b :=
  rowProjection_mulVec_transpose hB _

/-- The projection to the span may be moved to the other factor. -/
theorem rowProjection_dotProduct (B : Matrix (Fin j) (Fin d) ℝ) (u w : Fin d → ℝ) :
    rowProjection B *ᵥ u ⬝ᵥ w = u ⬝ᵥ rowProjection B *ᵥ w := by
  rw [dotProduct_mulVec u, ← mulVec_transpose, transpose_rowProjection]

variable {J : CriticalData d}

/-- **The data of an aligned birth form**: labels which are the rows on their span give a birth of
the index one less than the number of rows. -/
theorem isBirth_of_isAlignedBirthForm (hJ : J.IsRegular)
    {B : Matrix (Fin (i + 1)) (Fin d) ℝ} {v : Fin d → ℝ}
    (h : IsAlignedBirthForm B v J.hessianMatrix) (hB : IsUnit (B * Bᵀ).det) (hi : i + 1 ≤ d)
    (hlabel : ∀ a : Fin (i + 1), rowProjection B *ᵥ J.label (a.castLE hi) = B a)
    (hv : rowProjection B *ᵥ v = v) (hz : 0 < (dualRow B (Fin.last i) ⬝ᵥ v) * J.cubic v) :
    J.IsBirth i := by
  have hv0 : v ≠ 0 := fun e ↦ by simp [e] at hz
  have hvv := (dotProduct_self_pos hv0).ne'
  set z := dualRow B (Fin.last i) with hzdef
  have hzv : z ⬝ᵥ v ≠ 0 := left_ne_zero_of_mul hz.ne'
  set Q := rowProjection B with hQdef
  let M := Q - lineProjection v
  have hM : ∀ u, M *ᵥ u = Q *ᵥ u - ((v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ u)) • v := fun u ↦ by
    rw [sub_mulVec, lineProjection_mulVec]
  have hQQ : ∀ u, Q *ᵥ (Q *ᵥ u) = Q *ᵥ u := fun u ↦ by
    rw [hQdef, mulVec_mulVec, rowProjection_mul_self hB]
  have hvM : ∀ u, v ⬝ᵥ M *ᵥ u = 0 := fun u ↦ by
    rw [hM, dotProduct_sub, dotProduct_smul, ← rowProjection_dotProduct, hv, smul_eq_mul,
      mul_right_comm, inv_mul_cancel₀ hvv, one_mul, sub_self]
  have hQM : ∀ u, Q *ᵥ (M *ᵥ u) = M *ᵥ u := fun u ↦ by
    rw [hM, mulVec_sub, mulVec_smul, hQQ, hv]
  have hMM : ∀ u, M *ᵥ (M *ᵥ u) = M *ᵥ u := fun u ↦ by
    rw [hM (M *ᵥ u), hQM, hvM, mul_zero, zero_smul, sub_zero]
  have hspan : ∀ x, Q *ᵥ x = x → Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ x)) = x := fun x hx ↦ by
    rw [mulVec_mulVec, mulVec_mulVec, ← rowProjection, ← hQdef, hx]
  have hBQ : ∀ x, B *ᵥ (Q *ᵥ x) = B *ᵥ x := fun x ↦ by
    rw [hQdef, mulVec_mulVec, mul_rowProjection hB]
  have hlab : ∀ (a : Fin (i + 1)) x, Q *ᵥ x = x → J.label (a.castLE hi) ⬝ᵥ x = (B *ᵥ x) a :=
    fun a x hx ↦ by
      conv_lhs => rw [← hx, ← rowProjection_dotProduct, hlabel]
      rfl
  have hQz : Q *ᵥ z = z := rowProjection_mulVec_dualRow hB _
  have hBz : B *ᵥ z = Pi.single (Fin.last i) 1 := mulVec_dualRow hB _
  refine ⟨hi, Matrix.toLin' M, v, z, ⟨fun u ↦ ?_, fun u w ↦ ?_, ?_, fun u w ↦ ?_, fun u hne ↦ ?_⟩,
    ?_, hv0, fun w ↦ ?_, fun u hu huv hne ↦ ?_, ?_, ⟨(v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ z), ?_⟩, fun a ↦ ?_, ?_,
    hz⟩
  · simp only [Matrix.toLin'_apply, hMM]
  · simp only [Matrix.toLin'_apply]
    rw [dotProduct_mulVec u, ← mulVec_transpose, transpose_sub, hQdef, transpose_rowProjection,
      transpose_lineProjection]
  · have ht := CriticalData.trace_eq_finrank_range (P := Matrix.toLin' M) fun u ↦ by
      simp only [Matrix.toLin'_apply, hMM]
    have hrow : Bᵀ * ((B * Bᵀ)⁻¹ * B) = rowProjection B := (Matrix.mul_assoc _ _ _).symm
    have hQt : Q.trace = ((i + 1 : ℕ) : ℝ) := by
      rw [hQdef, ← hrow, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul _ hB, trace_one,
        Fintype.card_fin]
    rw [LinearMap.toMatrix'_toLin', trace_sub, lineProjection, trace_smul, trace_vecMulVec,
      smul_eq_mul, inv_mul_cancel₀ hvv, hQt, Nat.cast_succ, add_sub_cancel_right] at ht
    exact_mod_cast ht.symm
  · simp only [Matrix.toLin'_apply]
    set a := (v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ w)
    have hx : B *ᵥ (w - M *ᵥ w - a • v) = 0 := by
      rw [hM, mulVec_sub, mulVec_sub, mulVec_sub, hBQ, sub_sub_cancel, sub_self]
    have e : J.hessian (M *ᵥ u) (w - M *ᵥ w) = 0 := by
      rw [hJ.hessian_eq, ← sub_add_cancel (w - M *ᵥ w) (a • v), mulVec_add, mulVec_smul, h.kernel,
        smul_zero, add_zero, ← hspan _ (hQM u)]
      exact h.orth _ _ hx
    exact ⟨e, (hJ.symm _ _).trans e⟩
  · simp only [Matrix.toLin'_apply] at hne ⊢
    rw [hJ.hessian_eq]
    have := h.neg ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ (M *ᵥ u))) (by rwa [hspan _ (hQM u)])
      (by rw [hspan _ (hQM u), dotProduct_comm, hvM])
    rwa [hspan _ (hQM u)] at this
  · rw [Matrix.toLin'_apply, hM, hv, inv_mul_cancel₀ hvv, one_smul, sub_self]
  · rw [hJ.symm, hJ.hessian_eq, h.kernel, dotProduct_zero]
  · rw [hJ.hessian_eq]
    refine h.pos u ?_ hne
    rw [Matrix.toLin'_apply, hM, dotProduct_comm v u, huv, mul_zero, zero_smul, sub_zero] at hu
    rw [← hBQ, hu, mulVec_zero]
  · refine Fintype.linearIndependent_iff.2 fun c hc a ↦ ?_
    set u := ∑ b : Fin i, c b • B b.castSucc
    have hMu : M *ᵥ u = 0 := by
      rw [← hc, mulVec_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hb : J.label (b.castLE (Nat.le_of_succ_le hi)) = J.label (b.castSucc.castLE hi) := rfl
      rw [mulVec_smul, Matrix.toLin'_apply, hb, hM, hM, ← hlabel, hQQ, ← rowProjection_dotProduct
        B v, hv]
    have hsum : ∀ x, u ⬝ᵥ x = ∑ b : Fin i, c b * (B *ᵥ x) b.castSucc := fun x ↦ by
      simp only [u, sum_dotProduct, smul_dotProduct, smul_eq_mul]
      rfl
    have hQu : Q *ᵥ u = u := by
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [mulVec_smul, ← hlabel, hQQ]
    have e := congrArg (z ⬝ᵥ ·) hMu
    simp only [hM, hQu, dotProduct_sub, dotProduct_smul, dotProduct_zero, smul_eq_mul,
      dotProduct_comm z u, hsum, hBz, Pi.single_eq_of_ne (Fin.castSucc_ne_last _), mul_zero,
      Finset.sum_const_zero, zero_sub, neg_eq_zero, mul_eq_zero, hzv, or_false] at e
    have hu0 : u = 0 := by
      have hzero : (v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ u) = 0 := mul_eq_zero.2 e
      rwa [hM, hQu, hzero, zero_smul, sub_zero] at hMu
    have := hsum (dualRow B a.castSucc)
    rw [hu0, zero_dotProduct, mulVec_dualRow hB] at this
    simpa [Pi.single_apply] using this.symm
  · rw [Matrix.toLin'_apply, hM, hQz, sub_sub_cancel]
  · rw [show a.castLE (Nat.le_of_succ_le hi) = a.castSucc.castLE hi from rfl, hlab _ _ hQz, hBz,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last _)]
  · rw [show (⟨i, hi⟩ : Fin d) = (Fin.last i).castLE hi from rfl, hlab _ _ hQz, hBz,
      Pi.single_eq_same]

variable {n : ℕ} {J : CriticalData (n + 1)}

/-- **The form of an aligned birth** with the rows of its framing: the axis is the kernel, on the
side of the dual vector of the last row where the cubic term rises. -/
theorem exists_isAlignedBirthForm_of_isBirth (hJ : J.IsRegular) (hb : J.IsBirth i) :
    ∃ v, IsAlignedBirthForm (Matrix.of (J.framingRows (i + 1))) v J.hessianMatrix ∧
      rowProjection (Matrix.of (J.framingRows (i + 1))) *ᵥ v = v ∧
      IsUnit (Matrix.of (J.framingRows (i + 1)) * (Matrix.of (J.framingRows (i + 1)))ᵀ).det ∧
      0 < dualRow (Matrix.of (J.framingRows (i + 1))) (Fin.last i) ⬝ᵥ v ∧ 0 < J.cubic v := by
  obtain ⟨h, P, Q, z, hP, hneg, hQ, hoff, hlin, hz, hzero, hone, hcub⟩ :=
    CriticalData.exists_projections_of_isBirth hJ hb
  obtain ⟨e, -, he, -, -, hP', hneg', hQe, hPe, hline, -⟩ :=
    Generation.exists_birth_kernel hJ hb
  rw [CriticalData.framingProjection_eq hP (Or.inl hneg)] at hPe hline
  rw [CriticalData.framingProjection_eq hQ (Or.inr hoff)] at hQe hline
  set B := Matrix.of (J.framingRows (i + 1)) with hBdef
  set v := z - P *ᵥ z with hvdef
  have hve : v = (e ⬝ᵥ z) • e := by
    have := hline z
    rw [hz] at this
    rw [hvdef]
    conv_lhs => arg 1; rw [this]
    exact add_sub_cancel_left _ _
  have hrow : ∀ a : Fin (i + 1), B a = Q *ᵥ J.label (a.castLE h) := fun a ↦ by
    show J.framingRows (i + 1) a = _
    rw [CriticalData.framingRows_eq h, CriticalData.framingProjection_eq hQ (Or.inr hoff)]
  have hBx : ∀ x, Q *ᵥ x = x → ∀ a, (B *ᵥ x) a = J.label (a.castLE h) ⬝ᵥ x := fun x hx a ↦ by
    show B a ⬝ᵥ x = _
    conv_rhs => rw [← hx, dotProduct_mulVec, ← mulVec_transpose, hQ.transpose_eq, ← hrow]
  have hBc : ∀ c, Bᵀ *ᵥ c = ∑ a, c a • B a := fun c ↦ by
    ext l
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hQB : ∀ c, Q *ᵥ (Bᵀ *ᵥ c) = Bᵀ *ᵥ c := fun c ↦ by
    simp only [hBc, mulVec_sum, mulVec_smul, hrow, mulVec_mulVec, hQ.mul_self]
  have hPQ : ∀ x, P *ᵥ (Q *ᵥ x) = P *ᵥ x := fun x ↦ by
    have := congrArg transpose (hQ.mul_eq_of_isPositiveOff hP hoff)
    rw [transpose_mul, hP.transpose_eq, hQ.transpose_eq] at this
    rw [mulVec_mulVec, this]
  have hinj : ∀ c, Bᵀ *ᵥ c = 0 → c = 0 := fun c hc ↦ by
    have hlast : c (Fin.last i) = 0 := by
      have e' := congrArg (· ⬝ᵥ z) hc
      simp only [mulVec_transpose, ← dotProduct_mulVec, zero_dotProduct] at e'
      have hBz : B *ᵥ z = Pi.single (Fin.last i) 1 := funext fun a ↦ by
        rw [hBx z hz]
        cases a using Fin.lastCases with
        | last => rw [Pi.single_eq_same]; exact hone
        | cast a => rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last _)]; exact hzero a
      simpa [hBz] using e'
    have hsum : ∑ a : Fin i, c a.castSucc • P *ᵥ J.label (a.castLE (Nat.le_of_succ_le h)) = 0 := by
      have e' := congrArg (P *ᵥ ·) hc
      simp only [hBc, Fin.sum_univ_castSucc, hlast, zero_smul, add_zero, mulVec_sum, mulVec_smul,
        hrow, hPQ, mulVec_zero] at e'
      exact e'
    funext a
    cases a using Fin.lastCases with
    | last => exact hlast
    | cast a => exact Fintype.linearIndependent_iff.1 hlin _ hsum a
  have hB : IsUnit (B * Bᵀ).det := by
    refine isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1 fun c c' e' ↦
      sub_eq_zero.1 (hinj _ (dotProduct_self_eq_zero.1 ?_)))
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
      show (B * Bᵀ) *ᵥ (c - c') = 0 by rw [mulVec_sub, e', sub_self]]
    simp
  have hQP : rowProjection B = Q := by
    have h₁ : Q * rowProjection B = rowProjection B := Matrix.ext_iff_mulVec.2 fun x ↦ by
      rw [← mulVec_mulVec, rowProjection, ← mulVec_mulVec, ← mulVec_mulVec, hQB]
    have h₂ : rowProjection B * Q = rowProjection B := by
      simpa [transpose_mul, transpose_rowProjection, hQ.transpose_eq] using congrArg transpose h₁
    refine (sub_eq_zero.1 (eq_zero_of_trace_eq_zero (E := Q - rowProjection B)
      (by rw [transpose_sub, hQ.transpose_eq, transpose_rowProjection])
      (by simp only [Matrix.mul_sub, Matrix.sub_mul, hQ.mul_self, h₁, h₂,
        rowProjection_mul_self hB]; abel) ?_)).symm
    have hrowP : Bᵀ * ((B * Bᵀ)⁻¹ * B) = rowProjection B := (Matrix.mul_assoc _ _ _).symm
    rw [trace_sub, hQ.trace_eq, ← hrowP, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul _ hB,
      trace_one, Fintype.card_fin, sub_self]
  have hQv : Q *ᵥ v = v := by rw [hve, mulVec_smul, hQe]
  have hv0 : v ≠ 0 := fun e' ↦ by
    have h0 := hJ.cubic_smul 0 0
    rw [smul_zero] at h0
    rw [e', h0] at hcub
    simp at hcub
  have hHe : J.hessianMatrix *ᵥ e = 0 := funext fun l ↦ by
    have := (hJ.symm (Pi.single l 1) e).trans (he _)
    simpa [hJ.hessian_eq, single_dotProduct] using this
  have hal : IsAlignedBirthForm B v J.hessianMatrix := by
    refine ⟨hJ.transpose_eq, by rw [hve, mulVec_smul, hHe, smul_zero], fun c w hw ↦ ?_,
      fun c hc hcv ↦ ?_, fun w hw ↦ ?_⟩
    · have hQw : Q *ᵥ w = 0 := by rw [← hQP, rowProjection, ← mulVec_mulVec, hw, mulVec_zero]
      rw [← hQB c, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hQ.transpose_eq,
        dotProduct_comm, mulVec_mulVec, ← hQ.commute, ← mulVec_mulVec, hQw, mulVec_zero,
        dotProduct_zero]
    · refine hneg _ ?_ hc
      have h0 : e ⬝ᵥ Bᵀ *ᵥ c = 0 := by
        have ha : e ⬝ᵥ z ≠ 0 := fun e' ↦ hv0 (by rw [hve, e', zero_smul])
        rw [hve, dotProduct_smul, smul_eq_mul, mul_eq_zero] at hcv
        rw [dotProduct_comm]
        exact hcv.resolve_left ha
      have := hline (Bᵀ *ᵥ c)
      rw [hQB, h0, zero_smul, add_zero] at this
      exact this.symm
    · exact hoff w (by rw [← hQP, rowProjection, ← mulVec_mulVec, hw, mulVec_zero])
  have hdual : dualRow B (Fin.last i) = z := by
    have hBz : B *ᵥ z = Pi.single (Fin.last i) 1 := funext fun a ↦ by
      rw [hBx z hz]
      cases a using Fin.lastCases with
      | last => rw [Pi.single_eq_same]; exact hone
      | cast a => rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last _)]; exact hzero a
    rw [dualRow, ← hBz, mulVec_mulVec, mulVec_mulVec, ← rowProjection, hQP, hz]
  refine ⟨v, hal, by rw [hQP, hQv], hB, ?_, hcub⟩
  have hzz : z = v + P *ᵥ z := (sub_add_cancel _ _).symm
  rw [hdual, hzz, add_dotProduct, hve, dotProduct_smul (e ⬝ᵥ z) (P *ᵥ z), dotProduct_comm
    (P *ᵥ z), dotProduct_mulVec e, ← mulVec_transpose, hP.transpose_eq, hPe, zero_dotProduct,
    smul_zero, add_zero, ← hve]
  exact dotProduct_self_pos hv0

/-- **The slope at a birth** of the Morse points near it says that the rows of the framing and
those read from the differential allow the form. -/
theorem isMorseSlope_iff_of_isBirth (hJ : J.IsRegular) (hb : J.IsBirth i) (hin : i + 1 ≤ n)
    {R : Matrix (Fin (i + 1)) (Fin (n + 1)) ℝ}
    (hR : ∀ u a, (R *ᵥ u) a = J.slope u (rowDir a)) :
    J.IsMorseSlope (i + 1) ↔
      IsSlopeForm R (Matrix.of (J.framingRows (i + 1))) J.hessianMatrix := by
  obtain ⟨-, -, -, hM, hoff, -⟩ := Generation.exists_birth_kernel hJ hb
  have hi : i + 1 ≤ n + 1 := hin.trans n.le_succ
  have e : ∀ u, J.morsePairing hi (J.framingProjection (i + 1)) u =
      R *ᵥ u ⬝ᵥ Matrix.of (J.framingRows (i + 1)) *ᵥ u := fun u ↦ Finset.sum_congr rfl fun a _ ↦ by
    rw [hR]
    show _ = _ * (J.framingRows (i + 1) a ⬝ᵥ u)
    rw [CriticalData.framingRows_eq hi]
  refine ⟨fun hs u hu hle ↦ e u ▸ hs hin _ hM u hu ((hJ.hessian_eq u u).trans_le hle),
    fun hs h' P hP u hu hle ↦ ?_⟩
  obtain rfl := hM.eq_of_isPositiveOff hP hoff
  exact (e u).symm ▸ hs u hu (hJ.hessian_eq u u ▸ hle)

end TangleGeneral.Higher
