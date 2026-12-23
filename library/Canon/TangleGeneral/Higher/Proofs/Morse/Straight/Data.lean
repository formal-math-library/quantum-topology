import Canon.CobordismGeneral.Generation.Proofs.Classes.Splitting
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Exists
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Slope

/-!
# Aligned Morse data and their forms

At a Morse point of index `j` whose Hessian is positive on the kernel of `j` rows, the rows of
the framing and these rows make the Hessian an aligned form, and data with an aligned form whose
labels begin with the rows are such a Morse point framed by these rows.  The slope condition of
the step says that the form is allowed by the pairing of the rows, read from the differential, with
those of the framing.

## Main results

* `TangleGeneral.Higher.isAlignedForm_of_isMorse`: the forms of the class.
* `TangleGeneral.Higher.isMorseSlope_iff`, `isAlignedForm_of_isMorseSlope`: the slope class.
-/

open Matrix Module CobordismGeneral

noncomputable section

namespace TangleGeneral.Higher

variable {d j : ℕ}

variable {J : CriticalData d}

/-- The rows of the framing are independent and span the negative directions. -/
theorem framingRows_spec (hJ : J.IsRegular) (h : J.IsMorse j) :
    IsNegativeProjection J.hessianMatrix j (J.framingProjection j) ∧
      IsNegativeOn J.hessianMatrix (J.framingProjection j) ∧
      IsPositiveOff J.hessianMatrix (J.framingProjection j) ∧
      LinearIndependent ℝ (J.framingRows j) := by
  obtain ⟨hj, M, h₁, h₂, h₃, hlin⟩ := (CriticalData.isMorse_iff hJ).1 h
  have e : J.framingProjection j = M :=
    h₁.eq_of_isPositiveOff (Classical.epsilon_spec ⟨M, h₁⟩) h₃
  rw [e]
  refine ⟨h₁, h₂, h₃, ?_⟩
  convert hlin using 1
  exact funext fun i ↦ by rw [CriticalData.framingRows, dif_pos hj, e]

/-- **The form of an aligned Morse point** with the rows of its framing. -/
theorem isAlignedForm_of_isMorse (hJ : J.IsRegular) (h : J.IsMorse j)
    (R : Matrix (Fin j) (Fin d) ℝ) (hpos : ∀ u, R *ᵥ u = 0 → u ≠ 0 → 0 < J.hessian u u) :
    IsAlignedForm R (Matrix.of (J.framingRows j)) J.hessianMatrix ∧
      IsUnit (R * (Matrix.of (J.framingRows j))ᵀ).det := by
  obtain ⟨hM, hneg, hoff, hlin⟩ := framingRows_spec hJ h
  obtain ⟨hj, -⟩ := h
  set M := J.framingProjection j
  set B := Matrix.of (J.framingRows j)
  have hBc : ∀ c, Bᵀ *ᵥ c = ∑ i, c i • J.framingRows j i := fun c ↦ by
    ext a
    simp [B, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hfix : ∀ i, M *ᵥ J.framingRows j i = J.framingRows j i := fun i ↦ by
    simp only [CriticalData.framingRows, dif_pos hj, M, mulVec_mulVec, hM.mul_self]
  have hMB : ∀ c, M *ᵥ (Bᵀ *ᵥ c) = Bᵀ *ᵥ c := fun c ↦ by
    simp only [hBc, mulVec_sum, mulVec_smul, hfix]
  have hinj : Function.Injective (Bᵀ).mulVec := by
    intro c c' e
    rw [hBc, hBc] at e
    exact funext fun i ↦ sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hlin (c - c')
      (by simp [sub_smul, Finset.sum_sub_distrib, e]) i)
  have hBM : ∀ w, B *ᵥ (M *ᵥ w) = B *ᵥ w := fun w ↦ funext fun i ↦ by
    show J.framingRows j i ⬝ᵥ M *ᵥ w = J.framingRows j i ⬝ᵥ w
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.transpose_eq, hfix]
  have hker : ∀ w, B *ᵥ w = 0 → M *ᵥ w = 0 := fun w hw ↦ by
    have hrange : LinearMap.range Bᵀ.mulVecLin = LinearMap.range (Matrix.toLin' M) := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨c, rfl⟩
        exact ⟨_, hMB c⟩
      · have ht := CriticalData.trace_eq_finrank_range (P := Matrix.toLin' M) fun u ↦ by
          simp [hM.mul_self]
        rw [LinearMap.toMatrix'_toLin', hM.trace_eq] at ht
        rw [LinearMap.finrank_range_of_inj hinj, finrank_fin_fun]
        exact_mod_cast ht
    obtain ⟨c, hc⟩ : M *ᵥ w ∈ LinearMap.range Bᵀ.mulVecLin := hrange ▸ ⟨w, rfl⟩
    refine dotProduct_self_eq_zero.1 ?_
    conv_lhs => arg 1; rw [← hc]
    rw [mulVecLin_apply, mulVec_transpose, ← dotProduct_mulVec, hBM, hw, dotProduct_zero]
  have hal : IsAlignedForm R B J.hessianMatrix := by
    refine ⟨hJ.transpose_eq, fun c w hw ↦ ?_, fun c hc ↦ hneg _ (hMB c) hc,
      fun w hw ↦ hoff w (hker w hw), fun u hu hu' ↦ hJ.hessian_eq u u ▸ hpos u hu hu'⟩
    rw [← hMB c, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM.transpose_eq,
      dotProduct_comm, mulVec_mulVec, ← hM.commute, ← mulVec_mulVec, hker w hw, mulVec_zero,
      dotProduct_zero]
  refine ⟨hal, hal.isUnit_det (isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1
    fun c c' e ↦ hinj (sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_))))⟩
  have e' : (B * Bᵀ) *ᵥ (c - c') = 0 := by rw [mulVec_sub, e, sub_self]
  rw [← mulVec_sub, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, e']
  simp

/-- **The splitting of an aligned form**, positive off it. -/
theorem isSplitting_of_isAlignedForm (hJ : J.IsRegular) {R B : Matrix (Fin j) (Fin d) ℝ}
    (h : IsAlignedForm R B J.hessianMatrix) (hu : IsUnit (B * Bᵀ).det) :
    J.IsSplitting j (Matrix.toLin' (rowProjection B)) ∧
      ∀ u, Matrix.toLin' (rowProjection B) u = 0 → u ≠ 0 → 0 < J.hessian u u := by
  refine ⟨⟨fun u ↦ ?_, fun u w ↦ ?_, ?_, fun u w ↦ ?_, fun u hne ↦ ?_⟩, fun u hPu hne ↦ ?_⟩
  · simp [rowProjection_mul_self hu]
  · simp only [Matrix.toLin'_apply]
    rw [dotProduct_mulVec u, ← mulVec_transpose, transpose_rowProjection]
  · have ht := CriticalData.trace_eq_finrank_range (P := Matrix.toLin' (rowProjection B))
      fun u ↦ by simp [rowProjection_mul_self hu]
    rw [LinearMap.toMatrix'_toLin', rowProjection, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, nonsing_inv_mul _ hu, trace_one, Fintype.card_fin] at ht
    have hrow : Bᵀ * ((B * Bᵀ)⁻¹ * B) = rowProjection B := (Matrix.mul_assoc _ _ _).symm
    rw [hrow] at ht
    exact_mod_cast ht.symm
  · have hw : B *ᵥ (w - rowProjection B *ᵥ w) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, mul_rowProjection hu, sub_self]
    have e := h.orth ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ u)) _ hw
    simp only [mulVec_mulVec, ← Matrix.mul_assoc] at e
    simp only [Matrix.toLin'_apply, rowProjection] at e ⊢
    exact ⟨(hJ.hessian_eq _ _).trans e, (hJ.symm _ _).trans ((hJ.hessian_eq _ _).trans e)⟩
  · simp only [Matrix.toLin'_apply] at hne ⊢
    rw [hJ.hessian_eq]
    have e : rowProjection B *ᵥ u = Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ u)) := by
      simp [rowProjection, mulVec_mulVec, Matrix.mul_assoc]
    rw [e] at hne ⊢
    exact h.neg _ hne
  · rw [hJ.hessian_eq]
    refine h.pos u ?_ hne
    rw [← mul_rowProjection hu, ← mulVec_mulVec]
    simp only [Matrix.toLin'_apply] at hPu
    rw [hPu, mulVec_zero]

open Generation (rowDir)

variable {n : ℕ} {J : CriticalData (n + 1)} {R : Matrix (Fin j) (Fin (n + 1)) ℝ}

/-- **The slope condition of the step** says that the rows of the framing and those read from the
differential allow the form. -/
theorem isMorseSlope_iff (hJ : J.IsRegular) (h : J.IsMorse j) (hjn : j ≤ n)
    (hR : ∀ u i, (R *ᵥ u) i = J.slope u (rowDir i)) :
    J.IsMorseSlope j ↔ IsSlopeForm R (Matrix.of (J.framingRows j)) J.hessianMatrix := by
  obtain ⟨hM, -, hoff, -⟩ := framingRows_spec hJ h
  have hj : j ≤ n + 1 := hjn.trans n.le_succ
  have e : ∀ u, J.morsePairing hj (J.framingProjection j) u =
      R *ᵥ u ⬝ᵥ Matrix.of (J.framingRows j) *ᵥ u := fun u ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [hR]
    show _ = _ * (J.framingRows j i ⬝ᵥ u)
    rw [CriticalData.framingRows, dif_pos hj]
  refine ⟨fun hs u hu hle ↦ e u ▸ hs hjn _ hM u hu ((hJ.hessian_eq u u).trans_le hle),
    fun hs h' P hP u hu hle ↦ ?_⟩
  obtain rfl := hM.eq_of_isPositiveOff hP hoff
  exact (e u).symm ▸ hs u hu (hJ.hessian_eq u u ▸ hle)

/-- **The forms of the slope class.** -/
theorem isAlignedForm_of_isMorseSlope (hJ : J.IsRegular) (h : J.IsMorse j) (hjn : j ≤ n)
    (hR : ∀ u i, (R *ᵥ u) i = J.slope u (rowDir i)) (hs : J.IsMorseSlope j) :
    IsAlignedForm R (Matrix.of (J.framingRows j)) J.hessianMatrix ∧
      IsSlopeForm R (Matrix.of (J.framingRows j)) J.hessianMatrix ∧
        PairsPositively R (Matrix.of (J.framingRows j)) := by
  have hs' := (isMorseSlope_iff hJ h hjn hR).1 hs
  obtain ⟨hal, hdet⟩ := isAlignedForm_of_isMorse hJ h R fun u hu hne ↦
    (hs'.pos_rows hu hne).trans_eq (hJ.hessian_eq u u).symm
  exact ⟨hal, hs', hal.pairsPositively hs' (isUnit_det_mul_transpose hdet)⟩

end TangleGeneral.Higher
