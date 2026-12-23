import Canon.TangleGeneral.FramedFunctions.Proofs.OrthogonalFrames
import Canon.TangleGeneral.Higher.Proofs.Classes.Slope

/-!
# The slope classes in orthogonally changed frames

An orthogonal change of the coordinates of the critical data carries negative projections to
negative projections and keeps the pairings of rows, so it keeps the slope classes when the
recorded vectors are combined by the same matrix: one orthonormal frame decides the class.

## Main results

* `TangleGeneral.Higher.HasSlope.of_orthogonal`, `IsSlopeStep.of_orthogonal`: the data.
* `TangleGeneral.Higher.hasDataAt_isSlopeStep_orthogonal`: the data of all charts at a point.
-/

open Set Matrix CobordismGeneral
open CobordismGeneral.Generation (rowDir)
open TangleGeneral.FramedFunctions (HasDataAt)

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {M P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- A product with the transpose on both sides is the product. -/
private theorem dotProduct_transpose_mulVec (hM : M * Mᵀ = 1) (x y : Fin (n + 1) → ℝ) :
    (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hM, one_mulVec]

/-- Vectors combined back. -/
private theorem transpose_mulVec_mulVec (hM' : Mᵀ * M = 1) (x : Fin (n + 1) → ℝ) :
    Mᵀ *ᵥ (M *ᵥ x) = x := by
  rw [mulVec_mulVec, hM', one_mulVec]

/-- Negative projections in changed coordinates give negative projections. -/
private theorem isNegativeProjection_conj {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r : ℕ}
    (hM : M * Mᵀ = 1) (h : IsNegativeProjection (M * H * Mᵀ) r P) :
    IsNegativeProjection H r (Mᵀ * P * M) where
  transpose_eq := by
    rw [transpose_mul, transpose_mul, transpose_transpose, h.transpose_eq, Matrix.mul_assoc]
  mul_self := by
    rw [show Mᵀ * P * M * (Mᵀ * P * M) = Mᵀ * P * (M * Mᵀ) * P * M by simp only [Matrix.mul_assoc],
      hM, Matrix.mul_one, Matrix.mul_assoc Mᵀ P P, h.mul_self]
  commute := by
    have hH : H = Mᵀ * (M * H * Mᵀ) * M := by
      rw [show Mᵀ * (M * H * Mᵀ) * M = (Mᵀ * M) * H * (Mᵀ * M) by simp only [Matrix.mul_assoc],
        mul_eq_one_comm.1 hM, Matrix.one_mul, Matrix.mul_one]
    generalize hH' : M * H * Mᵀ = H' at h hH
    subst hH
    have h₁ : ∀ A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        Mᵀ * A * M * (Mᵀ * B * M) = Mᵀ * (A * B) * M := fun A B ↦ by
      rw [show Mᵀ * A * M * (Mᵀ * B * M) = Mᵀ * A * (M * Mᵀ) * B * M by
        simp only [Matrix.mul_assoc], hM, Matrix.mul_one, Matrix.mul_assoc Mᵀ A B]
    rw [h₁, h₁, h.commute]
  trace_eq := by
    rw [Matrix.trace_mul_cycle, hM, Matrix.one_mul, h.trace_eq]
  nonpos v := by
    have h' := h.nonpos (M *ᵥ v)
    simp only [← mulVec_mulVec] at h' ⊢
    rwa [dotProduct_mulVec _ M, ← mulVec_transpose] at h'
  nonneg v := by
    have h' := h.nonneg (M *ᵥ v)
    have hv : v - (Mᵀ * P * M) *ᵥ v = Mᵀ *ᵥ (M *ᵥ v - P *ᵥ (M *ᵥ v)) := by
      rw [mulVec_sub, transpose_mulVec_mulVec (mul_eq_one_comm.1 hM)]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [hv]
    simp only [← mulVec_mulVec] at h' ⊢
    rwa [dotProduct_mulVec _ M, ← mulVec_transpose] at h'

/-- **An orthogonal change of coordinates keeps the slope conditions.** -/
theorem HasSlope.of_orthogonal {J J' : CriticalData (n + 1)} (hM : M * Mᵀ = 1)
    (hJ : J.IsRegular) (hH : ∀ u w, J'.hessian u w = J.hessian (u ᵥ* M) (w ᵥ* M))
    (hC : ∀ u, J'.cubic u = J.cubic (u ᵥ* M)) (hl : ∀ a, J'.label a = M *ᵥ J.label a)
    (hS : ∀ u a, J'.slope u a = J.slope (u ᵥ* M) a) (h : HasSlope j J) : HasSlope j J' := by
  have hM' : Mᵀ * M = 1 := mul_eq_one_comm.1 hM
  have hmat : J'.hessianMatrix = M * J.hessianMatrix * Mᵀ := by
    ext a b
    rw [CriticalData.apply_eq_dotProduct (M * J.hessianMatrix * Mᵀ), ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec _ M, mulVec_transpose, ← hJ.hessian_eq, ← hH]
    rfl
  have hu : ∀ u : Fin (n + 1) → ℝ, u ≠ 0 → u ᵥ* M ≠ 0 := fun u hu e ↦ hu <| by
    rw [← Matrix.vecMul_one u, ← hM, ← vecMul_vecMul, e, zero_vecMul]
  have hlab : ∀ {r : ℕ} (hr : r ≤ n + 1) (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) u
      (i : Fin r), (Mᵀ * Q * M) *ᵥ J.label (i.castLE hr) ⬝ᵥ (u ᵥ* M) =
        Q *ᵥ J'.label (i.castLE hr) ⬝ᵥ u := fun hr Q u i ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hl, ← mulVec_transpose M u,
      dotProduct_transpose_mulVec hM]
  have hpair : ∀ {r : ℕ} (hr : r ≤ n + 1) (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) u,
      J.morsePairing hr (Mᵀ * Q * M) (u ᵥ* M) = J'.morsePairing hr Q u := fun hr Q u ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [hS, hlab]
  refine ⟨fun hj Q hQ u hu0 hneg ↦ ?_, fun i hi hin hn Q hQ ↦ ?_⟩
  · rw [← hpair]
    exact h.1 hj _ (isNegativeProjection_conj hM (hmat ▸ hQ)) _ (hu u hu0) (hH u u ▸ hneg)
  obtain ⟨h₁, h₂⟩ := h.2 i hi hin hn (Mᵀ * Q * M) (isNegativeProjection_conj hM (hmat ▸ hQ))
  refine ⟨fun u hu0 hneg ht ↦ ?_, fun v hQv hv hker ↦ ?_⟩
  swap
  · have hw : ∀ w, J.hessian (v ᵥ* M) w = 0 := fun w ↦ by
      have hw := hker (M *ᵥ w)
      rwa [hH, ← mulVec_transpose M (M *ᵥ w), transpose_mulVec_mulVec hM'] at hw
    have := h₂ (v ᵥ* M)
      (by rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_transpose M v, mulVec_mulVec v M, hM,
        one_mulVec, hQv])
      (by rw [← mulVec_transpose M v, dotProduct_transpose_mulVec hM, hv]) hw
    rwa [hS, hC]
  rw [← hpair]
  exact h₁ _ (hu u hu0) (hH u u ▸ hneg) fun r hr ↦ by rw [hlab, ht r hr]

variable {g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}

/-- **The slope classes do not depend on the frame**: they pass to data in orthogonally changed
coordinates with the recorded vectors combined by the matrix. -/
theorem IsSlopeStep.of_orthogonal {z : SymmetricJet (n + 1) (FramedLabel (k + n) n)}
    {J' : CriticalData (n + 1) (FramedLabel (k + n) n)} (hM : M * Mᵀ = 1)
    (hH : ∀ u w, J'.hessian u w = (ofJet z.1).hessian (u ᵥ* M) (w ᵥ* M))
    (hC : ∀ u, J'.cubic u = (ofJet z.1).cubic (u ᵥ* M))
    (hl : ∀ a, J'.label.1 a = M *ᵥ z.1.2.2.2.1 a)
    (hF : ∀ a, J'.label.2 a = ∑ b, M a b • z.1.2.2.2.2 b) (h : IsSlopeStep g j (ofJet z.1)) :
    IsSlopeStep g j J' := by
  have hM' : Mᵀ * M = 1 := mul_eq_one_comm.1 hM
  let E : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] Fin (n + 1) → ℝ :=
    LinearEquiv.ofLinearMap M.vecMulLinear Mᵀ.vecMulLinear
      (LinearMap.ext fun u ↦ show (u ᵥ* Mᵀ) ᵥ* M = u by
        rw [Matrix.vecMul_vecMul, hM', Matrix.vecMul_one])
      (LinearMap.ext fun u ↦ show (u ᵥ* M) ᵥ* Mᵀ = u by
        rw [Matrix.vecMul_vecMul, hM, Matrix.vecMul_one])
  have hfilt : ∀ i, (slopeData g (ofJet z.1)).IsInFiltration i →
      (slopeData g J').IsInFiltration i := fun i ↦
    FramedFunctions.isInFiltration_of_isometry (e := E)
      (fun u w ↦ show (u ᵥ* M) ⬝ᵥ (w ᵥ* M) = u ⬝ᵥ w by
        rw [← mulVec_transpose, ← mulVec_transpose, dotProduct_transpose_mulVec hM])
      hH hC fun a ↦ show z.1.2.2.2.1 a = J'.label.1 a ᵥ* M by
        rw [hl, ← mulVec_transpose, transpose_mulVec_mulVec hM']
  refine h.imp (hfilt j) fun h ↦ ⟨(CriticalData.isInFiltration_succ _).1
    (hfilt (j + 1) ((CriticalData.isInFiltration_succ _).2 h.1)),
    HasSlope.of_orthogonal (J := slopeData g (ofJet z.1)) hM ?_ hH hC hl (fun u a ↦ ?_) h.2⟩
  · exact Generation.isRegular_ofJet (⟨slopeJet g z.1, z.2⟩ : SymmetricJet (n + 1))
  · show frameMap (rowVectors g J'.label.2) u a = frameMap (rowVectors g z.1.2.2.2.2) (u ᵥ* M) a
    have hrow : ∀ c, rowVectors g J'.label.2 c = ∑ b, M c b • rowVectors g z.1.2.2.2.2 b := by
      intro c
      ext i
      induction i using Fin.lastCases with
      | last => simp [rowVectors, Finset.sum_apply]
      | cast i => simp [rowVectors, hF, Finset.sum_apply, Matrix.mulVec_sum, Matrix.mulVec_smul]
    simp only [frameMap_apply, hrow, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    rfl

/-- **One frame decides**: at a point, data in the class in a frame are so in a frame changed by
an orthogonal matrix, the values of the covectors and the recorded vectors changed with it. -/
theorem hasDataAt_isSlopeStep_orthogonal {S : Set (Canon.Bordism.Ambient (n + 1))}
    {x : Canon.Bordism.Ambient (n + 1)} {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {l : Fin (n + 1) → Fin (n + 1) → ℝ} {F : Fin (n + 1) → Fin (k + n) → ℝ}
    (hM : M * Mᵀ = 1) (h : HasDataAt (IsSlopeStep g j) S x (v, (l, F))) :
    HasDataAt (IsSlopeStep g j) S x
      (fun a ↦ ∑ b, M a b • v b, (fun a ↦ M *ᵥ l a, fun a ↦ ∑ b, M a b • F b)) :=
  h.changeFrame hM fun z J' hz hJ' hH hC hQ ↦
    IsSlopeStep.of_orthogonal (z := z) hM hH hC
      (fun a ↦ by rw [hJ', show z.1.2.2.2 = (l, F) from hz])
      (fun a ↦ by rw [hJ', show z.1.2.2.2 = (l, F) from hz]) hQ

end TangleGeneral.Higher
