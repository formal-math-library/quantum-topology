import Canon.TangleGeneral.Higher.Proofs.Birth.ModelAxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightAxisData

/-!
# Second derivatives which the slopes allow along straight frames

Where the axis of a straight frame is the vector dual to the last row and the row of the axis
coordinate lies in the span of the rows, the forms on the way are between the given form and the
multiple of the model of that axis.  So a second derivative with which the slopes allow both, added
along that row, is allowed at all times, without a large factor.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.mem_boundSet_of_isSlopeForm`: **the second derivatives.**
-/

open Matrix Set CobordismGeneral HigherBord
open CobordismGeneral.Generation (rowDir)
open scoped ContDiff

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} {ax : Fin (k + n)}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {ℓ : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ} {t : ExtSimplex l → Fin (k + (n + 1)) → ℝ}

/-- **A second derivative which the slopes allow with the form and with the multiple of its model
is allowed**, for an axis dual to the last row, the row of the axis in the span and covectors
which project to the rows. -/
theorem IsStraightFrame.mem_boundSet_of_isSlopeForm (h : IsStraightFrame R F) {s : ExtSimplex l}
    (hi : i ≤ n) (a₀ : ι) (hax : ∀ x, F.lift s.1 x ax = (R s.1 a₀ *ᵥ x) (Fin.last i))
    (haxis : F.axis s.1 = dualRow (F.rows s.1) (Fin.last i))
    (hspan : rowProjection (F.rows s.1) *ᵥ R s.1 a₀ (Fin.last i) = R s.1 a₀ (Fin.last i))
    (hrows : ∀ a : Fin (i + 1), rowProjection (F.rows s.1) *ᵥ
      ℓ s (a.castLE (Nat.succ_le_succ hi)) = F.rows s.1 a)
    (hslope : ∀ a x b, F.plane s.1 (F.lift s.1 x) = F.lift s.1 x →
      (R s.1 a *ᵥ x) b = (Fin.snoc (fun c : Fin n ↦ (g a *ᵥ fun r ↦
        Real.exp (t s r.castSucc / 2) * F.lift s.1 x r) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ)
          (rowDir b)) {c : ℝ}
    (hc : c < 0 → ∀ a,
      IsSlopeForm (R s.1 a) (F.rows s.1)
          (F.form s.1 + c • vecMulVec (R s.1 a₀ (Fin.last i)) (R s.1 a₀ (Fin.last i))) ∧
        IsSlopeForm (R s.1 a) (F.rows s.1) (F.weight s.1 •
            birthModelForm (F.scale s.1) (F.rows s.1) (dualRow (F.rows s.1) (Fin.last i)) +
          c • vecMulVec (R s.1 a₀ (Fin.last i)) (R s.1 a₀ (Fin.last i)))) :
    (s, c) ∈ F.boundSet ax g ℓ t := by
  intro τ E hE hEP J hH hC hlabel
  set B := F.rows s.1
  set r := R s.1 a₀ (Fin.last i)
  set v := dualRow B (Fin.last i)
  set a := pieceClock 0 τ
  have hv : straightPathAxis B (F.axis s.1) (pieceClock 1 τ) = v := by
    rw [straightPathAxis, haxis]
    module
  obtain ⟨hcone, hal, hsl⟩ := h.straightPath_mem τ s.1
  rw [hv] at hcone hal
  set H := F.formAt τ s.1
  have hformAt : H = (1 - a) • F.form s.1 +
      a • (F.weight s.1 • birthModelForm (F.scale s.1) B v) := by
    show straightPathForm _ _ _ _ _ _ _ = _
    rw [straightPathForm, hv]
  have hBE : B * (E * Eᵀ) = B := h.rows_mul_frame hE hEP
  have hB := h.isUnit_det s.1
  have hfix : rowProjection B *ᵥ v = v := rowProjection_mulVec_dualRow hB _
  have hEv : E *ᵥ (Eᵀ *ᵥ v) = v := mulVec_transpose_of_span hBE hfix
  have hrE : ∀ u, F.lift s.1 (E *ᵥ u) ax = (Eᵀ *ᵥ r) ⬝ᵥ u := fun u ↦ by
    rw [hax, mulVec_transpose E r, ← dotProduct_mulVec]
    rfl
  have hDH : (slopeData 1 J).hessianMatrix =
      Eᵀ * H * E + c • vecMulVec (Eᵀ *ᵥ r) (Eᵀ *ᵥ r) := by
    ext b e
    show J.hessian _ _ = _
    rw [hH, hrE, hrE, ← dotProduct_restrict]
    simp [Matrix.mulVec_single, vecMulVec_apply, Matrix.add_apply]
  have hreg : (slopeData 1 J).IsRegular := by
    refine ⟨fun u w ↦ ?_, ?_, fun c' u ↦ ?_⟩
    · show J.hessian u w = _
      rw [hH, hrE, hrE, hDH, dotProduct_add_square_mulVec, dotProduct_restrict]
    · rw [hDH, transpose_add, transpose_smul, transpose_vecMulVec, transpose_mul, transpose_mul,
        transpose_transpose, hal.symm, Matrix.mul_assoc]
    · show J.cubic (c' • u) = c' ^ 3 * J.cubic u
      simp [hC, mulVec_smul, mul_pow]
  have hdual : dualRow (B * E) (Fin.last i) = Eᵀ *ᵥ v := dualRow_restrict hBE _
  have hrv : (Eᵀ *ᵥ r) ⬝ᵥ (Eᵀ *ᵥ v) = (R s.1 a₀ *ᵥ v) (Fin.last i) := by
    rw [← hrE, hEv, hax]
  have hproj : rowProjection (B * E) *ᵥ (Eᵀ *ᵥ r) = Eᵀ *ᵥ r := by
    have hPE : rowProjection B * (E * Eᵀ) = rowProjection B := by
      rw [rowProjection, Matrix.mul_assoc _ B, hBE]
    rw [rowProjection_restrict hBE, mulVec_mulVec, Matrix.mul_assoc _ E, Matrix.mul_assoc Eᵀ,
      hPE, ← mulVec_mulVec, hspan]
  have : Nonempty ι := ⟨a₀⟩
  refine isPairClass_of_axisForm (H := Eᵀ * H * E) (R := fun l ↦ R s.1 l * E) (B := B * E)
    (r := Eᵀ *ᵥ r) (c := c) (m := c) hreg hi
    (hdual ▸ hal.restrict hE hBE hfix) ?_ (fun l ↦ hdual ▸ mem_slopeCone_restrict hBE (hcone l))
    hproj ?_ hDH right_mem_uIcc ?_ ?_ (fun l u b ↦ ?_)
    (fun l u hu hle _ ↦ (hsl l).restrict hE u hu hle) (fun hneg _ l ↦ ?_)
  · rw [mul_transpose_restrict B hBE]
    exact hB
  · rw [hdual, hrv]
    exact (hcone a₀).2.1.ne'
  · intro b
    rw [hlabel]
    show rowProjection (B * E) *ᵥ (fun e ↦ ℓ s (b.castLE _) ⬝ᵥ Eᵀ e) = (B * E) b
    have hPE : rowProjection B * (E * Eᵀ) = rowProjection B := by
      rw [rowProjection, Matrix.mul_assoc _ B, hBE]
    rw [show (fun e ↦ ℓ s (b.castLE _) ⬝ᵥ Eᵀ e) = Eᵀ *ᵥ ℓ s (b.castLE _) from
        funext fun e ↦ dotProduct_comm _ _,
      rowProjection_restrict hBE, mulVec_mulVec, Matrix.mul_assoc _ E, Matrix.mul_assoc Eᵀ,
      hPE, ← mulVec_mulVec, hrows]
    exact funext fun e ↦ by simp [B, Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  · rw [hdual, hC, hEv, hax]
    exact pow_pos (hcone a₀).2.1 3
  · have hu : E *ᵥ u = ∑ e, u e • Eᵀ e := funext fun q ↦ by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hP : F.plane s.1 (F.lift s.1 (E *ᵥ u)) = F.lift s.1 (E *ᵥ u) := by
      simp [hu, map_sum, hEP]
    rw [← mulVec_mulVec, hslope l _ b hP]
    show _ = frameMap (rowVectors (g l) _) u (rowDir b)
    rw [frameMap_apply]
    induction (rowDir b : Fin (n + 1)) using Fin.lastCases with
    | last => simp [Finset.sum_apply, rowVectors]
    | cast e =>
      simp [Finset.sum_apply, rowVectors, hu, map_sum, mulVec, dotProduct, Finset.mul_sum,
        StraightFrame.frameLabels, hlabel, mul_left_comm]
      exact Finset.sum_comm
  · obtain ⟨h₁, h₂⟩ := hc hneg l
    have hcomb := convex_setOf_isSlopeForm (R s.1 l) B h₁ h₂
      (sub_nonneg.2 (pieceClock_mem 0 τ).2) (pieceClock_mem 0 τ).1 (sub_add_cancel 1 a)
    have e : (1 - a) • (F.form s.1 + c • vecMulVec r r) +
        a • (F.weight s.1 • birthModelForm (F.scale s.1) B v + c • vecMulVec r r) =
        H + c • vecMulVec r r := by
      rw [hformAt]
      module
    rw [e] at hcomb
    have := hcomb.restrict hE
    rwa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec,
      vecMulVec_mul, ← mulVec_transpose] at this

end TangleGeneral.Higher
