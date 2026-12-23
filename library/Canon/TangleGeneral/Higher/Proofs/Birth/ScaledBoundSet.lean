import Canon.TangleGeneral.Higher.Proofs.Birth.ContractData
import Canon.TangleGeneral.Higher.Proofs.Birth.InflectionZoomReadings
import Canon.TangleGeneral.Higher.Proofs.Birth.StartFields
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.BirthAxis
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightAxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomKeep

/-!
# Allowed second derivatives after a zoom

When a frame reads the vectors of another with coordinates multiplied by sizes, its forms are a
factor times those of the other at one time and its recorded vectors one number times those of the
other, the data of the first at a second derivative are those of the second at that over the factor
and the square of the size along the axis, up to positive factors which the class does not see.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.mem_boundSet_of_scaled`: **the allowed numbers.**
* `TangleGeneral.Higher.dotProduct_birthModelForm_mul`: orthonormal changes carry the models.
* `TangleGeneral.Higher.IsStraightFrame.mem_boundSet_weightedFrame`: **those at the end of a zoom.**
-/

open Matrix Set HigherBord HigherTangle
open CobordismGeneral (CriticalData)

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {ι : Type} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F H : StraightFrame k n i l} {a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {ax : Fin (k + n)} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {ℓ ℓ' : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ}
  {t t' : ExtSimplex l → Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l}

/-- **Second derivatives allowed over a factor and the square of the size along the axis are
allowed after a zoom.** -/
theorem IsStraightFrame.mem_boundSet_of_scaled (h : IsStraightFrame R F)
    (hpos : ∀ r, 0 < a s.1 r) {τ ν r₀ c : ℝ} (hν : 0 < ν) (hr₀ : 0 < r₀)
    (hdot : ∀ z z', (F.scaledRead a s.1 *ᵥ H.lift s.1 z) ⬝ᵥ (F.scaledRead a s.1 *ᵥ H.lift s.1 z') =
      z ⬝ᵥ z')
    (hplane : ∀ x, H.plane s.1 x = x →
      F.plane s.1 (fun r ↦ a s.1 r.castSucc * x r) = fun r ↦ a s.1 r.castSucc * x r)
    (hform : ∀ τ' z z', z ⬝ᵥ H.formAt τ' s.1 *ᵥ z' =
      ν * ((F.scaledRead a s.1 *ᵥ H.lift s.1 z) ⬝ᵥ
        F.formAt τ s.1 *ᵥ (F.scaledRead a s.1 *ᵥ H.lift s.1 z')))
    (hcov : ∀ b z, ℓ' s b ⬝ᵥ z = ℓ s b ⬝ᵥ F.scaledRead a s.1 *ᵥ H.lift s.1 z)
    (hwt : ∀ r : Fin (k + n), Real.exp (t' s r.castSucc / 2) =
      r₀ * a s.1 r.castSucc * Real.exp (t s r.castSucc / 2))
    (hc : (s, c / (ν * a s.1 ax.castSucc ^ 2)) ∈ F.boundSet ax g ℓ t) :
    (s, c) ∈ H.boundSet ax g ℓ' t' := by
  intro τ' E hE hEP J hH hC hl
  set T := F.scaledRead a s.1 * LinearMap.toMatrix' (H.lift s.1).toLinearMap
  have hT : ∀ z, T *ᵥ z = F.scaledRead a s.1 *ᵥ H.lift s.1 z := fun z ↦ by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rfl
  have hlift : ∀ z, F.lift s.1 (T *ᵥ z) = fun r ↦ a s.1 r.castSucc * H.lift s.1 z r := fun z ↦ by
    rw [hT, F.scaledRead_mulVec, h.lift_read]
  have hcol : ∀ b, (T * E)ᵀ b = T *ᵥ Eᵀ b := fun b ↦ funext fun r ↦ by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  have horth : (T * E)ᵀ * (T * E) = 1 := by
    rw [← hE]
    ext b b'
    have e := hdot (Eᵀ b) (Eᵀ b')
    rw [← hT, ← hT, ← hcol, ← hcol] at e
    exact e
  set m := a s.1 ax.castSucc
  have hm : 0 < m := hpos _
  let J₀ : CriticalData (n + 1) (FramedLabel (k + n) n) :=
    { J with
      hessian := fun u w ↦ ν⁻¹ * J.hessian u w
      cubic := fun u ↦ m ^ 3 * J.cubic u
      label := (J.label.1, r₀⁻¹ • J.label.2) }
  have hmul : ∀ u, (T * E) *ᵥ u = T *ᵥ (E *ᵥ u) := fun u ↦ (mulVec_mulVec _ _ _).symm
  have h₀ : IsPairClass g i J₀ := hc τ (T * E) horth (fun b ↦ by
      rw [hcol, hlift]
      exact hplane _ (hEP b)) J₀ (fun u w ↦ by
      show ν⁻¹ * J.hessian u w = _
      rw [hH, hform, hmul, hmul, hlift, hlift, hT, hT]
      field_simp
      ring) (fun u ↦ by
      show m ^ 3 * J.cubic u = _
      rw [hC, hmul, hlift, mul_pow]) (by
      show (J.label.1, r₀⁻¹ • J.label.2) = _
      rw [hl]
      refine Prod.ext (funext fun q ↦ funext fun b ↦ ?_) (funext fun b ↦ funext fun r ↦ ?_)
      · show ℓ' s q ⬝ᵥ Eᵀ b = ℓ s q ⬝ᵥ (T * E)ᵀ b
        rw [hcol, hcov, hT]
      · show r₀⁻¹ * (Real.exp (t' s r.castSucc / 2) * H.lift s.1 (Eᵀ b) r) =
          Real.exp (t s r.castSucc / 2) * F.lift s.1 ((T * E)ᵀ b) r
        rw [hcol, hlift, hwt]
        field_simp [hr₀.ne'])
  have h₁ : IsPairClass g i { J₀ with
      hessian := J.hessian, cubic := fun u ↦ ν * (m ^ 3 * J.cubic u) } :=
    IsPairClass.of_smul (J := J₀) hν (fun u w ↦ (mul_inv_cancel_left₀ hν.ne' _).symm) (fun _ ↦ rfl)
      rfl h₀
  have h₂ : IsPairClass g i { J₀ with hessian := J.hessian, cubic := J.cubic } :=
    IsPairClass.congr_sign
      (J := { J₀ with hessian := J.hessian, cubic := fun u ↦ ν * (m ^ 3 * J.cubic u) })
      (fun _ _ ↦ rfl) rfl (fun v b _ hb ↦ by
      replace hb : 0 < b * (ν * (m ^ 3 * J.cubic v)) := hb
      refine (mul_pos_iff_of_pos_left (mul_pos hν (pow_pos hm 3))).1 (hb.trans_eq ?_)
      show b * (ν * (m ^ 3 * J.cubic v)) = ν * m ^ 3 * (b * J.cubic v)
      ring) h₁
  exact IsPairClass.of_smul_recorded (J := { J₀ with hessian := J.hessian, cubic := J.cubic })
    hr₀ rfl rfl rfl (smul_inv_smul₀ hr₀.ne' _).symm h₂

/-- **Orthonormal changes of the coordinates carry the models over dual vectors.** -/
theorem dotProduct_birthModelForm_mul {d i : ℕ} {B : Matrix (Fin (i + 1)) (Fin d) ℝ}
    (hB : IsUnit (B * Bᵀ).det) {T : Matrix (Fin d) (Fin d) ℝ} (hT : Tᵀ * T = 1) (ε : ℝ)
    (u w : Fin d → ℝ) :
    u ⬝ᵥ birthModelForm ε (B * T) (dualRow (B * T) (Fin.last i)) *ᵥ w =
      (T *ᵥ u) ⬝ᵥ birthModelForm ε B (dualRow B (Fin.last i)) *ᵥ (T *ᵥ w) := by
  have hT' : T * Tᵀ = 1 := mul_eq_one_comm.1 hT
  have hBT : B * T * (B * T)ᵀ = B * Bᵀ := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc T, hT', Matrix.one_mul]
  have hP : rowProjection (B * T) = Tᵀ * rowProjection B * T := by
    rw [rowProjection, rowProjection, hBT, transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [dotProduct_birthModelForm_dualRow (hBT ▸ hB), dotProduct_birthModelForm_dualRow hB]
  congr 1
  · rw [hP, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_sub]
    congr 1
    · rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hT, one_mulVec]
    · rw [dotProduct_mulVec u Tᵀ, vecMul_transpose]
  · simp only [mulVec_mulVec]

variable {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} {E : DualEnds k n i l}
  {e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ}

/-- **At the end of a zoom** second derivatives are allowed for the model with factors over the
start fields where, times the weight over the square of the size along the axis, they are allowed
for the frame. -/
theorem IsStraightFrame.mem_boundSet_weightedFrame (h : IsStraightFrame R F)
    (hpos : ∀ u r, 0 < a u r) (hE : IsDualEnds R₀ a₀ E) (he : ∀ u b, 0 < e u b)
    (hrows : E.startRows s.1 = F.startRows a e s.1)
    (hproduct : E.startProduct s.1 = F.startProduct a s.1)
    (hplane : E.plane s.1 = zoomedPlane a F.plane s.1) {r₀ c : ℝ} (hr₀ : 0 < r₀)
    (hwt : ∀ r : Fin (k + n), r₀ * a s.1 r.castSucc * Real.exp (t s r.castSucc / 2) = 1)
    (hc : (s, c * F.weight s.1 / a s.1 ax.castSucc ^ 2) ∈ F.boundSet ax g ℓ t) :
    (s, c) ∈ ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).weightedFrame F.scale e fun _ ↦ 1).boundSet ax g
      (F.zoomedCovectors a ℓ) fun _ ↦ 0 := by
  set G := E.fieldsAt (fun _ ↦ 0) R₀ a₀ with hG
  obtain ⟨hGrows, hGsplit⟩ := DualEnds.fieldsAt_zero_eq hE s.1
  have hsplit : G.splitForm s.1 = F.startProduct a s.1 := hGsplit.trans hproduct
  have hpd := h.posDef_startProduct hpos s.1
  set T := F.scaledRead a s.1 * orthoBasis (F.startProduct a s.1) with hTdef
  have hT : ∀ z, F.scaledRead a s.1 *ᵥ (G.weightedFrame F.scale e fun _ ↦ 1).lift s.1 z =
      T *ᵥ z := fun z ↦ by
    show F.scaledRead a s.1 *ᵥ orthoLift (G.splitForm s.1) z = _
    rw [hsplit, hTdef, ← mulVec_mulVec]
    rfl
  have hTT : Tᵀ * T = 1 := by
    rw [hTdef, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F.scaledRead a s.1)ᵀ,
      ← Matrix.mul_assoc]
    exact transpose_orthoBasis_mul_mul hpd
  have hread : diagonal (e s.1) * G.readRows s.1 = F.rows s.1 * T := by
    rw [DualFields.readRows, hGrows, hsplit, hrows, StraightFrame.startRows,
      StraightFrame.dividedRows, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      diagonal_mul_diagonal_inv (he s.1), Matrix.one_mul, hTdef, ← Matrix.mul_assoc]
  refine h.mem_boundSet_of_scaled (t := t) (ℓ := ℓ) (fun r ↦ hpos s.1 r) (τ := 1)
    (ν := (F.weight s.1)⁻¹) (inv_pos.2 (h.weight_pos _)) hr₀ (fun z z' ↦ ?_) (fun x hx ↦ ?_)
    (fun τ' z z' ↦ ?_) (fun b z ↦ ?_) (fun r ↦ ?_) ?_
  · rw [hT, hT, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hTT, one_mulVec]
  · have hx' : zoomedPlane a F.plane s.1 x = x := by
      rw [← hplane]
      exact hx
    exact (zoomedPlane_eq_self_iff hpos _ _).1 hx'
  · rw [hT, hT]
    simp only [StraightFrame.formAt, DualFields.weightedFrame, DualFields.frame, straightPathForm,
      straightPathAxis, one_smul, ← add_smul, sub_add_cancel,
      pieceClock_one (show (0 : ℕ) ≤ 2 by omega), pieceClock_one (show (1 : ℕ) ≤ 2 by omega),
      sub_self, zero_smul, zero_add, smul_mulVec,
      dotProduct_smul, smul_eq_mul, hread, inv_mul_cancel_left₀ (h.weight_pos _).ne']
    exact dotProduct_birthModelForm_mul (h.isUnit_det _) hTT _ z z'
  · rw [hT, StraightFrame.zoomedCovectors, mulVec_transpose, dotProduct_mulVec]
  · simpa using (hwt r).symm
  · convert hc using 2
    field_simp

end TangleGeneral.Higher

end
