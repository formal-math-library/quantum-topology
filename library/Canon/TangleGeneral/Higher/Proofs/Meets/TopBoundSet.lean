import Canon.TangleGeneral.Higher.Proofs.Birth.StraightAxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.TopClass
import Canon.TangleGeneral.Higher.Proofs.Meets.TopFieldsProducer

/-!
# Second derivatives allowed at the top axis

At the top axis the rows span the plane, on which the forms of a straight move are negative off
the axes.  So data with a negative second derivative are Morse points of the top index, with
slopes which pair positively as those of the births do, and every nonpositive second derivative is
allowed.  A positive one gives Morse points of the index below where the labels before the last
frame the negative directions.  They do at every time and for every such second derivative when
the axis at the start and the last dual vector are close along the coordinate of the axis.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.mem_boundSet_top`: **all these second derivatives are
  allowed.**
* `TangleGeneral.Higher.IsTopFields.mem_boundSet_frame`: **every one for the frames of the fields.**
-/

open Matrix Set HigherBord CobordismGeneral
open CobordismGeneral.Generation (Coord rowDir)

noncomputable section

-- The Hessians are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsStraightFrame

variable {k n l : ℕ} {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (n + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n n l} (h : IsStraightFrame R F)
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {ax : Fin (k + n)}
  {ℓ : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ} {t : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
include h

/-- **The second derivatives allowed at the top axis**: with the rows factors times the covectors
on the plane and the slopes with a time those of the matrices, every nonpositive one, and every
positive one where the axis and the last dual vector are close along the coordinate of the axis. -/
theorem mem_boundSet_top {s : ExtSimplex l} (a₀ : ι)
    (hax : ∀ x, F.lift s.1 x ax = (R s.1 a₀ *ᵥ x) (Fin.last n))
    {e : Fin (n + 1) → ℝ} (he : ∀ a, 0 < e a)
    (hrows : ∀ a : Fin (n + 1), rowProjection (F.rows s.1) *ᵥ ℓ s a = (e a)⁻¹ • F.rows s.1 a)
    (hslope : ∀ a x (b : Fin (n + 1)), n + 1 ≤ n + (b : ℕ) →
      F.plane s.1 (F.lift s.1 x) = F.lift s.1 x →
      e b * (R s.1 a *ᵥ x) b = (Fin.snoc (fun c : Fin n ↦ (g a *ᵥ fun r ↦
        Real.exp (t s r.castSucc / 2) * F.lift s.1 x r) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ)
          (rowDir b)) {c : ℝ}
    (hclose : 0 < c → ∀ y, F.plane s.1 (F.lift s.1 y) = F.lift s.1 y → F.lift s.1 y ax ≠ 0 →
      let z := dualRow (F.rows s.1) (Fin.last n)
      let v := F.axis s.1
      let d := F.lift s.1 v ax • z - F.lift s.1 z ax • v
      (d ⬝ᵥ d) * F.lift s.1 y ax ^ 2 <
        (F.lift s.1 v ax * F.lift s.1 z ax) ^ 2 * (y ⬝ᵥ y)) :
    (s, c) ∈ F.boundSet ax g ℓ t := by
  intro τ E hE hEP J hH hC hlabel
  obtain ⟨hcone, hal, -⟩ := h.straightPath_mem τ s.1
  have hzero := h.mem_boundSet_zero (g := g) (ℓ := ℓ) (t := t) le_rfl a₀ hax he
    (fun a ↦ hrows a) hslope τ E hE hEP
  rcases eq_or_ne c 0 with rfl | hc0
  · exact hzero J hH hC hlabel
  let J₀ : CriticalData (n + 1) (FramedLabel (k + n) n) :=
    { J with hessian := fun u w ↦ (E *ᵥ u) ⬝ᵥ F.formAt τ s.1 *ᵥ (E *ᵥ w) }
  have h₀ : IsPairClass g n J₀ := hzero J₀ (fun u w ↦ by simp [J₀]) hC hlabel
  set B := F.rows s.1
  have hB := h.isUnit_det s.1
  have hBE : B * (E * Eᵀ) = B := h.rows_mul_frame hE hEP
  have hdet : IsUnit (B * E).det := by
    have e' : IsUnit ((B * E) * (B * E)ᵀ).det := by rwa [mul_transpose_restrict B hBE]
    rw [det_mul] at e'
    exact isUnit_of_mul_isUnit_left e'
  have hspan : ∀ u, ∃ q, E *ᵥ u = Bᵀ *ᵥ q := fun u ↦ by
    refine ⟨((B * E)ᵀ)⁻¹ *ᵥ u, ?_⟩
    rw [← mulVec_transpose_restrict (E := E) hBE, mulVec_mulVec u (B * E)ᵀ,
      mul_nonsing_inv _ (by rwa [det_transpose]), one_mulVec]
  have hproj : ∀ u, rowProjection B *ᵥ (E *ᵥ u) = E *ᵥ u := fun u ↦ by
    obtain ⟨q, hq⟩ := hspan u
    rw [hq, rowProjection_mulVec_transpose hB]
  set H := Eᵀ * F.formAt τ s.1 * E with hHdef
  set ρ : Coord (n + 1) := fun b ↦ F.lift s.1 (Eᵀ b) ax
  have hρ : ∀ u, ρ ⬝ᵥ u = F.lift s.1 (E *ᵥ u) ax := fun u ↦ by
    rw [show E *ᵥ u = ∑ b, u b • Eᵀ b from funext fun r ↦ by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]]
    simp [ρ, dotProduct, map_sum, Finset.sum_apply, mul_comm]
  have hJ₁ : ∀ u w, J.hessian u w = u ⬝ᵥ (H + c • vecMulVec ρ ρ) *ᵥ w := fun u w ↦ by
    rw [hH, hHdef, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_restrict, smul_eq_mul, smul_eq_mul,
      dotProduct_comm u ρ, hρ, hρ]
    ring
  have hsymm : Hᵀ = H := by
    rw [hHdef, transpose_mul, transpose_mul, transpose_transpose, hal.symm, Matrix.mul_assoc]
  set v := straightPathAxis B (F.axis s.1) (pieceClock 1 τ)
  have hE' : ∀ p, rowProjection B *ᵥ p = p → E *ᵥ (Eᵀ *ᵥ p) = p := fun p hp ↦
    mulVec_transpose_of_span hBE hp
  have hdot : ∀ p q, rowProjection B *ᵥ p = p → (Eᵀ *ᵥ p) ⬝ᵥ (Eᵀ *ᵥ q) = p ⬝ᵥ q := fun p q hp ↦ by
    rw [dotProduct_mulVec, vecMul_transpose, hE' p hp]
  have hdot' : ∀ u p, u ⬝ᵥ (Eᵀ *ᵥ p) = (E *ᵥ u) ⬝ᵥ p := fun u p ↦ by
    rw [dotProduct_mulVec, vecMul_transpose]
  have hker : H *ᵥ (Eᵀ *ᵥ v) = 0 := by
    rw [hHdef, ← mulVec_mulVec, ← mulVec_mulVec, hE' v (hcone a₀).1, hal.kernel, mulVec_zero]
  have hneg : ∀ u, u ⬝ᵥ (Eᵀ *ᵥ v) = 0 → u ≠ 0 → u ⬝ᵥ H *ᵥ u < 0 := fun u hu hu0 ↦ by
    obtain ⟨q, hq⟩ := hspan u
    rw [hHdef, dotProduct_restrict, hq]
    refine hal.neg q (fun e' ↦ hu0 ?_) (by rw [← hq, ← hdot']; exact hu)
    have := congrArg (Eᵀ *ᵥ ·) (hq.trans e')
    simpa [mulVec_mulVec, hE] using this
  have hρv : 0 < ρ ⬝ᵥ (Eᵀ *ᵥ v) := by
    rw [hρ, hE' v (hcone a₀).1, hax]
    exact (hcone a₀).2.1
  have hlab' : ∀ a u, J.label.1 a ⬝ᵥ u = (e a)⁻¹ * (B *ᵥ (E *ᵥ u)) a := fun a u ↦ by
    have e₁ : J.label.1 a = Eᵀ *ᵥ ℓ s a := by
      rw [hlabel]
      exact funext fun b ↦ show ℓ s a ⬝ᵥ Eᵀ b = Eᵀ b ⬝ᵥ ℓ s a from dotProduct_comm _ _
    rw [e₁, dotProduct_comm, hdot', dotProduct_comm, ← hproj, ← rowProjection_dotProduct, hrows,
      smul_dotProduct, smul_eq_mul, hproj]
    rfl
  have hlab : LinearIndependent ℝ J.label.1 := by
    have : J.label.1 = (fun a ↦ Units.mk0 _ (inv_pos.2 (he a)).ne') • (B * E).row := by
      funext a
      refine dotProduct_eq _ _ fun u ↦ ?_
      rw [hlab', mulVec_mulVec]
      show _ = ((e a)⁻¹ • (B * E) a) ⬝ᵥ u
      rw [smul_dotProduct]
      rfl
    rw [this]
    exact (Matrix.linearIndependent_rows_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 hdet)).units_smul _
  set z := dualRow B (Fin.last n)
  have hz : rowProjection B *ᵥ z = z := rowProjection_mulVec_dualRow hB _
  have hv₀ : rowProjection B *ᵥ F.axis s.1 = F.axis s.1 := h.axis_span s.1
  have hlift : ∀ p, rowProjection B *ᵥ p = p → ρ ⬝ᵥ (Eᵀ *ᵥ p) = F.lift s.1 p ax := fun p hp ↦ by
    rw [hρ, hE' p hp]
  refine h₀.top_add_square rfl hsymm hker hneg hρv hc0 (fun u w ↦ ?_) hJ₁ (fun r u ↦ ?_) hlab
    (z := Eᵀ *ᵥ z) (fun b ↦ ?_) fun hc y hy ↦ ?_
  · exact (dotProduct_restrict (F.formAt τ s.1) u w).symm
  · simp [hC, mulVec_smul, mul_pow]
  · rw [hlab', hE' z hz, mulVec_dualRow hB, Pi.single_eq_of_ne (Fin.castSucc_lt_last b).ne,
      mul_zero]
  · intro d
    set b := pieceClock 1 τ
    have hb : 0 ≤ b ∧ 0 ≤ 1 - b := ⟨(pieceClock_mem 1 τ).1, sub_nonneg.2 (pieceClock_mem 1 τ).2⟩
    have hrz : 0 < F.lift s.1 z ax := by
      rw [hax]
      have := ((h.straightPath_mem 1 s.1).1 a₀).2.1
      rwa [straightPathAxis, pieceClock_one (by norm_num), sub_self, zero_smul, zero_add,
        one_smul] at this
    have hrv : 0 < F.lift s.1 (F.axis s.1) ax := by rw [hax]; exact h.axis_rise s.1 a₀
    have hv : v = (1 - b) • F.axis s.1 + b • z := rfl
    have hρx : ρ ⬝ᵥ (Eᵀ *ᵥ v) = (1 - b) * F.lift s.1 (F.axis s.1) ax + b * F.lift s.1 z ax := by
      rw [hlift v (hcone a₀).1, hv, map_add, map_smul, map_smul]
      rfl
    set d₀ := F.lift s.1 (F.axis s.1) ax • z - F.lift s.1 z ax • F.axis s.1 with hd₀
    have hd₀p : rowProjection B *ᵥ d₀ = d₀ := by
      rw [hd₀, mulVec_sub, mulVec_smul, mulVec_smul, hz, hv₀]
    have hd : d = (1 - b) • (Eᵀ *ᵥ d₀) := by
      rw [← mulVec_smul]
      show (ρ ⬝ᵥ (Eᵀ *ᵥ v)) • (Eᵀ *ᵥ z) - (ρ ⬝ᵥ (Eᵀ *ᵥ z)) • (Eᵀ *ᵥ v) = _
      rw [hρx, hlift z hz, ← mulVec_smul, ← mulVec_smul, ← mulVec_sub, hv, hd₀]
      refine congrArg _ (funext fun r ↦ ?_)
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hy' : y ⬝ᵥ y = (E *ᵥ y) ⬝ᵥ (E *ᵥ y) := by
      rw [← hdot', mulVec_mulVec, hE, one_mulVec]
    rw [hd, smul_dotProduct, dotProduct_smul, hdot _ _ hd₀p, hy', hlift z hz, hρx, hρ,
      smul_eq_mul, smul_eq_mul]
    rw [hρ] at hy
    have key := hclose hc (E *ᵥ y) (by
      rw [show E *ᵥ y = ∑ b, y b • Eᵀ b from funext fun r ↦ by
        simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]]
      simp [map_sum, hEP]) hy
    dsimp only at key
    have hyy : 0 < (E *ᵥ y) ⬝ᵥ (E *ᵥ y) :=
      dotProduct_self_pos fun e' ↦ hy (by rw [e', map_zero]; rfl)
    rcases hb.2.eq_or_lt with h1 | h1
    · rw [← h1, show b = 1 by linarith]
      simp only [zero_mul, zero_add, one_mul]
      positivity
    · have e₁ := mul_lt_mul_of_pos_left key (mul_pos h1 h1)
      have e₂ : ((1 - b) * F.lift s.1 (F.axis s.1) ax * F.lift s.1 z ax) ^ 2 ≤
          (((1 - b) * F.lift s.1 (F.axis s.1) ax + b * F.lift s.1 z ax) * F.lift s.1 z ax) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg hb.1 hrz.le)) hrz.le) 2
      nlinarith [mul_le_mul_of_nonneg_right e₂ hyy.le]

end TangleGeneral.Higher.IsStraightFrame

namespace TangleGeneral.Higher.IsTopFields

variable {k n l : ℕ} {ι : Type*} [Fintype ι]
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {F : TopFields k (n + 1) n l}
  (h : IsTopFields (fun a ↦ topSlopeMatrix (g a)) F)
include h

/-- **The second derivatives allowed for the frames of the fields**, read by their rows without
weights: every one, positive where the product makes the axis close to the last vector of the
framing. -/
theorem mem_boundSet_frame (hone : ∃ a, g a = 1) {ax : Fin (k + (n + 1))}
    (hax : ax = Fin.last (k + n))
    {ℓ : ExtSimplex l → Fin (n + 2) → Fin (k + (n + 1)) → ℝ}
    {t : ExtSimplex l → Fin (k + (n + 2)) → ℝ} {s : ExtSimplex l}
    (hℓ : ∀ a, rowProjection (F.readRows s.1) *ᵥ ℓ s a = F.readRows s.1 a) (ht : t s = 0) {c : ℝ}
    (hclose : 0 < c → IsAxisClose (F.product s.1) (F.axis s.1)
      (F.framing s.1 *ᵥ Pi.single (Fin.last (n + 1)) 1) ax) :
    (s, c) ∈ (F.frame fun a ↦ topSlopeMatrix (g a)).boundSet ax g ℓ t := by
  obtain ⟨a₀, ha₀⟩ := hone
  have hP := h.posDef s.1
  have htimed : ∀ a x (c : Fin (n + 1)),
      (F.readSlopes (fun a ↦ topSlopeMatrix (g a)) s.1 a *ᵥ x) c.succ =
        (g a *ᵥ orthoLift (F.product s.1) x) (Fin.natAdd k c) := fun a x c ↦ by
    conv_lhs => rw [← orthoRead_orthoLift hP x]
    rw [h.readSlopes_apply s.1 a _ (Fin.succ_ne_zero c), topSlopeMatrix_mulVec_succ]
  refine h.isStraightFrame_frame.mem_boundSet_top a₀ (fun x ↦ ?_) (e := fun _ ↦ (1 : ℝ))
    (fun _ ↦ one_pos) (fun a ↦ ?_) (fun a x b hb _ ↦ ?_) fun hc y _ hy ↦ ?_
  · rw [← Fin.succ_last, htimed, ha₀, one_mulVec, hax]
    exact congrArg _ (Fin.ext (by simp))
  · rw [inv_one, one_smul]
    exact hℓ a
  · obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 (show b ≠ 0 from fun e ↦ by simp [e] at hb)
    rw [one_mul, htimed, show (rowDir c.succ : Fin (n + 1 + 1)) = c.castSucc from
      Fin.ext (by simp [Generation.val_rowDir]; omega), Fin.snoc_castSucc]
    refine congrArg (fun v ↦ (g a *ᵥ v) (Fin.natAdd k c)) (funext fun r ↦ ?_)
    rw [ht]
    simp [TopFields.frame]
  · intro z v d
    have hz : (F.frame fun a ↦ topSlopeMatrix (g a)).lift s.1 z =
        F.framing s.1 *ᵥ Pi.single (Fin.last (n + 1)) 1 := by
      show orthoLift (F.product s.1) (dualRow (F.readRows s.1) _) = _
      rw [h.dualRow_readRows, orthoLift_orthoRead hP]
    have hv : (F.frame fun a ↦ topSlopeMatrix (g a)).lift s.1 v = F.axis s.1 :=
      orthoLift_orthoRead hP _
    have hd : ∀ x, x ⬝ᵥ x = (F.frame fun a ↦ topSlopeMatrix (g a)).lift s.1 x ⬝ᵥ
        F.product s.1 *ᵥ (F.frame fun a ↦ topSlopeMatrix (g a)).lift s.1 x := fun x ↦ by
      conv_lhs => rw [← orthoRead_orthoLift hP x, orthoRead_dotProduct hP]
      rfl
    have e := hclose hc _ hy
    rw [hd d, hd y]
    simp only [d, map_sub, map_smul, hz, hv]
    exact e

end TangleGeneral.Higher.IsTopFields

end
