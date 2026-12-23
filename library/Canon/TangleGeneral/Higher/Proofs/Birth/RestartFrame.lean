import Canon.TangleGeneral.Higher.Proofs.Birth.DualFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.SlopeRestrict

/-!
# The frame of a straight move from weighted rows

A model whose rows carry factors, allowed by slopes which are divided by them, is an allowed
aligned form for the rows and slopes without the factors.  So from it starts a straight move to
the model of these rows at the scale of the unrestricted slopes, which the restricted ones allow
too.  It takes a zoomed straight member to the start of a move of framings.

## Main definitions

* `TangleGeneral.Higher.DualFields.restartFrame F σ e`: **the frame.**
* `TangleGeneral.Higher.DualFields.restrictedSlopes`: its slopes.

## Main results

* `TangleGeneral.Higher.IsDualFields.isStraightFrame_restartFrame`: **it is one of straight moves.**
-/

open Matrix Set HigherBord
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Factors

variable {d j : ℕ} {B R : Matrix (Fin j) (Fin d) ℝ} {e : Fin j → ℝ} (he : ∀ b, 0 < e b)
include he

/-- Factors of the rows cancel against divisors of the slopes. -/
theorem factor_mulVec_dotProduct (x : Fin d → ℝ) :
    (diagonal e⁻¹ * R) *ᵥ x ⬝ᵥ (diagonal e * B) *ᵥ x = R *ᵥ x ⬝ᵥ B *ᵥ x := by
  simp only [← mulVec_mulVec, dotProduct, mulVec_diagonal, Pi.inv_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have := (he b).ne'
  field_simp

/-- Slopes allowing a form with factors allow it without them. -/
theorem IsSlopeForm.of_factors {H : Matrix (Fin d) (Fin d) ℝ}
    (h : IsSlopeForm (diagonal e⁻¹ * R) (diagonal e * B) H) : IsSlopeForm R B H :=
  fun u hu hle ↦ (h u hu hle).trans_eq (factor_mulVec_dotProduct he u)

/-- Positive pairings stay positive with factors. -/
theorem PairsPositively.with_factors (h : PairsPositively R B) :
    PairsPositively (diagonal e⁻¹ * R) (diagonal e * B) := fun c hc ↦ by
  have hne : diagonal e *ᵥ c ≠ 0 := fun h0 ↦ hc <| funext fun b ↦ by
    simpa [mulVec_diagonal, (he b).ne'] using congrFun h0 b
  refine lt_of_lt_of_eq (h _ hne) ?_
  simp only [← mulVec_mulVec, transpose_mul, diagonal_transpose]
  simpa only [← mulVec_mulVec] using
    (factor_mulVec_dotProduct (R := R) (B := B) he (Bᵀ *ᵥ (diagonal e *ᵥ c))).symm

/-- The factors keep independence. -/
theorem isUnit_det_factors (hB : IsUnit (B * Bᵀ).det) :
    IsUnit (diagonal e * B * (diagonal e * B)ᵀ).det := by
  rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc B, det_mul, det_mul]
  have hd : IsUnit (diagonal e).det := by
    rw [det_diagonal]
    exact (Finset.prod_pos fun b _ ↦ he b).ne'.isUnit
  exact hd.mul (hB.mul hd)

/-- They keep the span. -/
theorem rowProjection_factors (hB : IsUnit (B * Bᵀ).det) {v : Fin d → ℝ}
    (hv : rowProjection B *ᵥ v = v) : rowProjection (diagonal e * B) *ᵥ v = v := by
  have e₁ : (diagonal e * B)ᵀ *ᵥ (fun b ↦ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ v)) b / e b) = v := by
    rw [transpose_mul, diagonal_transpose, ← mulVec_mulVec]
    conv_rhs => rw [← hv, rowProjection, ← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg (Bᵀ *ᵥ ·) (funext fun b ↦ by
      rw [mulVec_diagonal, mul_div_cancel₀ _ (he b).ne'])
  rw [← e₁, rowProjection_mulVec_transpose (isUnit_det_factors he hB)]

/-- An aligned form with factors is one without them. -/
theorem IsAlignedBirthForm.of_factors {v : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ}
    (h : IsAlignedBirthForm (diagonal e * B) v H) : IsAlignedBirthForm B v H := by
  have hker : ∀ w, B *ᵥ w = 0 → (diagonal e * B) *ᵥ w = 0 := fun w hw ↦ by
    rw [← mulVec_mulVec, hw, mulVec_zero]
  have hc : ∀ c, Bᵀ *ᵥ c = (diagonal e * B)ᵀ *ᵥ fun b ↦ c b / e b := fun c ↦ by
    rw [transpose_mul, diagonal_transpose, ← mulVec_mulVec]
    exact congrArg (Bᵀ *ᵥ ·) (funext fun b ↦ by
      rw [mulVec_diagonal, mul_div_cancel₀ _ (he b).ne'])
  exact ⟨h.symm, h.kernel, fun c w hw ↦ by rw [hc]; exact h.orth _ w (hker w hw),
    fun c h₁ h₂ ↦ by rw [hc] at h₁ h₂ ⊢; exact h.neg _ h₁ h₂,
    fun w hw ↦ h.pos w (hker w hw)⟩

end Factors

variable {k n i l : ℕ}

namespace DualFields

variable (F : DualFields k n i l)

/-- **The frame**: from the model with factors at the scale `σ` to that of the fields. -/
def restartFrame (σ : (Fin (l + 1) → ℝ) → ℝ) (e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ) :
    StraightFrame k n i l :=
  { F.frame with
    form := fun u ↦ F.factor u •
      birthModelForm (σ u) (diagonal (e u) * F.readRows u) (dualRow (F.readRows u) (Fin.last i))
    weight := F.factor }

/-- The slopes in the coordinates, restricted by projections. -/
def restrictedSlopes {ι : Type*} (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ)
    (P : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (u : Fin (l + 1) → ℝ) (a : ι) : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  R₀ a * P u * orthoBasis (F.splitForm u)

end DualFields

namespace IsDualFields

variable {ι : Type*} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : DualFields k n i l} (h : IsDualFields R₀ F)
  {σ : (Fin (l + 1) → ℝ) → ℝ} {e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ}
  {P : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  (hP : ∀ u, P u * P u = P u) (horth : ∀ u, (P u)ᵀ * F.splitForm u = F.splitForm u * P u)
  (hrows : ∀ u, F.rows u * P u = F.rows u)
include h hP horth hrows

/-- **Restricted slopes pair with the rows as the slopes do and allow their scale.** -/
theorem restrictedSlopes_spec (u : Fin (l + 1) → ℝ) :
    (∀ a, PairsPositively (F.restrictedSlopes R₀ P u a) (F.readRows u)) ∧
      slopeScale (F.readSlopes R₀ u) (F.readRows u) ≤
        slopeScale (F.restrictedSlopes R₀ P u) (F.readRows u) := by
  have hG := h.posDef_splitForm u
  have hsG : (F.splitForm u)ᵀ = F.splitForm u := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hG.1.eq
  set O := orthoBasis (F.splitForm u)
  set G := F.splitForm u
  have hO : O * (Oᵀ * G) = 1 := mul_eq_one_comm.1 (transpose_orthoBasis_mul_mul hG)
  set Q := Oᵀ * G * P u * O with hQ
  have hOQ : O * Q = P u * O := by
    simp only [hQ, ← Matrix.mul_assoc, Matrix.mul_assoc O Oᵀ G, hO, Matrix.one_mul]
  have hsymm : Qᵀ = Q := by
    simp only [hQ, transpose_mul, transpose_transpose, hsG, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P u)ᵀ, horth u, Matrix.mul_assoc]
  have hidem : Q * Q = Q := by
    conv_lhs => rw [hQ, Matrix.mul_assoc (Oᵀ * G * P u), hOQ, ← Matrix.mul_assoc,
      Matrix.mul_assoc (Oᵀ * G), hP]
  have hfix : Q * (F.readRows u)ᵀ = (F.readRows u)ᵀ := by
    have e₁ : F.readRows u * Q = F.readRows u := by
      rw [DualFields.readRows, Matrix.mul_assoc, hOQ, ← Matrix.mul_assoc, hrows]
    simpa only [transpose_mul, hsymm] using congrArg transpose e₁
  have hR : F.restrictedSlopes R₀ P u = fun a ↦ F.readSlopes R₀ u a * Q := funext fun a ↦ by
    rw [DualFields.restrictedSlopes, DualFields.readSlopes, Matrix.mul_assoc, Matrix.mul_assoc,
      hOQ]
  refine ⟨fun a c hc ↦ ?_, hR ▸ slopeScale_le_slopeScale_mul _ hsymm hidem hfix⟩
  rw [hR]
  simpa only [Matrix.mul_assoc, hfix] using h.pairsPositively u a c hc

/-- **The frame is one of straight moves**, for the restricted slopes: the scale at the start is
small for them divided by the factors. -/
theorem isStraightFrame_restartFrame (hσ : ContDiff ℝ ∞ σ) (hσ₀ : ∀ u, 0 < σ u)
    (he : ∀ b, ContDiff ℝ ∞ fun u ↦ e u b) (he₀ : ∀ u b, 0 < e u b)
    (hsmall : ∀ u, σ u ≤ slopeScale (fun a ↦ diagonal (e u)⁻¹ * F.restrictedSlopes R₀ P u a)
      (diagonal (e u) * F.readRows u)) :
    IsStraightFrame (F.restrictedSlopes R₀ P) (F.restartFrame σ e) :=
  let H := h.isStraightFrame_frame
  have hv : ∀ u, rowProjection (F.readRows u) *ᵥ dualRow (F.readRows u) (Fin.last i) =
      dualRow (F.readRows u) (Fin.last i) := fun u ↦
    rowProjection_mulVec_dualRow (h.isUnit_det u) _
  have hv0 : ∀ u, dualRow (F.readRows u) (Fin.last i) ≠ 0 := fun u e0 ↦ by
    simpa [e0] using congrFun (mulVec_dualRow (h.isUnit_det u) (Fin.last i)) (Fin.last i)
  have hpair := fun u ↦ (h.restrictedSlopes_spec hP horth hrows u).1
  { H with
    contDiff_form := fun a b ↦ contDiff_iff_contDiffAt.2 fun u ↦ by
      have hB : ∀ a b, ContDiffAt ℝ ∞ (fun u ↦ (diagonal (e u) * F.readRows u) a b) u := fun a b ↦ by
        simp only [diagonal_mul]
        exact (he a).contDiffAt.mul (h.contDiff_readRows a b).contDiffAt
      have hm : ContDiffAt ℝ ∞ (fun u ↦ birthModelForm (σ u) (diagonal (e u) * F.readRows u)
          (dualRow (F.readRows u) (Fin.last i)) a b) u :=
        contDiffAt_birthModelForm (ε := σ) (B := fun u ↦ diagonal (e u) * F.readRows u)
          (v := fun u ↦ dualRow (F.readRows u) (Fin.last i)) hσ.contDiffAt hB
          (fun a ↦ (h.contDiff_axis a).contDiffAt) (isUnit_det_factors (he₀ u) (h.isUnit_det u))
          (rowProjection_factors (he₀ u) (h.isUnit_det u) (hv u)) (hv0 u) a b
      exact h.contDiff_factor.contDiffAt.mul hm
    contDiff_weight := h.contDiff_factor
    axis_rise := fun u a ↦ ((hpair u a).dualRow_mem_slopeCone).2.1
    isAligned := fun u ↦ ((isAlignedBirthForm_birthModelForm (hσ₀ u)
      (isUnit_det_factors (he₀ u) (h.isUnit_det u))
      (rowProjection_factors (he₀ u) (h.isUnit_det u) (hv u)) (hv0 u)).smul
        (h.factor_pos u)).of_factors (he₀ u)
    isSlopeForm := fun u a ↦ ((isSlopeForm_birthModelForm
      (fun a ↦ (hpair u a).with_factors (he₀ u)) a (hσ₀ u) (hsmall u)
        (dualRow (F.readRows u) (Fin.last i))).smul (h.factor_pos u)).of_factors (he₀ u)
    scale_le := fun u ↦ (h.scale_le u).trans (h.restrictedSlopes_spec hP horth hrows u).2
    weight_pos := h.factor_pos }

end IsDualFields

end TangleGeneral.Higher

end
