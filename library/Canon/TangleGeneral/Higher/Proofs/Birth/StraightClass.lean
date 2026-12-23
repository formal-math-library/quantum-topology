import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthData
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightAxis
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightMember

/-!
# The data along the axis of straight members

Restricted along an isometric frame of a plane which holds the span of the rows, an aligned
allowed form is one, with the restricted rows and axis, and the axes of the cones go to those of
the cones.  So data with this restriction as Hessian are births of the class.

## Main results

* `TangleGeneral.Higher.IsAlignedBirthForm.restrict`, `IsSlopeForm.restrict`,
  `mem_slopeCone_restrict`: restriction.
* `TangleGeneral.Higher.isPairClass_straightData`: **the births are in the class.**
-/

open Matrix Set CobordismGeneral
open CobordismGeneral.Generation (Coord axisJet axisJet_hessian axisJet_cubic rowDir)
open scoped ContDiff

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {d i : ℕ}

section Restrict

variable {m j : ℕ} {B : Matrix (Fin j) (Fin d) ℝ} {E : Matrix (Fin d) (Fin m) ℝ}

/-- A frame of a plane which holds the span leaves the products of the rows. -/
theorem mul_transpose_restrict (R : Matrix (Fin j) (Fin d) ℝ) (hBE : B * (E * Eᵀ) = B) :
    R * E * (B * E)ᵀ = R * Bᵀ := by
  have h : E * Eᵀ * Bᵀ = Bᵀ := by
    conv_rhs => rw [← hBE]
    simp only [transpose_mul, transpose_transpose]
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E, h]

/-- The frame takes the span of the restricted rows back to that of the rows. -/
theorem mulVec_transpose_restrict (hBE : B * (E * Eᵀ) = B) (c : Fin j → ℝ) :
    E *ᵥ ((B * E)ᵀ *ᵥ c) = Bᵀ *ᵥ c := by
  have h : E * (B * E)ᵀ = Bᵀ := by
    conv_rhs => rw [← hBE]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [mulVec_mulVec, h]

/-- The frame fixes the span. -/
theorem mulVec_transpose_of_span (hBE : B * (E * Eᵀ) = B) {v : Fin d → ℝ}
    (hv : rowProjection B *ᵥ v = v) : E *ᵥ (Eᵀ *ᵥ v) = v := by
  have h : E * Eᵀ * Bᵀ = Bᵀ := by
    conv_rhs => rw [← hBE]
    simp only [transpose_mul, transpose_transpose]
  rw [← hv, rowProjection, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, h]

/-- The values of a form in a frame. -/
theorem dotProduct_restrict (H : Matrix (Fin d) (Fin d) ℝ) (u w : Fin m → ℝ) :
    u ⬝ᵥ (Eᵀ * H * E) *ᵥ w = (E *ᵥ u) ⬝ᵥ H *ᵥ (E *ᵥ w) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Eᵀ, vecMul_transpose]

/-- The projection onto the restricted span. -/
theorem rowProjection_restrict (hBE : B * (E * Eᵀ) = B) :
    rowProjection (B * E) = Eᵀ * rowProjection B * E := by
  rw [rowProjection, rowProjection, mul_transpose_restrict B hBE, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **The restriction of an aligned form is aligned.** -/
theorem IsAlignedBirthForm.restrict {v : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsAlignedBirthForm B v H) (hE : Eᵀ * E = 1) (hBE : B * (E * Eᵀ) = B)
    (hv : rowProjection B *ᵥ v = v) :
    IsAlignedBirthForm (B * E) (Eᵀ *ᵥ v) (Eᵀ * H * E) := by
  have hEv := mulVec_transpose_of_span hBE hv
  have hinj : ∀ {w : Fin m → ℝ}, w ≠ 0 → E *ᵥ w ≠ 0 := fun hw e ↦ hw <| by
    have := congrArg (Eᵀ *ᵥ ·) e
    simpa [mulVec_mulVec, hE] using this
  have hc := mulVec_transpose_restrict (E := E) hBE
  have hdot : ∀ c, ((B * E)ᵀ *ᵥ c) ⬝ᵥ (Eᵀ *ᵥ v) = (Bᵀ *ᵥ c) ⬝ᵥ v := fun c ↦ by
    rw [dotProduct_mulVec, vecMul_transpose, hc]
  refine ⟨by simp [transpose_mul, hH.symm, Matrix.mul_assoc],
    by rw [← mulVec_mulVec, ← mulVec_mulVec, hEv, hH.kernel, mulVec_zero],
    fun c w hw ↦ ?_, fun c hne hv' ↦ ?_, fun w hw hw0 ↦ ?_⟩
  · rw [dotProduct_restrict, hc]
    exact hH.orth c _ (by rwa [mulVec_mulVec])
  · rw [dotProduct_restrict, hc]
    refine hH.neg c (fun e ↦ hinj hne ?_) (by rwa [← hdot])
    rw [hc, e]
  · rw [dotProduct_restrict]
    exact hH.pos _ (by rwa [mulVec_mulVec]) (hinj hw0)

/-- **The restriction of an allowed form is allowed.** -/
theorem IsSlopeForm.restrict {R : Matrix (Fin j) (Fin d) ℝ} {H : Matrix (Fin d) (Fin d) ℝ}
    (h : IsSlopeForm R B H) (hE : Eᵀ * E = 1) :
    IsSlopeForm (R * E) (B * E) (Eᵀ * H * E) := fun u hu hle ↦ by
  rw [dotProduct_restrict] at hle
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine h _ (fun e ↦ hu ?_) hle
  have := congrArg (Eᵀ *ᵥ ·) e
  simpa [mulVec_mulVec, hE] using this

end Restrict

section Cone

variable {m : ℕ} {R B : Matrix (Fin (i + 1)) (Fin d) ℝ} {E : Matrix (Fin d) (Fin m) ℝ}

/-- The dual vector of the restricted rows. -/
theorem dualRow_restrict (hBE : B * (E * Eᵀ) = B) (b : Fin (i + 1)) :
    dualRow (B * E) b = Eᵀ *ᵥ dualRow B b := by
  rw [dualRow, dualRow, mul_transpose_restrict B hBE, transpose_mul, ← mulVec_mulVec]

/-- **Axes of a cone go to those of the restricted cone.** -/
theorem mem_slopeCone_restrict (hBE : B * (E * Eᵀ) = B) {v : Fin d → ℝ} (hv : v ∈ slopeCone R B) :
    Eᵀ *ᵥ v ∈ slopeCone (R * E) (B * E) := by
  have hEv := mulVec_transpose_of_span hBE hv.1
  refine ⟨?_, ?_, ?_⟩
  · rw [rowProjection_restrict hBE, ← mulVec_mulVec, ← mulVec_mulVec, hEv, hv.1]
  · rw [← mulVec_mulVec, hEv]
    exact hv.2.1
  · rw [dualRow_restrict hBE, mulVec_transpose E (dualRow B _), ← dotProduct_mulVec, hEv]
    exact hv.2.2

end Cone

variable {n l : ℕ} {p : Fin (n + 1)} {μ : ℝ → ℝ} {r : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ}
  {T : (Fin (n + 1) → ℝ) →L[ℝ] (Fin d → ℝ)}

variable {k : ℕ} {ι : Type*} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {J : CriticalData (n + 1) (FramedLabel (k + n) n)}

/-- **The births are in the class**: with the form restricted along an isometric frame of a plane
which holds the span as Hessian, labels which project to the restricted rows and a cubic term
rising along the axis. -/
theorem isPairClass_straightData (hJ : ∀ g, (slopeData g J).IsRegular)
    {B : Matrix (Fin (i + 1)) (Fin d) ℝ} {v : Fin d → ℝ} {E : Matrix (Fin d) (Fin (n + 1)) ℝ}
    (hE : Eᵀ * E = 1) (hBE : B * (E * Eᵀ) = B) (hH : IsAlignedBirthForm B v H)
    (hB : IsUnit (B * Bᵀ).det) (hi : i ≤ n) (hv : rowProjection B *ᵥ v = v)
    (hz : 0 < dualRow B (Fin.last i) ⬝ᵥ v) (hJH : (slopeData 1 J).hessianMatrix = Eᵀ * H * E)
    (hc : 0 < J.cubic (Eᵀ *ᵥ v))
    (hlabel : ∀ a : Fin (i + 1), rowProjection (B * E) *ᵥ J.label.1
      (a.castLE (Nat.succ_le_succ hi)) = (B * E) a)
    {R : ι → Matrix (Fin (i + 1)) (Fin d) ℝ}
    (hR : ∀ a u (b : Fin (i + 1)), i + 1 ≤ n + (b : ℕ) →
      ((R a * E) *ᵥ u) b = (slopeData (g a) J).slope u (rowDir b))
    (hS : ∀ a, IsSlopeForm (R a) B H) (hrise : ∀ a, v ∈ slopeCone (R a) B) :
    IsPairClass g i J := by
  have hEv := mulVec_transpose_of_span hBE hv
  refine isPairClass_of_isAlignedBirthForm hJ (hJH ▸ hH.restrict hE hBE hv) ?_ hi
    (by rw [rowProjection_restrict hBE, ← mulVec_mulVec, ← mulVec_mulVec, hEv, hv]) ?_ hc hlabel
    hR (fun a ↦ hJH ▸ (hS a).restrict hE) fun a ↦ mem_slopeCone_restrict hBE (hrise a)
  · rwa [mul_transpose_restrict B hBE]
  · rwa [dualRow_restrict hBE, mulVec_transpose E (dualRow B _), ← dotProduct_mulVec, hEv]

end TangleGeneral.Higher
