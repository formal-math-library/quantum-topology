/-
Tests for `Canon.Published3.HigherTeichmuller.VeroneseFlag`.
-/
import Canon.Published3.HigherTeichmuller.VeroneseFlag
import Canon.FockGoncharov.HigherTeichmuller.PrincipalHom.Sanity
import Canon.Lemmas.FurtherTheory.PrincipalRigidity
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.Pascal

namespace Published3.HigherTeichmuller.Sanity

open scoped LinearAlgebra.Projectivization
open Matrix FockGoncharov GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- The line of the first column of `g` goes to the flag of the principal image of `g`. -/
theorem veroneseFlag_of_col (g : GL (Fin 2) ℝ) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (h : ∀ i, g i 0 = v i) :
    veroneseFlag m (Projectivization.mk ℝ v hv) = (principalHom m g : RealFlag m) := by
  rw [veroneseFlag, Projectivization.lift_mk, QuotientGroup.eq, ← map_inv, ← map_mul]
  refine isUpperTriangular_principalHom _ ?_
  set c := (lineFrame ⟨v, hv⟩)⁻¹ * g
  have hc : lineFrame ⟨v, hv⟩ * c = g := mul_inv_cancel_left _ _
  have h0 : v 0 * c 0 0 - v 1 * c 1 0 = v 0 := by
    have := congrArg (fun x : GL (Fin 2) ℝ => x 0 0) hc
    simp only [h, GeneralLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two] at this
    simpa [lineFrame, sub_eq_add_neg] using this
  have h1 : v 1 * c 0 0 + v 0 * c 1 0 = v 1 := by
    have := congrArg (fun x : GL (Fin 2) ℝ => x 1 0) hc
    simp only [h, GeneralLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two] at this
    simpa [lineFrame] using this
  have h2 : (v 0 * v 0 + v 1 * v 1) * c 1 0 = 0 := by linear_combination v 0 * h1 - v 1 * h0
  refine (mul_eq_zero.1 h2).resolve_left fun h3 => hv ?_
  have h4 : v 0 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
  have h5 : v 1 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
  funext i
  fin_cases i
  exacts [h4, h5]

/-- The Veronese map is equivariant for the principal homomorphism. -/
theorem veroneseFlag_mulVec (g : GL (Fin 2) ℝ) {v w : Fin 2 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : w = (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) :
    veroneseFlag m (Projectivization.mk ℝ w hw) =
      principalHom m g • veroneseFlag m (Projectivization.mk ℝ v hv) := by
  have hcol : ∀ i, lineFrame ⟨v, hv⟩ i 0 = v i := fun i => by fin_cases i <;> rfl
  rw [veroneseFlag_of_col (lineFrame ⟨v, hv⟩) hv hcol,
    veroneseFlag_of_col (g * lineFrame ⟨v, hv⟩) hw fun i => ?_, map_mul]
  · rfl
  · rw [GeneralLinearGroup.coe_mul, mul_apply, h, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [hcol]

/-- The point `(1 : 0)` goes to the standard flag and `(0 : 1)` to the opposite flag. -/
theorem veroneseFlag_zero_one (h₀ : ![(1 : ℝ), 0] ≠ 0) (h₁ : ![(0 : ℝ), 1] ≠ 0) :
    veroneseFlag m (Projectivization.mk ℝ ![1, 0] h₀) = plusFlag m ∧
      veroneseFlag m (Projectivization.mk ℝ ![0, 1] h₁) = minusFlag m := by
  constructor
  · rw [veroneseFlag_of_col 1 h₀ fun i => by fin_cases i <;> simp, map_one]
    rfl
  · rw [veroneseFlag_of_col (GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)) h₁
      fun i => by fin_cases i <;> rfl, principalHom_swap _ rfl, minusFlag_eq]

/-- The flag of the line of `v` has a frame whose first vector consists of the coefficients of
`(v₀ X₀ + v₁ X₁)^(m-1)`: the first member of the flag is the point of the Veronese curve. -/
theorem exists_frame_veroneseFlag (n : ℕ) (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    ∃ A : GL (Fin (n + 2)) ℝ,
      (A : RealFlag (n + 2)) = veroneseFlag (n + 2) (Projectivization.mk ℝ v hv) ∧
      ∀ i, A i 0 = ((n + 1).choose i : ℝ) * v 0 ^ (n + 1 - (i : ℕ)) * v 1 ^ (i : ℕ) :=
  ⟨principalHom (n + 2) (lineFrame ⟨v, hv⟩), rfl, fun i =>
    FurtherTheory.principalHom_column_zero (lineFrame ⟨v, hv⟩) i⟩

/-- For `m = 2` the flag is the line itself: it has the given vector in a frame. -/
theorem veroneseFlag_two (g : GL (Fin 2) ℝ) {v : Fin 2 → ℝ} (hv : v ≠ 0) (h : ∀ i, g i 0 = v i) :
    veroneseFlag 2 (Projectivization.mk ℝ v hv) = (g : RealFlag 2) := by
  rw [veroneseFlag_of_col g hv h, PrincipalHomSanity.principalHom_two]

/-- Different points have opposite flags. -/
theorem exists_smul_veroneseFlag (x y : ℙ ℝ (Fin 2 → ℝ)) (h : x ≠ y) :
    ∃ g : GL (Fin m) ℝ, g • veroneseFlag m x = plusFlag m ∧ g • veroneseFlag m y = minusFlag m := by
  induction x with | h v hv => ?_
  induction y with | h w hw => ?_
  have hdet : (!![v 0, w 0; v 1, w 1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := fun h0 => h <| by
    rw [det_fin_two_of] at h0
    rw [Projectivization.mk_eq_mk_iff']
    by_cases h1 : w 0 = 0
    · have h2 : w 1 ≠ 0 := fun h2 => hw (by funext i; fin_cases i; exacts [h1, h2])
      have h3 : v 0 = 0 := by simpa [h1, h2] using h0
      refine ⟨v 1 / w 1, ?_⟩
      funext i
      fin_cases i
      · simp [h1, h3]
      · simp [h2]
    · refine ⟨v 0 / w 0, ?_⟩
      funext i
      fin_cases i
      · simp [h1]
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
        field_simp
        linarith
  let A : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero _ hdet
  have h₀ : ![(1 : ℝ), 0] ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have h₁ : ![(0 : ℝ), 1] ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  refine ⟨(principalHom m A)⁻¹, ?_, ?_⟩
  · rw [veroneseFlag_mulVec A h₀ hv (by
      funext i
      fin_cases i <;> simp [A]), inv_smul_smul, (veroneseFlag_zero_one h₀ h₁).1]
  · rw [veroneseFlag_mulVec A h₁ hw (by
      funext i
      fin_cases i <;> simp [A]), inv_smul_smul, (veroneseFlag_zero_one h₀ h₁).2]

/-- The flags of the points `∞`, `0` and `t > 0` of the projective line form a positive triple. -/
theorem isPositiveTuple_veroneseFlag (t : ℝ) (ht : 0 < t) (h₀ : ![(1 : ℝ), 0] ≠ 0)
    (h₁ : ![(0 : ℝ), 1] ≠ 0) (h₂ : ![t, 1] ≠ 0) :
    IsPositiveTuple ![veroneseFlag m (Projectivization.mk ℝ ![1, 0] h₀),
      veroneseFlag m (Projectivization.mk ℝ ![0, 1] h₁),
      veroneseFlag m (Projectivization.mk ℝ ![t, 1] h₂)] := by
  let U : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![1, t; 0, 1] (by simp)
  have hU : IsTotallyPositiveUnipotent (principalHom m U) :=
    ⟨fun i => by
      rw [principalHom_apply_of_upper U rfl]
      simp [U], PrincipalHomSanity.principalHom_unipotent_positive m ht U rfl⟩
  refine ⟨1, fun _ => principalHom m U, fun _ => hU, fun k => ?_⟩
  rw [one_smul]
  fin_cases k
  · exact (veroneseFlag_zero_one h₀ h₁).1
  · exact (veroneseFlag_zero_one h₀ h₁).2.trans (one_smul _ _).symm
  · have h := veroneseFlag_mulVec (m := m) U h₁ h₂ (by
      funext i
      fin_cases i <;> simp [U])
    rw [(veroneseFlag_zero_one h₀ h₁).2] at h
    simpa using h

end Published3.HigherTeichmuller.Sanity
