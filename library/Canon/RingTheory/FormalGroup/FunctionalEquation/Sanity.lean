import Canon.RingTheory.FormalGroup.FunctionalEquation
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination

noncomputable section

open Finset

namespace FormalGroup.FunctionalEquationSanity

open SkewPowerSeries FormalGroup

section Skew

variable {A : Type*} [Ring A] {σ : A →+* A}

/-- The product of `A_σ[[T]]` is `(Σ aᵢ Tⁱ)(Σ bⱼ Tʲ) = Σ aᵢ σⁱ(bⱼ) Tⁱ⁺ʲ`. -/
theorem coeff_mul (f g : SkewPowerSeries σ) (n : ℕ) :
    (f * g).coeff n = ∑ p ∈ antidiagonal n, f.coeff p.1 * (σ ^ p.1) (g.coeff p.2) := by
  change PowerSeries.coeff n
    ((equivImage σ f : PowerSeries (Module.End ℤ A)) *
      (equivImage σ g : PowerSeries (Module.End ℤ A))) 1 = _
  simp [equivImage, op, PowerSeries.coeff_mul, LinearMap.sum_apply, -RingHom.coe_pow]

/-- `T a = σ(a) T` in `A_σ[[T]]`. -/
theorem T_mul_C (a : A) : (T : SkewPowerSeries σ) * C a = C (σ a) * T := by
  have k₁ : ∀ p : ℕ × ℕ, (T : SkewPowerSeries σ).coeff p.1 *
      (σ ^ p.1) ((C a : SkewPowerSeries σ).coeff p.2) = if (1, 0) = p then σ a else 0 := by
    rintro ⟨_ | _ | i, _ | j⟩ <;> simp [T, C, -RingHom.coe_pow]
  have k₂ : ∀ p : ℕ × ℕ, (C (σ a) : SkewPowerSeries σ).coeff p.1 *
      (σ ^ p.1) ((T : SkewPowerSeries σ).coeff p.2) = if (0, 1) = p then σ a else 0 := by
    rintro ⟨_ | i, _ | _ | j⟩ <;> simp [T, C, -RingHom.coe_pow]
  ext n
  simp only [coeff_mul, k₁, k₂, Finset.sum_ite_eq, mem_antidiagonal]

/-- For `σ = id`, `A_σ[[T]]` is the ordinary power series ring `A[[T]]`. -/
theorem mk_mul_of_id (f g : SkewPowerSeries (RingHom.id A)) :
    PowerSeries.mk (f * g).coeff = PowerSeries.mk f.coeff * PowerSeries.mk g.coeff := by
  have hid : ∀ (k : ℕ) (x : A), ((RingHom.id A) ^ k) x = x := fun k x => by
    rw [← RingHom.one_def, one_pow]; rfl
  ext n
  simp only [PowerSeries.coeff_mk, coeff_mul, PowerSeries.coeff_mul, hid]

end Skew

section Honda

variable {K : Type*} [Field K] {σ : K →+* K}

/-- `u(T) · Σ bₙ Tⁿ = π` in `K_σ[[T]]`: `hondaCoeff u` are the coefficients of `u(T)⁻¹ π`. -/
theorem mul_hondaCoeff (u : SkewPowerSeries σ) (h : u.coeff 0 ≠ 0) :
    u * ⟨hondaCoeff u⟩ = C (u.coeff 0) := by
  ext n
  rw [coeff_mul]
  rcases n with _ | n
  · simp [hondaCoeff, C]
  · have hb : hondaCoeff u (n + 1) = -(u.coeff 0)⁻¹ *
        ∑ i ∈ range (n + 1), u.coeff (i + 1) * (σ ^ (i + 1)) (hondaCoeff u (n - i)) := by
      rw [hondaCoeff]
    have hC : (C (u.coeff 0) : SkewPowerSeries σ).coeff (n + 1) = 0 := by simp [C]
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hC]
    dsimp only
    rw [hb, pow_zero, RingHom.coe_one, id_eq]
    simp only [Nat.succ_eq_add_one]
    linear_combination (-(∑ i ∈ range (n + 1), u.coeff (i + 1) * (σ ^ (i + 1))
      (hondaCoeff u (n - i)))) * mul_inv_cancel₀ h

/-- `u(T) = 2 - T` over `ℚ` with `σ = id`. -/
def twoSubT : SkewPowerSeries (RingHom.id ℚ) :=
  ⟨fun n => if n = 0 then 2 else if n = 1 then -1 else 0⟩

/-- For `u(T) = 2 - T` and `q = 2`, `f(X) = Σ 2⁻ⁿ X^{2ⁿ}` (`f(X) = X + 2⁻¹ f(X²)`): the
coefficients of `X²`, `X³`, `X⁸` are `1/2`, `0`, `1/8`. -/
theorem hondaLog_twoSubT : PowerSeries.coeff 2 (hondaLog twoSubT 2) = 1 / 2 ∧
    PowerSeries.coeff 3 (hondaLog twoSubT 2) = 0 ∧
    PowerSeries.coeff 8 (hondaLog twoSubT 2) = 1 / 8 := by
  have hid : ∀ (k : ℕ) (x : ℚ), ((RingHom.id ℚ) ^ k) x = x := fun k x => by
    rw [← RingHom.one_def, one_pow]; rfl
  have c0 : twoSubT.coeff 0 = 2 := rfl
  have c1 : twoSubT.coeff 1 = -1 := rfl
  have c2 : twoSubT.coeff 2 = 0 := rfl
  have c3 : twoSubT.coeff 3 = 0 := rfl
  have b0 : hondaCoeff twoSubT 0 = 1 := by rw [hondaCoeff]
  have b1 : hondaCoeff twoSubT 1 = 1 / 2 := by
    rw [hondaCoeff]; norm_num [Finset.sum_range_succ, c0, c1, hid, b0]
  have b2 : hondaCoeff twoSubT 2 = 1 / 4 := by
    rw [hondaCoeff]; norm_num [Finset.sum_range_succ, c0, c1, c2, hid, b0, b1]
  have b3 : hondaCoeff twoSubT 3 = 1 / 8 := by
    rw [hondaCoeff]; norm_num [Finset.sum_range_succ, c0, c1, c2, c3, hid, b0, b1, b2]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [hondaLog, Finset.sum_range_succ, b0, b1, b2, b3]

/-- For `u(T) = π` (constant), `u⁻¹π = 1` and Honda's logarithm is `f(X) = X`. -/
theorem hondaLog_C (π : K) (q : ℕ) : hondaLog (C π : SkewPowerSeries σ) q = PowerSeries.X := by
  have hb : ∀ n, hondaCoeff (C π : SkewPowerSeries σ) n = if n = 0 then 1 else 0 := by
    rintro (_ | n) <;> simp [hondaCoeff, C]
  ext m
  rw [hondaLog, PowerSeries.coeff_mk, PowerSeries.coeff_X, Finset.sum_eq_single 0]
  · rcases eq_or_ne m 1 with rfl | hm
    · simp [hb]
    · simp [hm, Ne.symm hm]
  · intro n _ hn
    simp [hb, hn]
  · simp

/-- For `u(T) = π`, the additive law `𝔾ₐ` is the formal group law obtained by Honda's method. -/
theorem isHonda_C_Ga (π : K) (q : ℕ) : IsHonda (C π : SkewPowerSeries σ) q 𝔾ₐ := by
  unfold IsHonda
  rw [hondaLog_C, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero
      (𝔾ₐ : FormalGroup K).zero_constantCoeff),
    PowerSeries.subst_X (PowerSeries.HasSubst.X 0), PowerSeries.subst_X (PowerSeries.HasSubst.X 1)]
  simp

/-- For `u(T) = π`, the multiplicative law `𝔾ₘ` is not obtained by Honda's method. -/
theorem not_isHonda_C_Gm (π : ℚ) (q : ℕ) :
    ¬ IsHonda (C π : SkewPowerSeries (RingHom.id ℚ)) q 𝔾ₘ := by
  unfold IsHonda
  rw [hondaLog_C, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero
      (𝔾ₘ : FormalGroup ℚ).zero_constantCoeff),
    PowerSeries.subst_X (PowerSeries.HasSubst.X 0), PowerSeries.subst_X (PowerSeries.HasSubst.X 1),
    𝔾ₘ_toPowerSeries]
  intro h
  have hX : ∀ i : Fin 2, (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ) ≠ 0 := fun i hi => by
    simpa [MvPowerSeries.coeff_index_single_X] using
      congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) hi
  exact mul_ne_zero (hX 0) (hX 1) (by linear_combination h)

end Honda

section Dirichlet

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `n · [Xⁿ] f_L = a(n)` for `n ≥ 1`. -/
theorem natCast_smul_coeff_powerSeries (a : ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    (n : ℚ) • PowerSeries.coeff n (LSeries.powerSeries a) = a n := by
  rw [LSeries.powerSeries, PowerSeries.coeff_mk, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

/-- `f_L` has no constant term, whatever `a 0` is. -/
theorem coeff_zero_powerSeries (a : ℕ → R) : PowerSeries.coeff 0 (LSeries.powerSeries a) = 0 := by
  simp [LSeries.powerSeries]

/-- For `L(s) = Σ (-1)ⁿ⁺¹ n⁻ˢ = (1 - 2¹⁻ˢ) ζ(s)`, `f_L(X) = log (1 + X)`, the logarithm of `𝔾ₘ`. -/
theorem powerSeries_eq_log :
    LSeries.powerSeries (fun n => algebraMap ℚ R ((-1) ^ (n + 1))) = PowerSeries.log R := by
  ext n
  rw [LSeries.powerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_log]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [if_neg hn, Algebra.smul_def, ← map_mul, div_eq_inv_mul]

end Dirichlet

section Elliptic

variable {R : Type*} [CommRing R]

/-- The formal group law of the cuspidal cubic `y² = x³` is `𝔾ₐ` (`w(z) = z³`). -/
theorem isFormalGroupLaw_cusp : (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve R).IsFormalGroupLaw 𝔾ₐ := by
  have hs : ∀ a : MvPowerSeries (Fin 2) R, MvPowerSeries.constantCoeff a = 0 →
      (PowerSeries.X ^ 3 : PowerSeries R).subst a = a ^ 3 := fun a h0 => by
    rw [PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero h0),
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero h0)]
  refine ⟨PowerSeries.X ^ 3, by simp, by simp, ?_⟩
  rw [hs (MvPowerSeries.X 0) (by simp), hs (MvPowerSeries.X 1) (by simp),
    hs _ (𝔾ₐ : FormalGroup R).zero_constantCoeff, Matrix.det_fin_three]
  simp
  ring

/-- The formal group law of the nodal cubic `y² - xy = x³` is `𝔾ₘ` (`w(z) = z³/(1 + z)`). -/
theorem isFormalGroupLaw_nodal :
    (⟨-1, 0, 0, 0, 0⟩ : WeierstrassCurve R).IsFormalGroupLaw 𝔾ₘ := by
  obtain ⟨I, hI⟩ : ∃ I : PowerSeries R, I * (1 + PowerSeries.X) = -1 := by
    refine ⟨PowerSeries.invUnitsSub (-1), ?_⟩
    have h := PowerSeries.invUnitsSub_mul_sub (-1 : Rˣ)
    rw [Units.val_neg, Units.val_one, map_neg, map_one] at h
    linear_combination -h
  have hw : ∀ a : MvPowerSeries (Fin 2) R, MvPowerSeries.constantCoeff a = 0 →
      (-(PowerSeries.X ^ 3 * I)).subst a * (1 + a) = a ^ 3 := fun a h0 => by
    have hs := PowerSeries.HasSubst.of_constantCoeff_zero (S := R) h0
    have h := congrArg (PowerSeries.substAlgHom (R := R) hs) hI
    simp only [map_mul, map_add, map_one, map_neg, PowerSeries.substAlgHom_X] at h
    rw [← PowerSeries.coe_substAlgHom hs]
    simp only [map_neg, map_mul, map_pow, PowerSeries.substAlgHom_X]
    linear_combination (-a ^ 3) * h
  refine ⟨-(PowerSeries.X ^ 3 * I), by simp, ?_, ?_⟩
  · simp only [neg_smul, one_smul, zero_smul]
    linear_combination (-PowerSeries.X ^ 3) * hI
  · have h₁ := hw (MvPowerSeries.X 0) (by simp)
    have h₂ := hw (MvPowerSeries.X 1) (by simp)
    have h₃ := hw _ (𝔾ₘ : FormalGroup R).zero_constantCoeff
    generalize (-(PowerSeries.X ^ 3 * I)).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) = w₁
      at h₁ ⊢
    generalize (-(PowerSeries.X ^ 3 * I)).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = w₂
      at h₂ ⊢
    generalize (-(PowerSeries.X ^ 3 * I)).subst (𝔾ₘ : FormalGroup R).toPowerSeries = w₃ at h₃ ⊢
    simp only [𝔾ₘ_toPowerSeries] at h₃ ⊢
    have hu : IsUnit ((1 + MvPowerSeries.X 0) * (1 + MvPowerSeries.X 1) :
        MvPowerSeries (Fin 2) R) := MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp)
    rw [← hu.mul_left_eq_zero, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, neg_smul, one_smul, zero_smul, sub_zero]
    generalize (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) = a at h₁ h₃ ⊢
    generalize (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = b at h₂ h₃ ⊢
    linear_combination (a - b) * h₃ + (1 + a) * (a + b + a * b + a * (1 + (a + b + a * b))) * h₂ -
      (1 + b) * (a + b + a * b + b * (1 + (a + b + a * b))) * h₁

end Elliptic

end FormalGroup.FunctionalEquationSanity
