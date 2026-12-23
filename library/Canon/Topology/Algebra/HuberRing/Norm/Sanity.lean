import Canon.Topology.Algebra.HuberRing.Norm
import Mathlib.NumberTheory.Padics.PadicIntegers

noncomputable section

namespace TateNormSanity

section General

variable {A : Type*} [CommRing A]

/-- Degenerate case: the norm of `0` is `0` (every `n ∈ ℤ` qualifies, and `inf 2ⁿ = 0`).
Catalogue: nt-con-norm-on-a-complete-tate-ring. -/
theorem tateNorm_zero (A₀ : Subring A) (g : Aˣ) : A₀.tateNorm g 0 = 0 := by
  unfold Subring.tateNorm
  have hset : {n : ℤ | ((g ^ n : Aˣ) : A) * 0 ∈ A₀} = Set.univ := by
    ext n
    simp [A₀.zero_mem]
  rw [hset, Set.image_univ]
  have hnn : ∀ x ∈ Set.range (fun n : ℤ => (2 : ℝ) ^ n), 0 ≤ x := by
    rintro _ ⟨n, rfl⟩
    exact (zpow_pos two_pos n).le
  refine le_antisymm (le_of_not_gt fun h => ?_) (Real.sInf_nonneg hnn)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h (by norm_num : (1 / 2 : ℝ) < 1)
  have hle := csInf_le (s := Set.range (fun n : ℤ => (2 : ℝ) ^ n)) (a := 2 ^ (-(k : ℤ)))
    ⟨0, hnn⟩ ⟨-(k : ℤ), rfl⟩
  rw [zpow_neg, zpow_natCast] at hle
  rw [one_div, inv_pow] at hk
  linarith

end General

section Padic

variable (p : ℕ) [hp : Fact p.Prime]

/-- The pseudo-uniformizer `p` of `ℚ_p`, as a unit. -/
def unitP : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (by exact_mod_cast hp.out.ne_zero)

/-- `pⁿ a ∈ ℤ_p` iff `‖a‖ ≤ pⁿ`. -/
theorem zpow_mul_mem_iff (n : ℤ) (a : ℚ_[p]) :
    ((unitP p ^ n : ℚ_[p]ˣ) : ℚ_[p]) * a ∈ PadicInt.subring p ↔ ‖a‖ ≤ (p : ℝ) ^ n := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ n := zpow_pos (by exact_mod_cast hp.out.pos) n
  rw [PadicInt.mem_subring_iff, Units.val_zpow_eq_zpow_val, norm_mul, unitP, Units.val_mk0,
    Padic.norm_p_zpow, zpow_neg, inv_mul_le_iff₀ hp0, mul_one]

/-- Helper (no `tateNorm`): `inf {2ⁿ | n ∈ ℤ, n ≥ k} = 2ᵏ`. -/
theorem sInf_two_zpow_Ici (k : ℤ) : sInf ((fun n : ℤ => (2 : ℝ) ^ n) '' Set.Ici k) = 2 ^ k := by
  refine IsLeast.csInf_eq ⟨⟨k, Set.mem_Ici.2 le_rfl, rfl⟩, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  exact zpow_le_zpow_right₀ (by norm_num) hn

/-- Helper (no `tateNorm`): if `‖a‖ = pᵏ` then `{n ∈ ℤ | pⁿ a ∈ ℤ_p} = [k, ∞)`. -/
theorem setOf_zpow_mul_mem_eq_Ici (a : ℚ_[p]) (k : ℤ) (ha : ‖a‖ = (p : ℝ) ^ k) :
    {n : ℤ | ((unitP p ^ n : ℚ_[p]ˣ) : ℚ_[p]) * a ∈ PadicInt.subring p} = Set.Ici k := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  ext n
  rw [Set.mem_ofPred_eq, zpow_mul_mem_iff, ha, zpow_le_zpow_iff_right₀ hp1, Set.mem_Ici]

/-- On `ℚ_p` with `A₀ = ℤ_p` and `g = p`, `|g| = 1/2`.
Catalogue: nt-con-norm-on-a-complete-tate-ring. -/
theorem tateNorm_p : (PadicInt.subring p).tateNorm (unitP p) (p : ℚ_[p]) = 1 / 2 := by
  unfold Subring.tateNorm
  rw [setOf_zpow_mul_mem_eq_Ici p _ (-1) (by rw [Padic.norm_p, zpow_neg_one]),
    sInf_two_zpow_Ici]
  norm_num

/-- On `ℚ_p` with `A₀ = ℤ_p` and `g = p`, `|g⁻¹| = 2`.
Catalogue: nt-con-norm-on-a-complete-tate-ring. -/
theorem tateNorm_p_inv :
    (PadicInt.subring p).tateNorm (unitP p) (((unitP p)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) = 2 := by
  unfold Subring.tateNorm
  rw [setOf_zpow_mul_mem_eq_Ici p _ 1 (by
    rw [Units.val_inv_eq_inv_val, unitP, Units.val_mk0, norm_inv, Padic.norm_p, inv_inv,
      zpow_one]), sInf_two_zpow_Ici]
  norm_num

/-- On `ℚ_p` with `A₀ = ℤ_p` and `g = p`, the closed unit ball `{a | |a| ≤ 1}` is `ℤ_p`.
Catalogue: nt-con-norm-on-a-complete-tate-ring. -/
theorem tateNorm_le_one_iff (a : ℚ_[p]) :
    (PadicInt.subring p).tateNorm (unitP p) a ≤ 1 ↔ a ∈ PadicInt.subring p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  unfold Subring.tateNorm
  constructor
  · intro h
    by_contra ha
    rw [PadicInt.mem_subring_iff, not_le] at ha
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖a‖ hp1
    refine absurd h (not_le.2 (lt_of_lt_of_le one_lt_two (le_csInf ⟨_, (k : ℤ), ?_, rfl⟩ ?_)))
    · exact (zpow_mul_mem_iff p k a).2 (by rw [zpow_natCast]; exact hk.le)
    · rintro _ ⟨n, hn, rfl⟩
      have h1 : (p : ℝ) ^ (0 : ℤ) < (p : ℝ) ^ n := by
        rw [zpow_zero]
        exact ha.trans_le ((zpow_mul_mem_iff p n a).1 hn)
      rw [zpow_lt_zpow_iff_right₀ hp1] at h1
      calc (2 : ℝ) = 2 ^ (1 : ℤ) := (zpow_one 2).symm
        _ ≤ 2 ^ n := zpow_le_zpow_right₀ (by norm_num) (by omega)
  · intro ha
    refine csInf_le ⟨0, by rintro _ ⟨n, -, rfl⟩; exact (zpow_pos two_pos n).le⟩ ⟨0, ?_, zpow_zero 2⟩
    exact (zpow_mul_mem_iff p 0 a).2 (by rw [zpow_zero]; exact ha)

end Padic

end TateNormSanity

namespace TateNormSanity

section Padic

variable (p : ℕ) [hp : Fact p.Prime]

/-- `tateNorm_p` with the unit `unitP p` written out as an explicit term.
Catalogue: nt-con-norm-on-a-complete-tate-ring. -/
theorem tateNorm_p' :
    (PadicInt.subring p).tateNorm (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 hp.out.ne_zero))
      (p : ℚ_[p]) = 1 / 2 := by
  simpa [unitP] using tateNorm_p p

end Padic

end TateNormSanity
