import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.Integral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Infinite projective order of twist monodromy at roots of unity

A word that is not parabolic has a monodromy of infinite projective order at every primitive
`r`-th root of unity, once `r` is large: some Galois conjugate root is close to `-1`, where the
trace is too large for a matrix of finite projective order.
-/

noncomputable section

open Matrix Filter Topology Polynomial
open scoped Real

namespace Canon.TwistMonodromy

variable {w : FreeGroup Bool}

/-- A matrix with a positive scalar power has its trace squared bounded by four times its
determinant, in absolute value. -/
theorem norm_trace_sq_le {M : Matrix (Fin 2) (Fin 2) ℂ} {k : ℕ} (hk : k ≠ 0) {c : ℂ}
    (h : M ^ k = c • 1) : ‖M.trace‖ ^ 2 ≤ 4 * ‖M.det‖ := by
  have heig : ∀ lam : ℂ, lam ^ 2 - M.trace * lam + M.det = 0 → lam ^ k = c := by
    intro lam hlam
    have hdet : (M - lam • 1).det = 0 := by
      rw [det_fin_two] at hlam ⊢
      simp [trace_fin_two] at hlam ⊢
      linear_combination hlam
    obtain ⟨v, hv, hzero⟩ := exists_mulVec_eq_zero_iff.2 hdet
    rw [sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec] at hzero
    have hpow : ∀ n : ℕ, (M ^ n) *ᵥ v = lam ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← mulVec_mulVec, hzero, mulVec_smul, ih, smul_smul, pow_succ']
    have := hpow k
    rw [h, smul_mulVec, one_mulVec] at this
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact (mul_right_cancel₀ hi (congrFun this i)).symm
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root
    (X ^ 2 - C M.trace * X + C M.det : ℂ[X]) (by
      have : (X ^ 2 - C M.trace * X + C M.det : ℂ[X]).degree = 2 := by compute_degree!
      simp [this])
  simp [Polynomial.IsRoot] at hlam
  have hmu : (M.trace - lam) ^ 2 - M.trace * (M.trace - lam) + M.det = 0 := by
    linear_combination hlam
  have hn : ‖lam‖ = ‖M.trace - lam‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hk).1 ?_
    simp only [← norm_pow, heig lam hlam, heig _ hmu]
  have hd : M.det = lam * (M.trace - lam) := by linear_combination hlam
  have ht : ‖M.trace‖ ≤ ‖lam‖ + ‖M.trace - lam‖ := norm_le_norm_add_norm_sub' _ _
  rw [hd, norm_mul, ← hn]
  rw [← hn] at ht
  nlinarith [norm_nonneg lam, norm_nonneg M.trace]

/-- Whether a power of a word is scalar does not depend on the primitive root of unity. -/
theorem pow_eq_smul_of_isPrimitiveRoot {r : ℕ} (hr : 0 < r) {p p' : ℂˣ}
    (hp : IsPrimitiveRoot p r) (hp' : IsPrimitiveRoot p' r) {k : ℕ} {c : ℂ}
    (h : (monodromy p w : Matrix (Fin 2) (Fin 2) ℂ) ^ k = c • 1) :
    ∃ c' : ℂ, (monodromy p' w : Matrix (Fin 2) (Fin 2) ℂ) ^ k = c' • 1 := by
  have : Fact (Irreducible (cyclotomic r ℚ)) := ⟨cyclotomic.irreducible_rat hr⟩
  have hroot : ∀ {q : ℂˣ}, IsPrimitiveRoot q r →
      (cyclotomic r ℚ).eval₂ (algebraMap ℚ ℂ) (q : ℂ) = 0 := fun {q} hq => by
    rw [eval₂_eq_eval_map, map_cyclotomic]
    have : NeZero r := ⟨hr.ne'⟩
    exact isRoot_cyclotomic_iff.2 (IsPrimitiveRoot.coe_units_iff.2 hq)
  have hne : AdjoinRoot.root (cyclotomic r ℚ) ≠ 0 := fun h0 => p.ne_zero (by
    rw [← AdjoinRoot.lift_root (hroot hp), h0, map_zero])
  let u : (AdjoinRoot (cyclotomic r ℚ))ˣ := Units.mk0 _ hne
  have key : ∀ {q : ℂˣ} (hq : IsPrimitiveRoot q r),
      (monodromy q w : Matrix (Fin 2) (Fin 2) ℂ) ^ k =
        ((monodromy u w : Matrix (Fin 2) (Fin 2) _) ^ k).map
          (AdjoinRoot.lift (algebraMap ℚ ℂ) (q : ℂ) (hroot hq)) := fun {q} hq => by
    have hu : Units.map
        (AdjoinRoot.lift (algebraMap ℚ ℂ) (q : ℂ) (hroot hq) : _ →* ℂ) u = q :=
      Units.ext (AdjoinRoot.lift_root (hroot hq))
    conv_lhs => rw [← hu, ← map_monodromy]
    rw [← RingHom.mapMatrix_apply, map_pow]
    rfl
  set N := (monodromy u w : Matrix (Fin 2) (Fin 2) (AdjoinRoot (cyclotomic r ℚ))) ^ k with hN
  rw [key hp] at h
  set σ := AdjoinRoot.lift (algebraMap ℚ ℂ) (p : ℂ) (hroot hp)
  have h01 : N 0 1 = 0 := σ.injective (by simpa using congrFun (congrFun h 0) 1)
  have h10 : N 1 0 = 0 := σ.injective (by simpa using congrFun (congrFun h 1) 0)
  have h00 : N 0 0 = N 1 1 := σ.injective (by
    have e0 := congrFun (congrFun h 0) 0
    have e1 := congrFun (congrFun h 1) 1
    simp at e0 e1
    rw [e0, e1])
  refine ⟨AdjoinRoot.lift (algebraMap ℚ ℂ) (p' : ℂ) (hroot hp') (N 1 1), ?_⟩
  rw [key hp']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]

/-- The entries of a word depend continuously on the parameter. -/
theorem continuous_monodromy (w : FreeGroup Bool) :
    Continuous fun p : ℂˣ => monodromy p w := by
  induction w using FreeGroup.induction_on with
  | C1 => simpa using continuous_const
  | of b =>
    have h1 : Continuous fun a : ℂˣ => (a : ℂ) := Units.continuous_val
    have h2 : Continuous fun a : ℂˣ => (↑a⁻¹ : ℂ) := Units.continuous_coe_inv
    refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;> refine continuous_matrix fun i j => ?_ <;>
      cases b <;> fin_cases i <;> fin_cases j <;>
        simp [horizontal, vertical, -Units.val_inv_eq_inv_val] <;> fun_prop
  | inv_of b hb => simp only [map_inv]; exact hb.inv
  | mul x y hx hy => simp only [map_mul]; exact hx.mul hy

/-- For every `r ≥ 5` some primitive `r`-th root of unity is `exp (2πik/r)` with `2k` within four
of `r`. -/
theorem exists_coprime_near_half {r : ℕ} (hr : 5 ≤ r) :
    ∃ k : ℕ, k.Coprime r ∧ 2 * k ≤ r ∧ r ≤ 2 * k + 4 := by
  obtain ⟨m, rfl | rfl | rfl | rfl⟩ :
      ∃ m, r = 4 * m ∨ r = 4 * m + 1 ∨ r = 4 * m + 2 ∨ r = 4 * m + 3 := ⟨r / 4, by omega⟩
  · refine ⟨2 * m - 1, Nat.Coprime.symm (Nat.coprime_of_dvd fun d hd h1 h2 => ?_), by omega,
      by omega⟩
    have h3 : d ∣ 2 := (Nat.dvd_sub h1 (h2.mul_left 2)).trans (by
      rw [show 4 * m - 2 * (2 * m - 1) = 2 by omega])
    have := Nat.le_of_dvd two_pos h3
    have := hd.two_le
    obtain rfl : d = 2 := by omega
    omega
  · refine ⟨2 * m, ?_, by omega, by omega⟩
    rw [show 4 * m + 1 = 1 + 2 * (2 * m) by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right _
  · refine ⟨2 * m - 1, Nat.Coprime.symm (Nat.coprime_of_dvd fun d hd h1 h2 => ?_), by omega,
      by omega⟩
    have h3 : d ∣ 4 := (Nat.dvd_sub h1 (h2.mul_left 2)).trans (by
      rw [show 4 * m + 2 - 2 * (2 * m - 1) = 4 by omega])
    have h4 : d ∣ 2 := hd.dvd_of_dvd_pow (n := 2) (by simpa using h3)
    have := Nat.le_of_dvd two_pos h4
    have := hd.two_le
    obtain rfl : d = 2 := by omega
    omega
  · refine ⟨2 * m + 1, ?_, by omega, by omega⟩
    rw [show 4 * m + 3 = 1 + 2 * (2 * m + 1) by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right _

/-- A word that is not parabolic has infinite projective order in the twist monodromy at every
primitive root of unity of large enough order. -/
theorem exists_forall_pow_ne_smul (hw : ¬ IsParabolic w) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ p : ℂˣ, IsPrimitiveRoot p r → ∀ k : ℕ, k ≠ 0 → ∀ c : ℂ,
      (monodromy p w : Matrix (Fin 2) (Fin 2) ℂ) ^ k ≠ c • 1 := by
  let f : ℂˣ → ℝ := fun p => ‖(monodromy p w : Matrix (Fin 2) (Fin 2) ℂ).trace‖ ^ 2 -
    4 * ‖(monodromy p w : Matrix (Fin 2) (Fin 2) ℂ).det‖
  have hf : Continuous f := by
    have := Units.continuous_val.comp (continuous_monodromy w)
    exact ((this.matrix_trace.norm).pow 2).sub (continuous_const.mul this.matrix_det.norm)
  have hpos : 0 < f (-1) := by
    have hmap : (monodromy (-1 : ℂˣ) w : Matrix (Fin 2) (Fin 2) ℂ) =
        (integral w : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℂ) := by
      rw [integral, show (-1 : ℂˣ) = Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (-1) from
        Units.ext (by simp), ← map_monodromy]
      rfl
    have htr : (monodromy (-1 : ℂˣ) w : Matrix (Fin 2) (Fin 2) ℂ).trace =
        (((integral w : Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ) : ℂ) := by
      rw [hmap]; simp [trace_fin_two]
    have hdet : (monodromy (-1 : ℂˣ) w : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, (integral_mod_four w).1, map_one]
    show 0 < ‖_‖ ^ 2 - 4 * ‖_‖
    rw [htr, hdet, Complex.norm_intCast, norm_one]
    have h2 : (2 : ℝ) < |(((integral w : Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast two_lt_abs_trace hw
    nlinarith
  have hnhds : ∀ᶠ z in 𝓝 (π * Complex.I),
      0 < f (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)) := by
    have hexp : Continuous fun z : ℂ => Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z) := by
      refine Units.continuous_iff.2 ⟨Complex.continuous_exp, ?_⟩
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0, ← Complex.exp_neg]
      exact Complex.continuous_exp.comp continuous_neg
    refine ((hf.comp hexp).tendsto _).eventually_const_lt ?_
    have : Units.mk0 (Complex.exp (π * Complex.I)) (Complex.exp_ne_zero _) = -1 :=
      Units.ext Complex.exp_pi_mul_I
    rw [Function.comp_apply, this]
    exact hpos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * π / ε)
  refine ⟨max N 5, fun r hr p hp k hk c hc => ?_⟩
  obtain ⟨j, hj, hj1, hj2⟩ := exists_coprime_near_half (r := r) (le_of_max_le_right hr)
  have hr0 : r ≠ 0 := by omega
  let z : ℂ := 2 * π * Complex.I * (j / r)
  have hz : dist z (π * Complex.I) < ε := by
    have hN' : 4 * π < ε * r := by
      rw [div_lt_iff₀ hε] at hN
      have : (N : ℝ) ≤ r := by exact_mod_cast le_of_max_le_left hr
      nlinarith
    have hrpos : (0 : ℝ) < r := by positivity
    have : z - π * Complex.I = ((π * (2 * j - r) / r : ℝ) : ℂ) * Complex.I := by
      simp only [z]; push_cast; field_simp
    rw [dist_eq_norm, this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos hrpos, div_lt_iff₀ hrpos, abs_mul,
      abs_of_pos Real.pi_pos]
    refine lt_of_le_of_lt ?_ hN'
    rw [mul_comm 4 π]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) Real.pi_pos.le
    · have : (r : ℝ) ≤ 2 * j + 4 := by exact_mod_cast hj2
      linarith
    · have : (2 * j : ℝ) ≤ r := by exact_mod_cast hj1
      linarith
  have hroot : IsPrimitiveRoot (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)) r :=
    IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp_of_coprime j r hr0 hj)
  obtain ⟨c', hc'⟩ := pow_eq_smul_of_isPrimitiveRoot (by omega) hp hroot hc
  exact absurd (norm_trace_sq_le hk hc') (not_le.2 (sub_pos.1 (hball hz)))

end Canon.TwistMonodromy

end
