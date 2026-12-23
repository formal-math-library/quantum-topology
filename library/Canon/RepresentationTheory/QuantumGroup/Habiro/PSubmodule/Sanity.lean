import Canon.RepresentationTheory.QuantumGroup.Habiro.PSubmodule
import Canon.Lemmas.QuantumSl2.HabiroPProduct
import Canon.Lemmas.QuantumSl2.HabiroPSeparated
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

noncomputable section

open Polynomial

namespace QuantumSl2

variable {𝕜 : Type*} [Field 𝕜]

/-- `P_0 = 1`, the empty product. -/
theorem habiroP_zero {A : Type*} [CommRing A] (v : Aˣ) : habiroP v 0 = 1 := by
  simp [habiroP]

/-- `P_1 = V₁ - v - v⁻¹`. -/
theorem habiroP_one {A : Type*} [CommRing A] (v : Aˣ) :
    habiroP v 1 = X - C ((v : A) + ((v⁻¹ : Aˣ) : A)) := by
  simp [habiroP]

/-- Value: `P_2 = (V₁ - v - v⁻¹)(V₁ - v³ - v⁻³)`, the product over the odd exponents `1` and `3`. -/
theorem habiroP_two {A : Type*} [CommRing A] (v : Aˣ) :
    habiroP v 2 = (X - C ((v : A) + ((v⁻¹ : Aˣ) : A))) *
      (X - C ((v : A) ^ 3 + ((v⁻¹ : Aˣ) : A) ^ 3)) := by
  simp [habiroP, Finset.prod_range_succ]

/-- `P_n` has degree `n`. -/
theorem habiroP_natDegree {A : Type*} [CommRing A] [Nontrivial A] (v : Aˣ) (n : ℕ) :
    (habiroP v n).natDegree = n := by
  rw [habiroP, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- `P_n` is monic. -/
theorem habiroP_monic {A : Type*} [CommRing A] (v : Aˣ) (n : ℕ) : (habiroP v n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

/-- For `n ≥ 1`, `P_n` vanishes at `V₁ = v + v⁻¹` (the `i = 0` factor). -/
theorem habiroP_eval_eq_zero {A : Type*} [CommRing A] (v : Aˣ) {n : ℕ} (hn : 1 ≤ n) :
    (habiroP v n).eval ((v : A) + ((v⁻¹ : Aˣ) : A)) = 0 := by
  rw [habiroP, eval_prod]
  exact Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 hn) (by simp)

/-- `P_0' = 1`. -/
theorem habiroPPrime_zero (v : 𝕜ˣ) : habiroPPrime v 0 = 1 := by
  simp [habiroPPrime, habiroP, balancedFallingProd]

/-- The leading coefficient of `P_2'` is `1/{2}! = ((v² - v⁻²)(v - v⁻¹))⁻¹`. -/
theorem habiroPPrime_two_leadingCoeff (v : 𝕜ˣ) :
    (habiroPPrime v 2).leadingCoeff =
      (((v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹) * ((v : 𝕜) - (v : 𝕜)⁻¹))⁻¹ := by
  have h : balancedFallingProd v ((2 : ℕ) : ℤ) 2 =
      ((v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹) * ((v : 𝕜) - (v : 𝕜)⁻¹) := by
    simp [balancedFallingProd, balancedNum, Finset.prod_range_succ, zpow_neg]
  rw [habiroPPrime, leadingCoeff_mul, leadingCoeff_C, (habiroP_monic v 2).leadingCoeff, mul_one, h]

/-- Where `{n}! ≠ 0`, as everywhere in the source's field `ℚ(v)`, `P_n'` is the quotient
`P_n / {n}!`: multiplying it by `{n}!` gives `P_n` back. -/
theorem C_mul_habiroPPrime (v : 𝕜ˣ) (n : ℕ) (h : balancedFallingProd v n n ≠ 0) :
    C (balancedFallingProd v n n) * habiroPPrime v n = habiroP v n := by
  rw [habiroPPrime, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h, C_1, one_mul]

/-- Where `{n}! ≠ 0`, `P_n'` is the only polynomial `p` with `{n}! · p = P_n`. -/
theorem eq_habiroPPrime_of_C_mul_eq (v : 𝕜ˣ) (n : ℕ) (h : balancedFallingProd v n n ≠ 0)
    (p : 𝕜[X]) (hp : C (balancedFallingProd v n n) * p = habiroP v n) : p = habiroPPrime v n :=
  mul_left_cancel₀ (C_ne_zero.2 h) (hp.trans (C_mul_habiroPPrime v n h).symm)

/-- The default value: where `{n}! = 0`, a case that the source's `ℚ(v)` does not have,
`P_n'` is `0`. -/
theorem habiroPPrime_eq_zero (v : 𝕜ˣ) (n : ℕ) (h : balancedFallingProd v n n = 0) :
    habiroPPrime v n = 0 := by
  rw [habiroPPrime, h, inv_zero, C_0, zero_mul]

/-- The default value occurs: at `v = 1`, where `{1} = 0`, `P_1'` is `0`, although `P_1 ≠ 0`. -/
theorem habiroPPrime_one_one : habiroPPrime (1 : ℚˣ) 1 = 0 ∧ habiroP (1 : ℚˣ) 1 ≠ 0 :=
  ⟨habiroPPrime_eq_zero _ _ (by simp [balancedFallingProd, balancedNum]),
    (habiroP_monic _ _).ne_zero⟩

/-- `{n}! = {1}{2}⋯{n}` with `{i} = v^i - v^{-i}`, the normaliser of `P_n'`, written out for
`n = 2`. -/
theorem balancedFallingProd_two_two (v : 𝕜ˣ) :
    balancedFallingProd v 2 2 = ((v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹) * ((v : 𝕜) - (v : 𝕜)⁻¹) := by
  simp [balancedFallingProd, balancedNum, Finset.prod_range_succ, zpow_neg]

/-- In the source's field `ℚ(v)` of rational functions, the variable `v` has no power
`v^m = 1` with `m ≥ 1`. -/
theorem ratFuncX_pow_ne_one {m : ℕ} (hm : m ≠ 0) : (RatFunc.X : RatFunc ℚ) ^ m ≠ 1 := by
  intro h
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at h
  have hP := congrArg natDegree (IsFractionRing.injective ℚ[X] (RatFunc ℚ) h)
  rw [natDegree_X_pow, natDegree_one] at hP
  exact hm hP

/-- In the source's setting, the field `ℚ(v)` with `v` its variable, `{n}! ≠ 0` for every `n`, so
that `P_n'` is the source's quotient: `{n}! · P_n' = P_n`. -/
theorem habiroPPrime_ratFunc (n : ℕ) :
    balancedFallingProd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) n n ≠ 0 ∧
      C (balancedFallingProd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) n n) *
          habiroPPrime (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) n =
        habiroP (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) n := by
  have h : balancedFallingProd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) n n ≠ 0 := by
    induction n with
    | zero => simp [balancedFallingProd]
    | succ n ih =>
      have hstep : balancedFallingProd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          ((n + 1 : ℕ) : ℤ) (n + 1) =
          balancedNum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ((n + 1 : ℕ) : ℤ) *
            balancedFallingProd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              ((n : ℕ) : ℤ) n := by
        rw [balancedFallingProd, balancedFallingProd, Finset.prod_range_succ', mul_comm]
        congr 1
        simp
      rw [hstep]
      refine mul_ne_zero ?_ ih
      have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
      simp only [balancedNum, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val, Units.val_mk0]
      intro h0
      rw [sub_eq_zero] at h0
      refine ratFuncX_pow_ne_one (m := 2 * (n + 1)) (by omega) ?_
      rw [pow_mul', sq]
      nth_rewrite 2 [h0]
      exact mul_inv_cancel₀ (pow_ne_zero _ hX)
  exact ⟨h, C_mul_habiroPPrime _ _ h⟩

/-- `P̃_0' = 1`. -/
theorem habiroPTilde_zero (v : 𝕜ˣ) : habiroPTilde v 0 = 1 := by
  simp [habiroPTilde, habiroPPrime_zero]

/-- `P̃_1' = P_1/{1} = (V₁ - v - v⁻¹)/(v - v⁻¹)`. -/
theorem habiroPTilde_one (v : 𝕜ˣ) :
    habiroPTilde v 1 = C ((v : 𝕜) - (v : 𝕜)⁻¹)⁻¹ * (X - C ((v : 𝕜) + (v : 𝕜)⁻¹)) := by
  simp [habiroPTilde, habiroPPrime, habiroP, balancedFallingProd, balancedNum]

/-- `P̃_3' = v^{-3} P_3'` (`3·2/2 = 3`). -/
theorem habiroPTilde_three (v : 𝕜ˣ) :
    habiroPTilde v 3 = C ((v : 𝕜) ^ 3)⁻¹ * habiroPPrime v 3 := by
  simp [habiroPTilde]

/-- `q⁻¹ = v⁻²` lies in the coefficient ring. -/
theorem qInv_mem_qLaurentSubalgebra (v : 𝕜ˣ) : ((v : 𝕜) ^ 2)⁻¹ ∈ qLaurentSubalgebra v :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)

/-- For `v = i ∈ ℂ`, `ℤ[q, q⁻¹] = ℤ[-1]` is real, so it does not contain `v = i`. -/
theorem I_not_mem_qLaurentSubalgebra :
    Complex.I ∉ qLaurentSubalgebra (Units.mk0 Complex.I Complex.I_ne_zero) := by
  intro h
  have key : ∀ z ∈ qLaurentSubalgebra (Units.mk0 Complex.I Complex.I_ne_zero), z.im = 0 := by
    intro z hz
    unfold qLaurentSubalgebra at hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [Complex.I_sq]
    | algebraMap r => simp
    | add x y _ _ hx hy => simp [Complex.add_im, hx, hy]
    | mul x y _ _ hx hy => simp [Complex.mul_im, hx, hy]
  simpa using key _ h

/-- `1 = P̃_0' ∈ P`. -/
theorem one_mem_pSubmodule (v : 𝕜ˣ) : (1 : 𝕜[X]) ∈ pSubmodule v := by
  rw [← habiroPTilde_zero v]
  exact Submodule.subset_span ⟨0, rfl⟩

/-- `P` contains `P_1/(v - v⁻¹) = (V₁ - v - v⁻¹)/(v - v⁻¹)`, which is not in `R_{ℤ[v^{±1}]}`. -/
theorem pOne_div_mem_pSubmodule (v : 𝕜ˣ) :
    C ((v : 𝕜) - (v : 𝕜)⁻¹)⁻¹ * (X - C ((v : 𝕜) + (v : 𝕜)⁻¹)) ∈ pSubmodule v := by
  rw [← habiroPTilde_one v]
  exact Submodule.subset_span ⟨1, rfl⟩

/-- At `V₁ = v + v⁻¹` every element of `P` evaluates into `ℤ[q, q⁻¹]`. -/
theorem eval_mem_of_mem_pSubmodule (v : 𝕜ˣ) {p : 𝕜[X]} (hp : p ∈ pSubmodule v) :
    p.eval ((v : 𝕜) + ((v⁻¹ : 𝕜ˣ) : 𝕜)) ∈ qLaurentSubalgebra v := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    cases n with
    | zero => rw [habiroPTilde_zero, eval_one]; exact one_mem _
    | succ n =>
      rw [habiroPTilde, habiroPPrime, eval_mul, eval_mul,
        habiroP_eval_eq_zero v (Nat.succ_pos n), mul_zero, mul_zero]
      exact zero_mem _
  | zero => rw [eval_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [eval_add]; exact add_mem hx hy
  | smul a x _ hx =>
    show eval _ ((a : 𝕜) • x) ∈ _
    rw [eval_smul, smul_eq_mul]
    exact mul_mem a.2 hx

/-- `P_0 = P`. -/
theorem pFiltration_zero (v : 𝕜ˣ) : pFiltration v 0 = pSubmodule v := by
  simp only [pFiltration, pSubmodule]
  congr 1
  ext p
  simp

/-- `P_{k+1} ⊂ P_k`. -/
theorem pFiltration_succ_le (v : 𝕜ˣ) (k : ℕ) : pFiltration v (k + 1) ≤ pFiltration v k :=
  Submodule.span_mono (Set.image_mono (Set.Ici_subset_Ici.2 (Nat.le_succ k)))

/-- `P_1` contains `P̃_1' = (V₁ - v - v⁻¹)/(v - v⁻¹)`. -/
theorem pOne_div_mem_pFiltration_one (v : 𝕜ˣ) :
    C ((v : 𝕜) - (v : 𝕜)⁻¹)⁻¹ * (X - C ((v : 𝕜) + (v : 𝕜)⁻¹)) ∈ pFiltration v 1 := by
  rw [← habiroPTilde_one v]
  exact Submodule.subset_span ⟨1, Set.self_mem_Ici, rfl⟩

/-- For `k ≥ 1`, every element of `P_k` vanishes at `V₁ = v + v⁻¹`. -/
theorem eval_eq_zero_of_mem_pFiltration (v : 𝕜ˣ) {k : ℕ} (hk : 1 ≤ k) {p : 𝕜[X]}
    (hp : p ∈ pFiltration v k) : p.eval ((v : 𝕜) + ((v⁻¹ : 𝕜ˣ) : 𝕜)) = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    rw [habiroPTilde, habiroPPrime, eval_mul, eval_mul,
      habiroP_eval_eq_zero v (le_trans hk hn), mul_zero, mul_zero]
  | zero => rw [eval_zero]
  | add x y _ _ hx hy => rw [eval_add, hx, hy, add_zero]
  | smul a x _ hx =>
    show eval _ ((a : 𝕜) • x) = 0
    rw [eval_smul, hx, smul_zero]

/-- `1 ∉ P_1` (so the filtration is not constant). -/
theorem one_not_mem_pFiltration_one (v : 𝕜ˣ) : (1 : 𝕜[X]) ∉ pFiltration v 1 := fun h => by
  simpa using eval_eq_zero_of_mem_pFiltration v le_rfl h

/-- For `v = i` in `ℂ` (so `q = -1`), the constant `i` is not in `P`: its value at
`V₁ = v + v⁻¹` is `i`, which is not in `ℤ[q, q⁻¹]` (`I_not_mem_qLaurentSubalgebra`). A span of the
`P̃_n'` over `𝕜`, or over `ℤ[v, v⁻¹]`, would contain `i = i · P̃_0'`. -/
theorem C_I_not_mem_pSubmodule :
    C Complex.I ∉ pSubmodule (Units.mk0 Complex.I Complex.I_ne_zero) := by
  intro h
  have h1 := eval_mem_of_mem_pSubmodule _ h
  rw [eval_C] at h1
  exact I_not_mem_qLaurentSubalgebra h1

/-- For `v = 2` in `ℚ` (so `q = 4`), the constant `1/4 = q⁻¹ · P̃_0'` is in `P`: the coefficients
of the span include `q⁻¹`. The `ℤ`-span of the `P̃_n'` holds no constant but the integers. -/
theorem C_four_inv_mem_pSubmodule :
    C (4 : ℚ)⁻¹ ∈ pSubmodule (Units.mk0 (2 : ℚ) two_ne_zero) := by
  have hq : (4 : ℚ)⁻¹ ∈ qLaurentSubalgebra (Units.mk0 (2 : ℚ) two_ne_zero) := by
    convert qInv_mem_qLaurentSubalgebra (Units.mk0 (2 : ℚ) two_ne_zero) using 1
    norm_num
  have hm := Submodule.smul_mem (pSubmodule (Units.mk0 (2 : ℚ) two_ne_zero))
    (⟨(4 : ℚ)⁻¹, hq⟩ : qLaurentSubalgebra (Units.mk0 (2 : ℚ) two_ne_zero))
    (one_mem_pSubmodule (Units.mk0 (2 : ℚ) two_ne_zero))
  convert hm using 1
  simp [Subalgebra.smul_def, Polynomial.smul_eq_C_mul]

/-- For `k ≥ 2`, every element of `P_k` vanishes at `V₁ = v³ + v⁻³`: every `P_n` with `n ≥ 2`
has the factor `V₁ - v³ - v⁻³` (its `i = 1` factor). -/
theorem eval_eq_zero_of_mem_pFiltration_two (v : 𝕜ˣ) {k : ℕ} (hk : 2 ≤ k) {p : 𝕜[X]}
    (hp : p ∈ pFiltration v k) : p.eval ((v : 𝕜) ^ 3 + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ 3) = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    have h : (habiroP v n).eval ((v : 𝕜) ^ 3 + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ 3) = 0 := by
      rw [habiroP, eval_prod]
      exact Finset.prod_eq_zero (i := 1)
        (Finset.mem_range.2 (lt_of_lt_of_le one_lt_two (le_trans hk hn))) (by simp)
    rw [habiroPTilde, habiroPPrime, eval_mul, eval_mul, h, mul_zero, mul_zero]
  | zero => rw [eval_zero]
  | add x y _ _ hx hy => rw [eval_add, hx, hy, add_zero]
  | smul a x _ hx =>
    show eval _ ((a : 𝕜) • x) = 0
    rw [eval_smul, hx, smul_zero]

/-- For `v = 2` in `ℚ`, `P̃_1' ∉ P_2`, so `P_2 ≠ P_1`: the value of
`P̃_1' = (V₁ - v - v⁻¹)/(v - v⁻¹)` at `V₁ = v³ + v⁻³` is not `0`. -/
theorem habiroPTilde_one_not_mem_pFiltration_two :
    habiroPTilde (Units.mk0 (2 : ℚ) two_ne_zero) 1 ∉
      pFiltration (Units.mk0 (2 : ℚ) two_ne_zero) 2 := by
  intro h
  have h0 := eval_eq_zero_of_mem_pFiltration_two _ le_rfl h
  rw [habiroPTilde_one] at h0
  norm_num at h0

/-- `q = v²` lies in the coefficient ring. -/
theorem q_mem_qLaurentSubalgebra (v : 𝕜ˣ) : (v : 𝕜) ^ 2 ∈ qLaurentSubalgebra v :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

/-- The coefficient ring consists of the Laurent polynomials in `q = v²` with integer
coefficients: its elements are the `p(q) / q^N` with `p` an integer polynomial. -/
theorem mem_qLaurentSubalgebra_iff (v : 𝕜ˣ) (z : 𝕜) :
    z ∈ qLaurentSubalgebra v ↔
      ∃ (N : ℕ) (p : ℤ[X]), z * ((v : 𝕜) ^ 2) ^ N = p.eval₂ (Int.castRingHom 𝕜) ((v : 𝕜) ^ 2) := by
  have hq : (v : 𝕜) ^ 2 ≠ 0 := pow_ne_zero _ v.ne_zero
  constructor
  · intro hz
    unfold qLaurentSubalgebra at hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, X, by simp⟩
      · exact ⟨1, 1, by simp [hq]⟩
    | algebraMap r => exact ⟨0, C r, by rw [pow_zero, mul_one, eval₂_C, eq_intCast, eq_intCast]⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, p, hp⟩ := hx
      obtain ⟨M, r, hr⟩ := hy
      refine ⟨N + M, p * X ^ M + r * X ^ N, ?_⟩
      rw [eval₂_add, eval₂_mul, eval₂_mul, ← hp, ← hr, eval₂_pow, eval₂_pow, eval₂_X]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨N, p, hp⟩ := hx
      obtain ⟨M, r, hr⟩ := hy
      refine ⟨N + M, p * r, ?_⟩
      rw [eval₂_mul, ← hp, ← hr]
      ring
  · rintro ⟨N, p, hp⟩
    have hz : z = p.eval₂ (Int.castRingHom 𝕜) ((v : 𝕜) ^ 2) * (((v : 𝕜) ^ 2)⁻¹) ^ N := by
      rw [← hp, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq), mul_one]
    rw [hz, eval₂_eq_sum_range]
    have hsum : ∑ i ∈ Finset.range (p.natDegree + 1),
        (Int.castRingHom 𝕜) (p.coeff i) * ((v : 𝕜) ^ 2) ^ i ∈ qLaurentSubalgebra v :=
      Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _
        (by rw [eq_intCast]; exact Subalgebra.intCast_mem _ _)
        (Subalgebra.pow_mem _ (q_mem_qLaurentSubalgebra v) i)
    exact Subalgebra.mul_mem _ hsum (Subalgebra.pow_mem _ (qInv_mem_qLaurentSubalgebra v) N)

/-- The source's `v`: the variable of the field `ℚ(v)` of rational functions, as a unit. -/
def ratFuncUnit : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The value at `q = v²` of an integer polynomial, written through the polynomial ring `ℚ[v]`. -/
theorem eval₂_ratFuncX_sq (p : ℤ[X]) :
    p.eval₂ (Int.castRingHom (RatFunc ℚ)) ((RatFunc.X : RatFunc ℚ) ^ 2) =
      algebraMap ℚ[X] (RatFunc ℚ) (expand ℚ 2 (p.map (Int.castRingHom ℚ))) := by
  rw [coe_expand, hom_eval₂, eval₂_map, map_pow, RatFunc.algebraMap_X]
  congr 1
  exact RingHom.ext_int _ _

/-- In the source's setting `q = v²` is transcendental: distinct integer polynomials in `q` are
distinct elements of `ℚ(v)`, so that `ℤ[q, q⁻¹] ⊂ ℚ(v)` is the ring of Laurent polynomials. -/
theorem eval₂_ratFuncX_sq_injective :
    Function.Injective fun p : ℤ[X] =>
      p.eval₂ (Int.castRingHom (RatFunc ℚ)) ((RatFunc.X : RatFunc ℚ) ^ 2) := by
  intro p r h
  simp only [eval₂_ratFuncX_sq] at h
  exact map_injective _ Int.cast_injective
    (expand_injective two_pos (IsFractionRing.injective ℚ[X] (RatFunc ℚ) h))

/-- In the source's setting an element `z` of `ℤ[q, q⁻¹]` with `v z` in `ℤ[q, q⁻¹]` too is `0`:
the coefficient ring holds even Laurent polynomials in `v` only. -/
theorem eq_zero_of_X_mul_mem_qLaurentSubalgebra {z : RatFunc ℚ}
    (hz : z ∈ qLaurentSubalgebra ratFuncUnit)
    (hXz : RatFunc.X * z ∈ qLaurentSubalgebra ratFuncUnit) : z = 0 := by
  obtain ⟨N, p, hp⟩ := (mem_qLaurentSubalgebra_iff _ z).1 hz
  obtain ⟨M, r, hr⟩ := (mem_qLaurentSubalgebra_iff _ _).1 hXz
  rw [ratFuncUnit, Units.val_mk0, eval₂_ratFuncX_sq] at hp hr
  set e₁ := expand ℚ 2 (p.map (Int.castRingHom ℚ)) with he₁
  set e₂ := expand ℚ 2 (r.map (Int.castRingHom ℚ)) with he₂
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have key : (X : ℚ[X]) ^ (2 * M + 1) * e₁ = X ^ (2 * N) * e₂ := by
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X, ← hp, ← hr]
    ring
  have hzero : (X : ℚ[X]) ^ (2 * M + 1) * e₁ = 0 := by
    ext n
    rw [coeff_zero]
    rcases Nat.even_or_odd n with hn | hn
    · rw [coeff_X_pow_mul']
      split_ifs with h
      · rw [he₁, coeff_expand two_pos, if_neg]
        intro hdvd
        obtain ⟨a, ha⟩ := hn
        obtain ⟨b, hb⟩ := hdvd
        omega
      · rfl
    · rw [key, coeff_X_pow_mul']
      split_ifs with h
      · rw [he₂, coeff_expand two_pos, if_neg]
        intro hdvd
        obtain ⟨a, ha⟩ := hn
        obtain ⟨b, hb⟩ := hdvd
        omega
      · rfl
  have he : e₁ = 0 := (mul_eq_zero.1 hzero).resolve_left (pow_ne_zero _ X_ne_zero)
  rw [he, map_zero] at hp
  exact (mul_eq_zero.1 hp).resolve_right (pow_ne_zero _ (pow_ne_zero _ hX))

/-- In the source's setting `v` itself is not in `ℤ[q, q⁻¹]`. -/
theorem ratFuncX_not_mem_qLaurentSubalgebra :
    (RatFunc.X : RatFunc ℚ) ∉ qLaurentSubalgebra ratFuncUnit := fun h =>
  RatFunc.X_ne_zero (eq_zero_of_X_mul_mem_qLaurentSubalgebra h (by
    rw [← sq]
    exact q_mem_qLaurentSubalgebra ratFuncUnit))

/-- The source's `v` is not a root of unity. -/
theorem ratFuncUnit_not_isOfFinOrder : ¬IsOfFinOrder ratFuncUnit := by
  intro h
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine ratFuncX_pow_ne_one hn.ne' ?_
  simpa [ratFuncUnit] using congrArg Units.val h1

/-- In the source's setting the constant `v` is not in `P`: its value at `V₁ = v + v⁻¹` is `v`,
which is not in `ℤ[q, q⁻¹]`. -/
theorem C_ratFuncX_not_mem_pSubmodule :
    C (RatFunc.X : RatFunc ℚ) ∉ pSubmodule ratFuncUnit := by
  intro h
  have h1 := eval_mem_of_mem_pSubmodule _ h
  rw [eval_C] at h1
  exact ratFuncX_not_mem_qLaurentSubalgebra h1

/-- In the source's setting `V₁` itself is not in `P`: its value at `V₁ = v + v⁻¹` is `v + v⁻¹`,
an odd Laurent polynomial in `v`, which is not in `ℤ[q, q⁻¹]`. -/
theorem X_not_mem_pSubmodule_ratFunc : (X : (RatFunc ℚ)[X]) ∉ pSubmodule ratFuncUnit := by
  intro h
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h1 := eval_mem_of_mem_pSubmodule _ h
  rw [eval_X] at h1
  have h2 : RatFunc.X * ((ratFuncUnit : RatFunc ℚ) + ((ratFuncUnit⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) =
      (ratFuncUnit : RatFunc ℚ) ^ 2 + 1 := by
    rw [Units.val_inv_eq_inv_val, ratFuncUnit, Units.val_mk0]
    field_simp
  have h3 := eq_zero_of_X_mul_mem_qLaurentSubalgebra h1
    (h2 ▸ add_mem (q_mem_qLaurentSubalgebra ratFuncUnit) (one_mem _))
  rw [h3, mul_zero, ratFuncUnit, Units.val_mk0] at h2
  refine ratFuncX_pow_ne_one (m := 4) (by norm_num) ?_
  linear_combination ((RatFunc.X : RatFunc ℚ) ^ 2 - 1) * h2.symm

/-- `P̃_2' = v⁻¹ (V₁ - v - v⁻¹)(V₁ - v³ - v⁻³) / {2}!` with `{2}! = (v² - v⁻²)(v - v⁻¹)`. -/
theorem habiroPTilde_two (v : 𝕜ˣ) :
    habiroPTilde v 2 = C ((v : 𝕜) * (((v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹) * ((v : 𝕜) - (v : 𝕜)⁻¹)))⁻¹ *
      ((X - C ((v : 𝕜) + (v : 𝕜)⁻¹)) * (X - C ((v : 𝕜) ^ 3 + ((v : 𝕜) ^ 3)⁻¹))) := by
  simp [habiroPTilde, habiroPPrime, habiroP, balancedFallingProd, balancedNum,
    Finset.prod_range_succ, zpow_neg, mul_comm]
  ring

/-- The source's formula (8.1) for `m = n = 1` in the basis `P̃_n'`, where `{2}! ≠ 0`:
`P̃_1' · P̃_1' = (1 + q) P̃_2' + (q - q⁻¹) P̃_1'` with `q = v²`. -/
theorem habiroPTilde_one_mul_self (v : 𝕜ˣ) (h1 : (v : 𝕜) ^ 2 ≠ 1) (h2 : (v : 𝕜) ^ 4 ≠ 1) :
    habiroPTilde v 1 * habiroPTilde v 1 =
      C (1 + (v : 𝕜) ^ 2) * habiroPTilde v 2 +
        C ((v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹) * habiroPTilde v 1 := by
  have hv : (v : 𝕜) ≠ 0 := v.ne_zero
  have hb : (v : 𝕜) - (v : 𝕜)⁻¹ ≠ 0 := by
    intro h
    apply h1
    field_simp at h
    linear_combination h
  have hc : (v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹ ≠ 0 := by
    intro h
    apply h2
    field_simp at h
    linear_combination h
  have e1 : (1 + (v : 𝕜) ^ 2) *
      ((v : 𝕜) * (((v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹) * ((v : 𝕜) - (v : 𝕜)⁻¹)))⁻¹ =
      ((v : 𝕜) - (v : 𝕜)⁻¹)⁻¹ * ((v : 𝕜) - (v : 𝕜)⁻¹)⁻¹ := by
    field_simp
    ring
  have e2 : ((v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹) * ((v : 𝕜) - (v : 𝕜)⁻¹)⁻¹ =
      ((v : 𝕜) - (v : 𝕜)⁻¹)⁻¹ * ((v : 𝕜) - (v : 𝕜)⁻¹)⁻¹ *
        ((v : 𝕜) ^ 3 + ((v : 𝕜) ^ 3)⁻¹ - ((v : 𝕜) + (v : 𝕜)⁻¹)) := by
    field_simp
    ring
  rw [habiroPTilde_one, habiroPTilde_two, ← mul_assoc (C (1 + (v : 𝕜) ^ 2)), ← C_mul, e1,
    ← mul_assoc (C ((v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹)), ← C_mul, e2]
  simp only [C_mul, C_sub, C_add]
  ring

/-- Where `{2}! ≠ 0`, `P` contains `V₁²`:
`V₁² = (q - q⁻¹)(q - 1) P̃_2' + (q² - q⁻²) P̃_1' + (q + 2 + q⁻¹) P̃_0'` with `q = v²`. -/
theorem X_sq_mem_pSubmodule (v : 𝕜ˣ) (h1 : (v : 𝕜) ^ 2 ≠ 1) (h2 : (v : 𝕜) ^ 4 ≠ 1) :
    (X : 𝕜[X]) ^ 2 ∈ pSubmodule v := by
  have hv : (v : 𝕜) ≠ 0 := v.ne_zero
  have hb : (v : 𝕜) - (v : 𝕜)⁻¹ ≠ 0 := by
    intro h
    apply h1
    field_simp at h
    linear_combination h
  have hc : (v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹ ≠ 0 := by
    intro h
    apply h2
    field_simp at h
    linear_combination h
  have hq := q_mem_qLaurentSubalgebra v
  have hq' := qInv_mem_qLaurentSubalgebra v
  have ha2 : ((v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹) * ((v : 𝕜) ^ 2 - 1) ∈ qLaurentSubalgebra v :=
    mul_mem (sub_mem hq hq') (sub_mem hq (one_mem _))
  have ha1 : ((v : 𝕜) ^ 2) ^ 2 - (((v : 𝕜) ^ 2)⁻¹) ^ 2 ∈ qLaurentSubalgebra v :=
    sub_mem (pow_mem hq 2) (pow_mem hq' 2)
  have ha0 : (v : 𝕜) ^ 2 + (1 + 1) + ((v : 𝕜) ^ 2)⁻¹ ∈ qLaurentSubalgebra v :=
    add_mem (add_mem hq (add_mem (one_mem _) (one_mem _))) hq'
  have e2 : ((v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹) * ((v : 𝕜) ^ 2 - 1) *
      ((v : 𝕜) * (((v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹) * ((v : 𝕜) - (v : 𝕜)⁻¹)))⁻¹ = 1 := by
    field_simp
  have e1 : (((v : 𝕜) ^ 2) ^ 2 - (((v : 𝕜) ^ 2)⁻¹) ^ 2) * ((v : 𝕜) - (v : 𝕜)⁻¹)⁻¹ =
      (v : 𝕜) + (v : 𝕜)⁻¹ + ((v : 𝕜) ^ 3 + ((v : 𝕜) ^ 3)⁻¹) := by
    field_simp
    ring
  have e0 : (v : 𝕜) ^ 2 + (1 + 1) + ((v : 𝕜) ^ 2)⁻¹ = ((v : 𝕜) + (v : 𝕜)⁻¹) ^ 2 := by
    field_simp
    ring
  have key : (X : 𝕜[X]) ^ 2 =
      (⟨_, ha2⟩ : qLaurentSubalgebra v) • habiroPTilde v 2 +
        (⟨_, ha1⟩ : qLaurentSubalgebra v) • habiroPTilde v 1 +
          (⟨_, ha0⟩ : qLaurentSubalgebra v) • habiroPTilde v 0 := by
    simp only [Subalgebra.smul_def, smul_eq_C_mul]
    rw [habiroPTilde_two, habiroPTilde_one, habiroPTilde_zero, ← mul_assoc (C _) (C _), ← C_mul,
      e2, ← mul_assoc (C _) (C _), ← C_mul, e1, e0]
    simp only [C_add, C_pow, C_1]
    ring
  rw [key]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

/-- In the source's setting `P` contains `V₁²`, though not `V₁`. -/
theorem X_sq_mem_pSubmodule_ratFunc : (X : (RatFunc ℚ)[X]) ^ 2 ∈ pSubmodule ratFuncUnit :=
  X_sq_mem_pSubmodule _ (ratFuncX_pow_ne_one (by norm_num)) (ratFuncX_pow_ne_one (by norm_num))

/-- The source's Lemma 8.1: for `v` not a root of unity, as in the source's `ℚ(v)`, `P` is closed
under multiplication, so that it is a `ℤ[q, q⁻¹]`-subalgebra of `R_𝕜`. -/
theorem pSubmodule_mul_mem (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) {p r : 𝕜[X]} (hp : p ∈ pSubmodule v)
    (hr : r ∈ pSubmodule v) : p * r ∈ pSubmodule v :=
  mul_mem_pSubmodule v hv hp hr

/-- The source's remark after (8.1): for `v` not a root of unity, each `P_k` is an ideal of `P`. -/
theorem pFiltration_mul_mem (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) {k : ℕ} {p r : 𝕜[X]}
    (hp : p ∈ pSubmodule v) (hr : r ∈ pFiltration v k) : p * r ∈ pFiltration v k :=
  mul_mem_pFiltration v hv hp hr

/-- For `v` not a root of unity, as in the source's `ℚ(v)`, the terms `P_k` meet in zero alone. -/
theorem iInf_pFiltration (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) : ⨅ k, pFiltration v k = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun p hp => eq_zero_of_mem_pFiltration_of_natDegree_lt v hv
    ((Submodule.mem_iInf _).1 hp (p.natDegree + 1)) (Nat.lt_succ_self _)

/-- For `v` not a root of unity `P̃_n'` is in `P_k` for `k ≤ n` only, so all the inclusions
`P_{k+1} ⊂ P_k` are strict. -/
theorem habiroPTilde_mem_pFiltration_iff (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (k n : ℕ) :
    habiroPTilde v n ∈ pFiltration v k ↔ k ≤ n :=
  ⟨fun h => not_lt.1 fun hn => habiroPTilde_ne_zero v hv n
    (eq_zero_of_mem_pFiltration_of_natDegree_lt v hv h ((natDegree_habiroPTilde_le v n).trans_lt hn)),
    fun h => Submodule.subset_span ⟨n, h, rfl⟩⟩

/-- Outside the source's setting Lemma 8.1, as we formalise it, can fail in Lean: at the root of unity `v = i` in `ℂ`, where
`{2}! = 0` and `P̃_n' = 0` for `n ≥ 2`, the square of `P̃_1' ∈ P` is not in `P`, whose elements
have degree at most `1`. -/
theorem habiroPTilde_one_mul_self_not_mem_pSubmodule_I :
    habiroPTilde (Units.mk0 Complex.I Complex.I_ne_zero) 1 *
        habiroPTilde (Units.mk0 Complex.I Complex.I_ne_zero) 1 ∉
      pSubmodule (Units.mk0 Complex.I Complex.I_ne_zero) := by
  intro h
  have key : ∀ p ∈ pSubmodule (Units.mk0 Complex.I Complex.I_ne_zero), p.coeff 2 = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      rcases n with _ | _ | n
      · rw [habiroPTilde_zero, coeff_one, if_neg (by norm_num)]
      · rw [habiroPTilde_one, coeff_C_mul, coeff_sub, coeff_X, coeff_C]
        norm_num
      · have h0 : balancedFallingProd (Units.mk0 Complex.I Complex.I_ne_zero)
            ((n + 1 + 1 : ℕ) : ℤ) (n + 1 + 1) = 0 := by
          refine Finset.prod_eq_zero (i := n) (Finset.mem_range.2 (by omega)) ?_
          rw [show ((n + 1 + 1 : ℕ) : ℤ) - (n : ℤ) = 2 by push_cast; ring]
          simp [balancedNum, zpow_neg]
        rw [habiroPTilde, habiroPPrime, h0, inv_zero, C_0, zero_mul, mul_zero, coeff_zero]
    | zero => rw [coeff_zero]
    | add x y _ _ hx hy => rw [coeff_add, hx, hy, add_zero]
    | smul a x _ hx =>
      show ((a : ℂ) • x).coeff 2 = 0
      rw [coeff_smul, hx, smul_zero]
  have h2 := key _ h
  rw [habiroPTilde_one, Units.val_mk0] at h2
  have h3 : (C (Complex.I - Complex.I⁻¹)⁻¹ * (X - C (Complex.I + Complex.I⁻¹)) *
      (C (Complex.I - Complex.I⁻¹)⁻¹ * (X - C (Complex.I + Complex.I⁻¹)))).coeff 2 =
      (Complex.I - Complex.I⁻¹)⁻¹ * (Complex.I - Complex.I⁻¹)⁻¹ := by
    rw [show C (Complex.I - Complex.I⁻¹)⁻¹ * (X - C (Complex.I + Complex.I⁻¹)) *
        (C (Complex.I - Complex.I⁻¹)⁻¹ * (X - C (Complex.I + Complex.I⁻¹))) =
        C ((Complex.I - Complex.I⁻¹)⁻¹ * (Complex.I - Complex.I⁻¹)⁻¹) *
          ((X - C (Complex.I + Complex.I⁻¹)) ^ 2) by rw [C_mul]; ring,
      coeff_C_mul, Complex.inv_I, add_neg_cancel, C_0, sub_zero, coeff_X_pow, if_pos rfl, mul_one]
  rw [h3, Complex.inv_I, sub_neg_eq_add] at h2
  have h4 : (Complex.I + Complex.I) ≠ 0 := by
    intro h5
    have := congrArg Complex.im h5
    simp at this
  exact mul_self_ne_zero.2 (inv_ne_zero h4) h2

end QuantumSl2

end
