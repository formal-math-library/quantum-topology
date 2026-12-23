import Canon.QHolonomic.OneVariable
import Canon.Lemmas.QHolonomic.Action
import Mathlib

/-!
# Tests for `q`-holonomic functions of one variable

* The subring `ℤ[q, q⁻¹]` of `ℤ[T;T⁻¹]`: the power `T ^ k` lies in it exactly when `4` divides
  `k`, so it contains `q`, `q⁻¹` and not `T = q ^ (1 / 4)`; the powers of `q` are pairwise
  distinct.
* A function is `q`-holonomic exactly when some nonzero operator kills it.
* Functions that are `q`-holonomic: the zero function, the constant functions, `q ^ n`,
  `q ^ (n ^ 2)`, and `q ^ (n / 4) = T ^ n`, with the recursions `E - 1`, `E - q`, `E - q Q ^ 2`
  and `E ^ 4 - q`; a `q`-holonomic function times a fixed Laurent polynomial.
* A function that is not: the indicator function of the powers of two.
* For a function with values in `ℤ[q, q⁻¹]` the condition is that its recursion ideal for these
  values is not zero.
* The coefficients of the operators include `q⁻¹`: the function `q ^ (-n)` is `q`-holonomic with
  the recursion `E - q⁻¹`, of order one and leading coefficient `1`.
-/

namespace QHolonomic

open LaurentPolynomial QWeylAlgebra

/-! ### The subring `ℤ[q, q⁻¹]` -/

/-- The element `q` is `T ^ 4`. -/
theorem coe_fourthPower : (fourthPower : ℤ[T;T⁻¹]) = T 4 := rfl

/-- The ring map `ℤ[T;T⁻¹] → ℂ` that sends `T` to the eighth root of unity `e ^ (π i / 4)` sends
the subring `ℤ[q, q⁻¹]` into the integers. -/
theorem eval₂_mem_range_of_mem {p : ℤ[T;T⁻¹]} (hp : p ∈ fourthPowerSubring) :
    eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) (Complex.exp_ne_zero _)) p ∈
      (Int.castRingHom ℂ).range := by
  have h : fourthPowerSubring ≤ (Int.castRingHom ℂ).range.comap
      (eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) (Complex.exp_ne_zero _))) := by
    unfold fourthPowerSubring
    rw [Subring.closure_le]
    rintro _ ⟨k, rfl⟩
    have h1 : ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) * Complex.I) = Real.pi * Complex.I := by
      push_cast; ring
    have h2 : eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) (Complex.exp_ne_zero _))
        (T (4 * k)) = (-1 : ℂ) ^ k := by
      rw [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_mul, zpow_ofNat,
        ← Complex.exp_nat_mul, h1, Complex.exp_pi_mul_I]
    change eval₂ _ _ (T (4 * k)) ∈ (Int.castRingHom ℂ).range
    rw [h2]
    rcases Int.even_or_odd k with hk | hk
    · exact ⟨1, by rw [hk.neg_one_zpow]; simp⟩
    · exact ⟨-1, by rw [hk.neg_one_zpow]; simp⟩
  exact h hp

/-- The power `T ^ k` lies in `ℤ[q, q⁻¹]` exactly when `4` divides `k`: the subring contains
`q = T ^ 4` and `q⁻¹ = T ^ (-4)`, and does not contain `T = q ^ (1 / 4)`. -/
theorem T_mem_fourthPowerSubring_iff (k : ℤ) :
    (T k : ℤ[T;T⁻¹]) ∈ fourthPowerSubring ↔ (4 : ℤ) ∣ k := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := eval₂_mem_range_of_mem h
    rw [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.exp_int_mul] at hm
    have h2 := congrArg Complex.im hm
    have h3 : (k : ℂ) * ((Real.pi / 4 : ℝ) * Complex.I) = ((k * (Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h3, Complex.exp_ofReal_mul_I_im] at h2
    simp only [Int.coe_castRingHom, Complex.intCast_im] at h2
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h2.symm
    refine ⟨n, ?_⟩
    have h4 : (k : ℝ) = 4 * n := by
      have hpi := Real.pi_ne_zero
      field_simp at hn
      linarith
    exact_mod_cast h4
  · rintro ⟨n, rfl⟩
    exact Subring.subset_closure ⟨n, rfl⟩

/-- `T = q ^ (1 / 4)` is not in `ℤ[q, q⁻¹]`. -/
theorem T_one_notMem_fourthPowerSubring : (T 1 : ℤ[T;T⁻¹]) ∉ fourthPowerSubring := by
  rw [T_mem_fourthPowerSubring_iff]
  norm_num

/-- The powers of `q` are pairwise distinct. -/
theorem fourthPower_pow_injective : Function.Injective fun n : ℕ => fourthPower ^ n := by
  intro m n h
  have h1 : (T 4 : ℤ[T;T⁻¹]) ^ m = T 4 ^ n := congrArg Subtype.val h
  rw [T_pow, T_pow] at h1
  have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff ((m : ℤ) * 4)) h1
  simp only [T_apply, if_true] at h2
  by_contra hne
  rw [if_neg] at h2
  · exact one_ne_zero h2
  · intro h3
    apply hne
    have : (n : ℤ) = m := by linarith
    exact_mod_cast this.symm

/-! ### Operators that kill a function -/

/-- A function is `q`-holonomic exactly when some nonzero operator of the `q`-Weyl algebra over
`ℤ[q, q⁻¹]` sends it to zero. -/
theorem isQHolonomicFunction_iff_exists (f : ℕ → ℤ[T;T⁻¹]) :
    IsQHolonomicFunction f ↔ ∃ P : QWeylAlgebra fourthPowerSubring fourthPower Unit,
      P ≠ 0 ∧ toEnd ℤ[T;T⁻¹] fourthPower P (fun n : Unit → ℕ => f (n ())) = 0 := by
  unfold IsQHolonomicFunction
  rw [Submodule.ne_bot_iff]
  exact ⟨fun ⟨P, hP, h0⟩ => ⟨P, h0, hP⟩, fun ⟨P, h0, hP⟩ => ⟨P, hP, h0⟩⟩

/-- An operator that does not act as zero on some function is not zero. -/
theorem ne_zero_of_toEnd_ne_zero {P : QWeylAlgebra fourthPowerSubring fourthPower Unit}
    (g : (Unit → ℕ) → ℤ[T;T⁻¹]) (h : toEnd ℤ[T;T⁻¹] fourthPower P g ≠ 0) : P ≠ 0 := by
  rintro rfl
  exact h (by rw [map_zero, LinearMap.zero_apply])

/-- `T ^ 4 ≠ 1` in `ℤ[T;T⁻¹]`. -/
theorem T_four_ne_one : (T 4 : ℤ[T;T⁻¹]) ≠ 1 := by
  intro h
  rw [← T_zero] at h
  have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 4) h
  simp only [T_apply] at h2
  norm_num at h2

/-- The operator `E - 1` is not zero. -/
theorem E_sub_one_ne_zero :
    (E fourthPower () - 1 : QWeylAlgebra fourthPowerSubring fourthPower Unit) ≠ 0 := by
  apply ne_zero_of_toEnd_ne_zero fun n => T (4 * (n () : ℤ))
  intro h
  have h1 := congrFun h 0
  rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, toEnd_E_apply] at h1
  simp only [Module.End.one_apply, Pi.add_apply, Pi.zero_apply, Pi.single_eq_same, zero_add,
    Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, T_zero, sub_eq_zero] at h1
  exact T_four_ne_one h1

/-! ### Functions that are `q`-holonomic -/

/-- The zero function is `q`-holonomic. -/
theorem isQHolonomicFunction_zero : IsQHolonomicFunction fun _ => 0 := by
  rw [isQHolonomicFunction_iff_exists]
  refine ⟨_, E_sub_one_ne_zero, ?_⟩
  have h : (fun _ : Unit → ℕ => (0 : ℤ[T;T⁻¹])) = 0 := rfl
  rw [h, map_zero]

/-- Every constant function is `q`-holonomic: it satisfies `f (n + 1) = f n`. -/
theorem isQHolonomicFunction_const (c : ℤ[T;T⁻¹]) : IsQHolonomicFunction fun _ => c := by
  rw [isQHolonomicFunction_iff_exists]
  refine ⟨_, E_sub_one_ne_zero, ?_⟩
  funext n
  rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, toEnd_E_apply]
  simp

/-- The function `q ^ n = T ^ (4 n)` is `q`-holonomic: it satisfies `f (n + 1) = q f n`, so the
operator `E - q` kills it. -/
theorem isQHolonomicFunction_q_pow : IsQHolonomicFunction fun n => T (4 * (n : ℤ)) := by
  rw [isQHolonomicFunction_iff_exists]
  refine ⟨E fourthPower () - algebraMap fourthPowerSubring _ fourthPower, ?_, ?_⟩
  · apply ne_zero_of_toEnd_ne_zero fun _ => 1
    intro h
    have h1 := congrFun h 0
    rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Pi.sub_apply, toEnd_E_apply] at h1
    simp only [Module.algebraMap_end_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero] at h1
    apply T_four_ne_one
    have h2 : fourthPower • (1 : ℤ[T;T⁻¹]) = T 4 := mul_one _
    rw [h2] at h1
    exact h1.symm
  · funext n
    rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Pi.sub_apply, toEnd_E_apply]
    simp only [Module.algebraMap_end_apply, Pi.smul_apply, Pi.add_apply, Pi.single_eq_same,
      Pi.zero_apply, sub_eq_zero]
    change T (4 * ((n () + 1 : ℕ) : ℤ)) = T 4 * T (4 * (n () : ℤ))
    rw [← T_add]
    congr 1
    push_cast
    ring

/-- The function `q ^ (n ^ 2) = T ^ (4 n ^ 2)` is `q`-holonomic: it satisfies
`f (n + 1) = q (q ^ n) ^ 2 f n`, so the operator `E - q Q ^ 2` kills it. -/
theorem isQHolonomicFunction_q_pow_sq : IsQHolonomicFunction fun n => T (4 * (n : ℤ) ^ 2) := by
  rw [isQHolonomicFunction_iff_exists]
  refine ⟨E fourthPower () - fourthPower • Q fourthPower () ^ 2, ?_, ?_⟩
  · apply ne_zero_of_toEnd_ne_zero fun _ => 1
    intro h
    have h1 := congrFun h 0
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply,
      toEnd_E_apply, toEnd_Q_pow_apply] at h1
    simp only [Pi.zero_apply, mul_zero, pow_zero, one_smul, sub_eq_zero] at h1
    apply T_four_ne_one
    have h2 : fourthPower • (1 : ℤ[T;T⁻¹]) = T 4 := mul_one _
    rw [h2] at h1
    exact h1.symm
  · funext n
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply,
      toEnd_E_apply, toEnd_Q_pow_apply]
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, sub_eq_zero]
    change T (4 * ((n () + 1 : ℕ) : ℤ) ^ 2) =
      T 4 * ((T 4 : ℤ[T;T⁻¹]) ^ (2 * n ()) * T (4 * (n () : ℤ) ^ 2))
    rw [T_pow, ← T_add, ← T_add]
    congr 1
    push_cast
    ring

/-- The function `q ^ (n / 4) = T ^ n`, whose values are not in `ℤ[q, q⁻¹]`, is `q`-holonomic:
it satisfies `f (n + 4) = q f n`, so the operator `E ^ 4 - q` kills it. -/
theorem isQHolonomicFunction_T_pow : IsQHolonomicFunction fun n => T (n : ℤ) := by
  rw [isQHolonomicFunction_iff_exists]
  refine ⟨E fourthPower () ^ 4 - algebraMap fourthPowerSubring _ fourthPower, ?_, ?_⟩
  · apply ne_zero_of_toEnd_ne_zero fun _ => 1
    intro h
    have h1 := congrFun h 0
    rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Pi.sub_apply, toEnd_E_pow_apply] at h1
    simp only [Module.algebraMap_end_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero] at h1
    apply T_four_ne_one
    have h2 : fourthPower • (1 : ℤ[T;T⁻¹]) = T 4 := mul_one _
    rw [h2] at h1
    exact h1.symm
  · funext n
    rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Pi.sub_apply, toEnd_E_pow_apply]
    simp only [Module.algebraMap_end_apply, Pi.smul_apply, Pi.add_apply, Pi.single_eq_same,
      Pi.zero_apply, sub_eq_zero]
    change T ((n () + 4 : ℕ) : ℤ) = T 4 * T (n () : ℤ)
    rw [← T_add]
    congr 1
    push_cast
    ring

/-- A `q`-holonomic function multiplied by a fixed Laurent polynomial in `q ^ (1 / 4)` is
`q`-holonomic. -/
theorem IsQHolonomicFunction.const_mul {f : ℕ → ℤ[T;T⁻¹]} (hf : IsQHolonomicFunction f)
    (c : ℤ[T;T⁻¹]) : IsQHolonomicFunction fun n => c * f n := by
  unfold IsQHolonomicFunction at hf ⊢
  intro h
  apply hf
  have hle := recursionIdeal_le_comp (q := fourthPower)
    ((LinearMap.mulLeft ℤ[T;T⁻¹] c).restrictScalars fourthPowerSubring)
    (fun n : Unit → ℕ => f (n ()))
  exact eq_bot_iff.mpr (hle.trans (le_of_eq h))

/-! ### A function that is not `q`-holonomic -/

/-- The indicator function of the powers of two is not `q`-holonomic: no nonzero operator kills
it. -/
theorem not_isQHolonomicFunction_indicator :
    ¬ IsQHolonomicFunction (Set.indicator {n : ℕ | ∃ k : ℕ, n = 2 ^ k} fun _ => 1) := by
  unfold IsQHolonomicFunction
  rw [not_not]
  have h := recursionIdeal_indicator_pow_two (ι := Unit) fourthPower_pow_injective
  have h2 := recursionIdeal_comp_of_injective (q := fourthPower)
    (Algebra.linearMap fourthPowerSubring ℤ[T;T⁻¹]) Subtype.val_injective
    (Set.indicator {n : Unit → ℕ | ∃ k : ℕ, n default = 2 ^ k} fun _ => (1 : fourthPowerSubring))
  rw [h] at h2
  rw [← h2]
  congr 1
  funext n
  by_cases hn : ∃ k : ℕ, n () = 2 ^ k
  · rw [Set.indicator_of_mem (show n () ∈ {n : ℕ | ∃ k : ℕ, n = 2 ^ k} from hn),
      Set.indicator_of_mem (show n ∈ {n : Unit → ℕ | ∃ k : ℕ, n default = 2 ^ k} from hn)]
    rfl
  · rw [Set.indicator_of_notMem (show n () ∉ {n : ℕ | ∃ k : ℕ, n = 2 ^ k} from hn),
      Set.indicator_of_notMem (show n ∉ {n : Unit → ℕ | ∃ k : ℕ, n default = 2 ^ k} from hn)]
    rfl

/-! ### Functions with values in `ℤ[q, q⁻¹]` -/

/-- For a function with values in `ℤ[q, q⁻¹]` the notion is the one for these values: the
function is `q`-holonomic exactly when its recursion ideal, for the action on the functions with
values in `ℤ[q, q⁻¹]`, is not zero. -/
theorem isQHolonomicFunction_coe_iff (g : ℕ → fourthPowerSubring) :
    IsQHolonomicFunction (fun n => (g n : ℤ[T;T⁻¹])) ↔
      recursionIdeal fourthPower (fun n : Unit → ℕ => g (n ())) ≠ ⊥ := by
  unfold IsQHolonomicFunction
  have h := recursionIdeal_comp_of_injective (q := fourthPower)
    (Algebra.linearMap fourthPowerSubring ℤ[T;T⁻¹]) Subtype.val_injective
    (fun n : Unit → ℕ => g (n ()))
  rw [← h]
  rfl

/-! ### The ring of coefficients contains `q⁻¹` -/

/-- The function `q ^ (-n) = T ^ (-4 n)` is `q`-holonomic, with a recursion of order one whose
leading coefficient is `1`: for some `c` in the ring of coefficients `ℤ[q, q⁻¹]`, namely
`c = q⁻¹`, the operator `E - c` lies in its recursion ideal, `f (n + 1) = q⁻¹ f n`. -/
theorem isQHolonomicFunction_q_neg_pow :
    IsQHolonomicFunction (fun n => T (-4 * (n : ℤ))) ∧
      ∃ c : fourthPowerSubring,
        E fourthPower () - algebraMap fourthPowerSubring
            (QWeylAlgebra fourthPowerSubring fourthPower Unit) c ∈
          recursionIdeal fourthPower (fun n : Unit → ℕ => (T (-4 * (n () : ℤ)) : ℤ[T;T⁻¹])) := by
  have hc : (T (-4) : ℤ[T;T⁻¹]) ∈ fourthPowerSubring := Subring.subset_closure ⟨-1, rfl⟩
  have hmem : E fourthPower () - algebraMap fourthPowerSubring
      (QWeylAlgebra fourthPowerSubring fourthPower Unit) ⟨T (-4), hc⟩ ∈
      recursionIdeal fourthPower (fun n : Unit → ℕ => (T (-4 * (n () : ℤ)) : ℤ[T;T⁻¹])) := by
    rw [mem_recursionIdeal]
    funext n
    rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Pi.sub_apply, toEnd_E_apply]
    simp only [Module.algebraMap_end_apply, Pi.smul_apply, Pi.add_apply, Pi.single_eq_same,
      Pi.zero_apply, sub_eq_zero]
    change T (-4 * ((n () + 1 : ℕ) : ℤ)) = T (-4) * T (-4 * (n () : ℤ))
    rw [← T_add]
    congr 1
    push_cast
    ring
  refine ⟨?_, _, hmem⟩
  rw [isQHolonomicFunction_iff_exists]
  refine ⟨_, ?_, hmem⟩
  apply ne_zero_of_toEnd_ne_zero fun _ => 1
  intro h
  have h1 := congrFun h 0
  rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Pi.sub_apply, toEnd_E_apply] at h1
  simp only [Module.algebraMap_end_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero] at h1
  have h2 : (⟨T (-4), hc⟩ : fourthPowerSubring) • (1 : ℤ[T;T⁻¹]) = T (-4) := mul_one _
  rw [h2, ← T_zero] at h1
  have h3 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 0) h1
  simp only [T_apply] at h3
  norm_num at h3

end QHolonomic
