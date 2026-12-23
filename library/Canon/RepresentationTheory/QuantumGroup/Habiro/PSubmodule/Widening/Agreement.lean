import Canon.RepresentationTheory.QuantumGroup.Habiro.PSubmodule

namespace QuantumSl2

open Polynomial

/-- Helper lemma: `{n}_n = {n}{n-1}⋯{1}`, the way `balancedFallingProd v n n` is built, is the
product `{1}{2}⋯{n}` of the balanced numbers `{i}` for `1 ≤ i ≤ n`, for a unit `v` of any
commutative ring. The source writes `{n}!` directly as such a product.
See more: habiro-unified-wrt, §2.1, unnumbered. -/
theorem balancedFallingProd_self_eq_prod_balancedNum {R : Type*} [CommRing R] (v : Rˣ) (n : ℕ) :
    balancedFallingProd v n n = ∏ i ∈ Finset.Icc 1 n, balancedNum v i := by
  induction n with
  | zero => simp [balancedFallingProd]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih, balancedFallingProd, balancedFallingProd,
      Finset.prod_range_succ']
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    push_cast
    ring_nf

/-- The normaliser `balancedFallingProd v n n` of `P_n'` and `P̃_n'` is the printed
`{n}! = ∏_{i=1}^{n} (v^i - v^{-i})`, for a unit `v` of any commutative ring and every `n ≥ 0`
(for `n = 0` both sides are the empty product `1`). Here `v^{-i}` is written `(v⁻¹)^i`. The
source gives `{n}!` by this product formula and, for `P̃_n'`, uses `P_n' = P_n/{n}!`.
See more: habiro-unified-wrt, §2.1, unnumbered.
See more: habiro-unified-wrt, §8.1, unnumbered. -/
theorem balancedFallingProd_self_eq_prod_Icc {R : Type*} [CommRing R] (v : Rˣ) (n : ℕ) :
    balancedFallingProd v n n =
      ∏ i ∈ Finset.Icc 1 n, ((v : R) ^ i - ((v⁻¹ : Rˣ) : R) ^ i) := by
  rw [balancedFallingProd_self_eq_prod_balancedNum]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [balancedNum, zpow_neg]

/-- Over a field `𝕜`, the setting of `P̃_n'`, the normaliser `balancedFallingProd v n n` is the
printed `∏_{i=1}^{n} (v^i - v^{-i})` with `v^{-i}` an integer power of `v` in `𝕜`. The source
gives `{n}!` by this product formula.
See more: habiro-unified-wrt, §2.1, unnumbered.
See more: habiro-unified-wrt, §8.1, unnumbered. -/
theorem balancedFallingProd_self_eq_prod_Icc_zpow {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (n : ℕ) :
    balancedFallingProd v n n =
      ∏ i ∈ Finset.Icc 1 n, ((v : 𝕜) ^ (i : ℤ) - (v : 𝕜) ^ (-(i : ℤ))) := by
  rw [balancedFallingProd_self_eq_prod_Icc]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [zpow_neg]

/-- `P̃_n'` is the printed `v^{-n(n-1)/2} P_n' = v^{-n(n-1)/2} P_n / {n}!` with
`{n}! = ∏_{i=1}^{n} (v^i - v^{-i})`, for a unit `v` of a field and every `n ≥ 0`; the inverse of
`{n}!` is the field's, so it is `0` when `{n}! = 0`. The source defines `P̃_n'` by this
formula.
See more: habiro-unified-wrt, §8.1, unnumbered. -/
theorem habiroPTilde_eq_printed {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (n : ℕ) :
    habiroPTilde v n = C ((v : 𝕜) ^ (n * (n - 1) / 2))⁻¹ *
      (C (∏ i ∈ Finset.Icc 1 n, ((v : 𝕜) ^ (i : ℤ) - (v : 𝕜) ^ (-(i : ℤ))))⁻¹ *
        habiroP v n) := by
  rw [habiroPTilde, habiroPPrime, balancedFallingProd_self_eq_prod_Icc_zpow]

/-- Helper lemma: over a field, the normaliser `{n}! = balancedFallingProd v n n` of `P_n'` is
nonzero exactly when `v^{2i} ≠ 1` for every `1 ≤ i ≤ n`, since `{i} = v^i - v^{-i}` is
`(v^{2i} - 1) v^{-i}`. The source defines `{n}!` as the product of the `{i}` for `1 ≤ i ≤ n`.
See more: habiro-unified-wrt, §2.1, unnumbered. -/
theorem balancedFallingProd_self_ne_zero_iff {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (n : ℕ) :
    balancedFallingProd v n n ≠ 0 ↔ ∀ i : ℕ, 1 ≤ i → i ≤ n → (v : 𝕜) ^ (2 * i) ≠ 1 := by
  rw [balancedFallingProd_self_eq_prod_Icc, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_Icc, and_imp]
  refine forall_congr' fun i => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  have hv : (v : 𝕜) ≠ 0 := v.ne_zero
  have key : (v : 𝕜) ^ i - ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ i = ((v : 𝕜) ^ (2 * i) - 1) * ((v : 𝕜)⁻¹) ^ i := by
    rw [Units.val_inv_eq_inv_val, sub_mul, one_mul, pow_mul', sq, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hv, one_pow, mul_one]
  rw [key, mul_ne_zero_iff, sub_ne_zero]
  exact and_iff_left (pow_ne_zero _ (inv_ne_zero hv))

/-- `P_n' = P_n / {n}!` on the source's domain: for a unit `v` of a field with `v^{2i} ≠ 1` for
every `1 ≤ i ≤ n` (so that `{n}! ≠ 0`, as in the source's `ℚ(v)`), multiplying `habiroPPrime v n`
by the constant `{n}! = balancedFallingProd v n n` gives back `P_n`. This is the source's
definition of `P_n'` as the quotient of `P_n` by `{n}!`.
See more: habiro-unified-wrt, §8.1, unnumbered. -/
theorem C_balancedFallingProd_mul_habiroPPrime {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (n : ℕ)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → (v : 𝕜) ^ (2 * i) ≠ 1) :
    C (balancedFallingProd v n n) * habiroPPrime v n = habiroP v n := by
  rw [habiroPPrime, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ ((balancedFallingProd_self_ne_zero_iff v n).2 h), C_1, one_mul]

/-- The identity `{n}! · P_n' = P_n`, which the source's `P_n' = P_n/{n}!` asserts, holds for
`habiroPPrime v n` exactly on the source's domain: when `v^{2i} ≠ 1` for every `1 ≤ i ≤ n`. Off
it, `{n}! = 0` and the left side is `0`, while `P_n` is monic.
See more: habiro-unified-wrt, §8.1, unnumbered. -/
theorem C_balancedFallingProd_mul_habiroPPrime_eq_habiroP_iff {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ)
    (n : ℕ) : C (balancedFallingProd v n n) * habiroPPrime v n = habiroP v n ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ n → (v : 𝕜) ^ (2 * i) ≠ 1 := by
  refine ⟨fun hEq => ?_, C_balancedFallingProd_mul_habiroPPrime v n⟩
  rw [← balancedFallingProd_self_ne_zero_iff]
  intro h0
  rw [h0, C_0, zero_mul] at hEq
  exact (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero
    (show habiroP v n = 0 from hEq.symm)

/-- On the source's domain `P_n'` is the unique solution `Q` of `{n}! · Q = P_n`, that is, the
quotient `P_n/{n}!` computed in the source's ring: for a unit `v` of a field with `v^{2i} ≠ 1`
for every `1 ≤ i ≤ n`, `{n}! · Q = P_n` holds exactly when `Q = habiroPPrime v n`.
See more: habiro-unified-wrt, §8.1, unnumbered. -/
theorem C_balancedFallingProd_mul_eq_habiroP_iff {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (n : ℕ)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → (v : 𝕜) ^ (2 * i) ≠ 1) (Q : 𝕜[X]) :
    C (balancedFallingProd v n n) * Q = habiroP v n ↔ Q = habiroPPrime v n := by
  have hC : C (balancedFallingProd v n n) ≠ 0 :=
    C_ne_zero.2 ((balancedFallingProd_self_ne_zero_iff v n).2 h)
  rw [← C_balancedFallingProd_mul_habiroPPrime v n h]
  exact mul_right_inj' hC

/-- `P_n' = P_n / {n}!` for `v` of infinite order, the regime of the source's `ℚ(v)`: then
`{n}! · P_n' = P_n` for every `n ≥ 0`.
See more: habiro-unified-wrt, §8.1, unnumbered. -/
theorem C_balancedFallingProd_mul_habiroPPrime_of_not_isOfFinOrder {𝕜 : Type*} [Field 𝕜]
    (v : 𝕜ˣ) (hv : ¬ IsOfFinOrder v) (n : ℕ) :
    C (balancedFallingProd v n n) * habiroPPrime v n = habiroP v n := by
  refine C_balancedFallingProd_mul_habiroPPrime v n fun i hi _ h1 => hv ?_
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * i, by omega, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, h1, Units.val_one]

/-- The division `P_n / {n}!` read in `𝕜[X]` with the field's `a⁻¹` (so `0⁻¹ = 0`):
`habiroPPrime v n` is `P_n` divided by the constant `∏_{i=1}^{n} (v^i - v^{-i})`, for every unit
`v` of a field and every `n ≥ 0`. This combines the source's definition of `{n}!` with its
definition of `P_n'` as `P_n/{n}!`.
See more: habiro-unified-wrt, §2.1, unnumbered.
See more: habiro-unified-wrt, §8.1, unnumbered. -/
theorem habiroPPrime_eq_habiroP_div_C {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (n : ℕ) :
    habiroPPrime v n =
      habiroP v n / C (∏ i ∈ Finset.Icc 1 n, ((v : 𝕜) ^ (i : ℤ) - (v : 𝕜) ^ (-(i : ℤ)))) := by
  rw [habiroPPrime, div_C, mul_comm, balancedFallingProd_self_eq_prod_Icc_zpow]

/-- Off the source's domain: if `v^{2j} = 1` for some `1 ≤ j ≤ n` (for instance `v = 1`, `n = 1`),
then `{n}! = 0` and `habiroPPrime v n` takes the value `0`, which the source never uses. The
source defines `P_n' = P_n/{n}!` only over `ℚ(v)`, where `{n}! ≠ 0`.
See more: habiro-unified-wrt, §8.1, unnumbered. -/
theorem habiroPPrime_eq_zero_of_pow_eq_one {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) {n j : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (h : (v : 𝕜) ^ (2 * j) = 1) : habiroPPrime v n = 0 := by
  have h0 : balancedFallingProd v n n = 0 :=
    not_not.1 fun hne => (balancedFallingProd_self_ne_zero_iff v n).1 hne j hj hjn h
  rw [habiroPPrime, h0, inv_zero, C_0, zero_mul]

end QuantumSl2
