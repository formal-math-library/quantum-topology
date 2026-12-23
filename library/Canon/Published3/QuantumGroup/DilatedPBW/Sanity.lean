/-
Tests of the rescaled PBW monomials of the De Concini–Procesi form of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumGroup.PBW
import Canon.Lemmas.QuantumGroup.PBW.DividedBasis
import Canon.Lemmas.QuantumGroup.PBW.Theorem
import Canon.Lemmas.QuantumGroup.ParameterOne
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.SerreLadder
import Canon.Published3.QuantumGroup.DilatedPBW

/-!
# Tests of the elements `(q; q)_n E^(n)` and `(q; q)_n F^(n)`

* For a simple reflection they are `(1 - q_i) E_i` in degree one and `v_i (1 - q_i) ^ 2 E_i ^ 2` in
  degree two.
* In general they are, up to a power of `v`, the ordered monomials in the elements `(1 - q_r) E_r`
  and `(1 - q_r) F_r` that generate the De Concini–Procesi form.
* For a longest reduced word they are bases of the two halves of the quantum group.
-/

namespace Published3.PBW.DilatedSanity

open QuantumGroup

/-- `(x²; x²)_m = x ^ (m choose 2) (1 - x²) ^ m [m]_x!`. -/
theorem qPochhammerSelf_sq {R : Type*} [CommRing R] (x : Rˣ) (m : ℕ) :
    qPochhammerSelf ((x ^ 2 : Rˣ) : R) m =
      (x : R) ^ m.choose 2 * (1 - (x : R) ^ 2) ^ m * qFactorial x m := by
  induction m with
  | zero => simp [qPochhammerSelf, qFactorial_zero]
  | succ m ih =>
    have h1 : qPochhammerSelf ((x ^ 2 : Rˣ) : R) (m + 1) =
        qPochhammerSelf ((x ^ 2 : Rˣ) : R) m * (1 - ((x ^ 2 : Rˣ) : R) ^ (m + 1)) :=
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 m) _
    have h2 := sub_inv_mul_qInt x ((m : ℤ) + 1)
    have hx : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := x.mul_inv
    have e1 : ((x ^ ((m : ℤ) + 1) : Rˣ) : R) = (x : R) ^ (m + 1) := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]; norm_cast
    have e2 : ((x ^ (-((m : ℤ) + 1)) : Rˣ) : R) = ((x⁻¹ : Rˣ) : R) ^ (m + 1) := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, inv_zpow, zpow_neg]; norm_cast
    have e3 : (x : R) ^ (m + 1) * ((x⁻¹ : Rˣ) : R) ^ (m + 1) = 1 := by
      rw [← mul_pow, hx, one_pow]
    have h3 : 1 - ((x ^ 2 : Rˣ) : R) ^ (m + 1) =
        (x : R) ^ m * (1 - (x : R) ^ 2) * qInt x ((m : ℤ) + 1) := by
      rw [e1, e2] at h2
      rw [Units.val_pow_eq_pow_val]
      linear_combination (x : R) ^ (m + 1) * h2 - e3 + (x : R) ^ m * qInt x ((m : ℤ) + 1) * hx
    rw [h1, ih, qFactorial_succ, h3, Nat.choose_succ_succ' m 1, Nat.choose_one_right, pow_add,
      pow_succ (1 - (x : R) ^ 2)]
    ring

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] (v : kˣ) (C : CartanDatum I)

/-- Example: for a simple reflection and the exponent `1` the element is `(1 - q_i) E_i`, with
`q_i = v ^ (2 d_i)`. -/
theorem dilatedPosMonomial_singleton_one (i : I) :
    dilatedPosMonomial k v C [i] (fun _ => 1) =
      (1 - (v : k) ^ (2 * C.d i)) • Uq.E k v (RootDatum.rootLattice C) i := by
  have h : Uq.posDividedMonomial k v C [i] (fun _ => 1) =
      dividedPowerB (v ^ C.d i) (Uq.E k v (RootDatum.rootLattice C) i) 1 :=
    pbwDividedE_singleton v C _ _ _ _ i (fun _ => 1)
  rw [dilatedPosMonomial, h, dividedPowerB, qFactorial_one, Ring.inverse_one, one_smul, pow_one]
  simp [qPochhammerSelf, ← pow_mul, mul_comm]

/-- Example: for a simple reflection and the exponent `1` the element is `(1 - q_i) F_i`, with
`q_i = v ^ (2 d_i)`. -/
theorem dilatedNegMonomial_singleton_one (i : I) :
    dilatedNegMonomial k v C [i] (fun _ => 1) =
      (1 - (v : k) ^ (2 * C.d i)) • Uq.F k v (RootDatum.rootLattice C) i := by
  have h : Uq.negDividedMonomial k v C [i] (fun _ => 1) =
      dividedPowerB (v ^ C.d i) (Uq.F k v (RootDatum.rootLattice C) i) 1 :=
    pbwDividedF_singleton v C _ _ _ _ i (fun _ => 1)
  rw [dilatedNegMonomial, h, dividedPowerB, qFactorial_one, Ring.inverse_one, one_smul, pow_one]
  simp [qPochhammerSelf, ← pow_mul, mul_comm]

/-- Value: for the exponent `0` the elements are `1`. -/
theorem dilated_zero (w : List I) :
    dilatedPosMonomial k v C w 0 = 1 ∧ dilatedNegMonomial k v C w 0 = 1 := by
  have h : ∀ l : List (Uq k v (RootDatum.rootLattice C)), (∀ x ∈ l, x = 1) → l.prod = 1 :=
    fun l hl => List.prod_eq_one hl
  constructor
  · rw [dilatedPosMonomial, Uq.posDividedMonomial, h]
    · simp [qPochhammerSelf]
    · simp [dividedPowerB]
  · rw [dilatedNegMonomial, Uq.negDividedMonomial, h]
    · simp [qPochhammerSelf]
    · simp [dividedPowerB]

omit [DecidableEq I] in
/-- The scalar that compares `(q; q)_n` with the quantum factorials of `n`. -/
theorem prod_qPochhammerSelf_mul (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (w : List I)
    (n : Fin w.length → ℕ) :
    (∏ r, qPochhammerSelf (((v ^ C.d (w.get r)) ^ 2 : kˣ) : k) (n r)) *
        ∏ r, Ring.inverse (qFactorial (v ^ C.d (w.get r)) (n r)) =
      (∏ r, ((v : k) ^ C.d (w.get r)) ^ (n r).choose 2) *
        ∏ r, (1 - (v : k) ^ (2 * C.d (w.get r))) ^ n r := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h : qFactorial (v ^ C.d (w.get r)) (n r) ≠ 0 := by
    refine KBinomial.qFactorial_ne_zero (fun m hm => ?_) _
    rw [← pow_mul]
    exact hv _ (mul_ne_zero (C.d_pos _).ne' hm)
  rw [qPochhammerSelf_sq, Ring.inverse_eq_inv', mul_inv_cancel_right₀ h,
    Units.val_pow_eq_pow_val, ← pow_mul _ _ 2, mul_comm 2]

/-- Property: for `v` not a root of unity, `(q; q)_n E^(n)` is the ordered monomial of exponent `n`
in the elements `(1 - q_r) E_r`, up to the unit `∏ r, v_r ^ (n_r (n_r - 1) / 2)`. -/
theorem dilatedPosMonomial_eq (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (w : List I)
    (n : Fin w.length → ℕ) :
    dilatedPosMonomial k v C w n =
      (∏ r, ((v : k) ^ C.d (w.get r)) ^ (n r).choose 2) •
        (List.ofFn fun r => ((1 - (v : k) ^ (2 * C.d (w.get r))) •
          Uq.posRootVector k v C w r) ^ n r).reverse.prod := by
  simp only [dilatedPosMonomial, Uq.posDividedMonomial, dividedPowerB, smul_pow,
    prod_reverse_ofFn_smul, smul_smul, prod_qPochhammerSelf_mul v C hv]

/-- Property: for `v` not a root of unity, `(q; q)_n F^(n)` is the ordered monomial of exponent `n`
in the elements `(1 - q_r) F_r`, up to the unit `∏ r, v_r ^ (n_r (n_r - 1) / 2)`. -/
theorem dilatedNegMonomial_eq (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (w : List I)
    (n : Fin w.length → ℕ) :
    dilatedNegMonomial k v C w n =
      (∏ r, ((v : k) ^ C.d (w.get r)) ^ (n r).choose 2) •
        (List.ofFn fun r => ((1 - (v : k) ^ (2 * C.d (w.get r))) •
          Uq.negRootVector k v C w r) ^ n r).reverse.prod := by
  simp only [dilatedNegMonomial, Uq.negDividedMonomial, dividedPowerB, smul_pow,
    prod_reverse_ofFn_smul, smul_smul, prod_qPochhammerSelf_mul v C hv]

/-- Example: for a simple reflection and the exponent `2` the element is
`v_i (1 - q_i) ^ 2 E_i ^ 2`. -/
theorem dilatedPosMonomial_singleton_two (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (i : I) :
    dilatedPosMonomial k v C [i] (fun _ => 2) =
      ((v : k) ^ C.d i * (1 - (v : k) ^ (2 * C.d i)) ^ 2) •
        Uq.E k v (RootDatum.rootLattice C) i ^ 2 := by
  rw [dilatedPosMonomial_eq v C hv]
  simp [smul_pow, smul_smul, Uq.posRootVector_singleton]

/-- Property: for `v` not a root of unity and a reduced word of the longest element, the elements
`(q; q)_n E^(n)` are a basis of `U⁺`, and the elements `(q; q)_n F^(n)` a basis of `U⁻`. -/
theorem linearIndependent_dilated [Fintype I] (hC : C.IsFiniteType)
    (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w) :
    (LinearIndependent k (dilatedPosMonomial k v C w) ∧
        Submodule.span k (Set.range (dilatedPosMonomial k v C w)) =
          Subalgebra.toSubmodule (Uq.posPart k v (RootDatum.rootLattice C))) ∧
      LinearIndependent k (dilatedNegMonomial k v C w) ∧
        Submodule.span k (Set.range (dilatedNegMonomial k v C w)) =
          Subalgebra.toSubmodule (Uq.negPart k v (RootDatum.rootLattice C)) := by
  obtain ⟨-, -, ⟨hE, hE'⟩, hF, hF'⟩ := Uq.linearIndependent_pbwMonomial (k := k) hC hv hw
  have hc : ∀ n : Fin w.length → ℕ, (∏ r, ((v : k) ^ C.d (w.get r)) ^ (n r).choose 2) *
      ∏ r, (1 - (v : k) ^ (2 * C.d (w.get r))) ^ n r ≠ 0 := by
    intro n
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (pow_ne_zero _
      v.ne_zero)) (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ ?_)
    intro h
    exact hv _ (mul_ne_zero two_ne_zero (C.d_pos (w.get r)).ne')
      (Units.ext ((Units.val_pow_eq_pow_val _ _).trans (sub_eq_zero.mp h).symm))
  have h1 := linearIndependent_and_span_of_eq_smul (y := dilatedPosMonomial k v C w) _ hc
    (fun n => by
      simp only [dilatedPosMonomial, Uq.posDividedMonomial, dividedPowerB,
        prod_reverse_ofFn_smul, smul_smul, prod_qPochhammerSelf_mul v C hv]
      rfl) hE
  have h2 := linearIndependent_and_span_of_eq_smul (y := dilatedNegMonomial k v C w) _ hc
    (fun n => by
      simp only [dilatedNegMonomial, Uq.negDividedMonomial, dividedPowerB,
        prod_reverse_ofFn_smul, smul_smul, prod_qPochhammerSelf_mul v C hv]
      rfl) hF
  exact ⟨⟨h1.1, h1.2.trans hE'⟩, h2.1, h2.2.trans hF'⟩

/-- Non-example: the element is not the monomial `E^(n)` itself; at `v = 2` and for `𝔰𝔩₂`,
`(q; q)_1 E^(1) = -3 E`. -/
theorem dilatedPosMonomial_ne :
    dilatedPosMonomial ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 1) [0] (fun _ => 1) ≠
      Uq.E ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 := by
  rw [dilatedPosMonomial_singleton_one]
  intro h
  have h0 : Uq.E ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ≠
      0 := by
    simpa using Uq.pow_E_ne_zero (k := ℚ) (q := Units.mk0 2 two_ne_zero)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 1
  have h1 := smul_left_injective ℚ h0 (h.trans (one_smul ℚ _).symm)
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  norm_num [hd] at h1

end Published3.PBW.DilatedSanity
