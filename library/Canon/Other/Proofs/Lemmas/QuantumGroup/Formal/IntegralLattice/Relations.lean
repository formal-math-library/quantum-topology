import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalSymmetry
import Canon.Other.Proofs.Lemmas.QuantumGroup.QCommutatorPower
import Canon.Other.Proofs.Lemmas.QuantumGroup.QCommutingPower
import Canon.Other.Proofs.Lemmas.QuantumGroup.Serre

/-!
# Divided powers in `U_ℏ`

The quantum Serre relations as iterated q-commutators, the expansion of the powers of the top
iterated q-commutator in divided powers, and the divided powers of `F_i K_i` and `K_i⁻¹ E_i`: the
values needed for the symmetries, the antipode and the comultiplication on the integral form.

## Main statements

* `Canon.FormalQuantumGroup.qCommIter_E_eq_zero`, `qCommIter_F_eq_zero`: the Serre relations.
* `Canon.FormalQuantumGroup.invFactorial_smul_qCommIter_pow`: the expansion.
* `Canon.FormalQuantumGroup.invFactorial_smul_add_pow`: divided powers of a sum.
* `Canon.FormalQuantumGroup.invFactorial_smul_F_mul_K_pow`,
  `invFactorial_smul_K_mul_E_pow`.
-/

open PowerSeries
open Finsupp (single)

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

variable (d) in
/-- The quantum factorials at `q_i` are units. -/
theorem isUnit_qFactorial_q (i : I) (n : ℕ) : IsUnit (qFactorial (q d i) n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_qFactorial, Classical.constantCoeff_q,
    qFactorial_unit_one, ← map_natCast (algebraMap ℚ k)]
  exact (isUnit_iff_ne_zero.2 (by exact_mod_cast n.factorial_ne_zero)).map _

variable (d) in
/-- `invFactorial` inverts the quantum factorial. -/
theorem invFactorial_mul_qFactorial (i : I) (n : ℕ) :
    invFactorial d i n * qFactorial (q d i) n = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_qFactorial_q d i n)

variable (d) in
/-- The Gaussian binomial in inverse factorials. -/
theorem invFactorial_mul_qBinom (i : I) {n s : ℕ} (hs : s ≤ n) :
    invFactorial d i n * qBinom (q d i) n s = invFactorial d i (n - s) * invFactorial d i s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_sub_cancel_left, ← (isUnit_qFactorial_q d i t).mul_left_inj,
    ← (isUnit_qFactorial_q d i s).mul_left_inj]
  linear_combination invFactorial d i (s + t) * qBinom_mul_qFactorial (q d i) s t +
    invFactorial_mul_qFactorial d i (s + t) -
    invFactorial d i t * qFactorial (q d i) t * invFactorial_mul_qFactorial d i s -
    invFactorial_mul_qFactorial d i t

/-- The Serre relation of the `E`s as an iterated q-commutator. -/
theorem qCommIter_E_eq_zero {i j : I} (hij : i ≠ j) (h : a i j ≤ 0) :
    qCommIter (q d i) (a i j) (E a d i) (E a d j) (1 - a i j).toNat = 0 := by
  have e := (mk_eq_mk_iff (a := a) (d := d)).2 (show _ - 0 ∈ HAdic.closedSpan {z | Rel d a z} by
    rw [sub_zero]; exact HAdic.subset_closedSpan _ (Rel.serre_E i j hij))
  rw [map_zero] at e
  exact (map_serre d a (mk a d).toRingHom (fun _ => rfl) _ h).symm.trans e

/-- The Serre relation of the `F`s as an iterated q-commutator. -/
theorem qCommIter_F_eq_zero {i j : I} (hij : i ≠ j) (h : a i j ≤ 0) :
    qCommIter (q d i) (a i j) (F a d i) (F a d j) (1 - a i j).toNat = 0 := by
  have e := (mk_eq_mk_iff (a := a) (d := d)).2 (show _ - 0 ∈ HAdic.closedSpan {z | Rel d a z} by
    rw [sub_zero]; exact HAdic.subset_closedSpan _ (Rel.serre_F i j hij))
  rw [map_zero] at e
  exact (map_serre d a (mk a d).toRingHom (fun _ => rfl) _ h).symm.trans e

section Expansion

variable {B : Type*} [Ring B] [Algebra (PowerSeries k) B] {x y : B} {i : I} {r : ℕ}

/-- The sum `∑ (-1)^s q_i^(-s) x^(r-s) y x^(s)` in divided powers is a multiple of the top
iterated q-commutator. -/
theorem sum_dividedPowers_eq (x y : B) :
    ∑ s ∈ Finset.range (r + 1),
      ((-1 : PowerSeries k) ^ s * ((q d i ^ (-(s : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k)) •
        ((invFactorial d i (r - s) • x ^ (r - s)) * y * (invFactorial d i s • x ^ s)) =
      invFactorial d i r • qCommIter (q d i) (-(r : ℤ)) x y r := by
  rw [qCommIter_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e := invFactorial_mul_qBinom d i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))
  rw [show (s : ℤ) * (-(r : ℤ) + r - 1) = -(s : ℤ) by ring]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  linear_combination (-(-1 : PowerSeries k) ^ s *
    ((q d i ^ (-(s : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k)) * e

/-- When the next iterate vanishes, the powers of the top iterated q-commutator expand in divided
powers. -/
theorem invFactorial_smul_qCommIter_pow
    (hy : qCommIter (q d i) (-(r : ℤ)) x y (r + 1) = 0) (c : PowerSeries k) (n : ℕ) :
    c • (invFactorial d i r • qCommIter (q d i) (-(r : ℤ)) x y r) ^ n =
      ∑ s ∈ Finset.range (r * n + 1),
        ((-1 : PowerSeries k) ^ s * ((q d i ^ (-(s : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k)) •
          ((invFactorial d i (r * n - s) • x ^ (r * n - s)) * (c • y ^ n) *
            (invFactorial d i s • x ^ s)) := by
  rw [sum_dividedPowers_eq]
  have key := congrArg (fun z => (invFactorial d i r ^ n * invFactorial d i (r * n)) • z)
    (qFactorial_pow_smul_qCommIter_pow hy n)
  simp only [smul_smul] at key
  have e1 : invFactorial d i r ^ n * invFactorial d i (r * n) * qFactorial (q d i) r ^ n =
      invFactorial d i (r * n) := by
    rw [mul_right_comm, ← mul_pow, invFactorial_mul_qFactorial, one_pow, one_mul]
  rw [e1, mul_assoc, invFactorial_mul_qFactorial, mul_one] at key
  rw [smul_pow, ← key]
  have hlin : ∀ m, qCommIter (q d i) (-((r * n : ℕ) : ℤ)) x (c • y ^ n) m =
      c • qCommIter (q d i) (-((r * n : ℕ) : ℤ)) x (y ^ n) m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [qCommIter_succ, qCommIter_succ, ih, smul_sub, mul_smul_comm, smul_mul_assoc, smul_comm]
  rw [hlin, smul_comm]

/-- The divided powers of a sum of two `q_i`-commuting elements. -/
theorem invFactorial_smul_add_pow
    (h : y * x = ((q d i ^ (-2 : ℤ) : (PowerSeries k)ˣ) : PowerSeries k) • (x * y)) (n : ℕ) :
    invFactorial d i n • (x + y) ^ n = ∑ j ∈ Finset.range (n + 1),
      ((q d i ^ (-((j : ℤ) * ((n : ℤ) - j))) : (PowerSeries k)ˣ) : PowerSeries k) •
        ((invFactorial d i j • x ^ j) * (invFactorial d i (n - j) • y ^ (n - j))) := by
  rw [add_pow_of_qcomm _ h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  linear_combination ((q d i ^ (-((j : ℤ) * ((n : ℤ) - j))) : (PowerSeries k)ˣ) : PowerSeries k) *
    invFactorial_mul_qBinom d i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

end Expansion

variable [Fintype I] [DecidableEq I] {D : CartanDatum I}
  (hd : ∀ i, (d i : k) = D.d i) (i : I)

omit [Algebra ℚ k] [Fintype I] [DecidableEq I] in
/-- The square of the length of a simple root. -/
theorem form_single_self (i : I) : D.form (single i (1 : ℤ)) (single i 1) = 2 * (D.d i : ℤ) := by
  rw [CartanDatum.form_single, CartanDatum.dot, D.a_self]
  ring

include hd

/-- The divided powers of `F_i K_i`. -/
theorem invFactorial_smul_F_mul_K_pow (n : ℕ) :
    invFactorial d i n • (F D.a d i * K D.a d (single i (1 : ℤ))) ^ n =
      ((q d i ^ (-2 * (n.choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) •
        (dividedF D.a d i n * K D.a d ((n : ℤ) • single i (1 : ℤ))) := by
  rw [CartanDatum.mul_pow_eq (K_mul_F hd (single i 1) i), K_pow, form_single_self, dividedF,
    smul_mul_assoc, smul_comm, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
    ← vParam, q_eq_vParam_pow (n := D.d i) (hd i), ← zpow_natCast, ← zpow_mul]
  congr 3
  ring

/-- The divided powers of `K_i⁻¹ E_i`. -/
theorem invFactorial_smul_K_mul_E_pow (n : ℕ) :
    invFactorial d i n • (K D.a d (single i (-1 : ℤ)) * E D.a d i) ^ n =
      ((q d i ^ (2 * (n.choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) •
        (K D.a d ((n : ℤ) • single i (-1 : ℤ)) * dividedE D.a d i n) := by
  have hc : E D.a d i * K D.a d (single i (-1 : ℤ)) =
      ((vParam k ^ (2 * (D.d i : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) •
        (K D.a d (single i (-1 : ℤ)) * E D.a d i) := by
    have hv : D.form (single i (-1 : ℤ)) (single i 1) = -(2 * (D.d i : ℤ)) := by
      rw [Finsupp.single_neg, map_neg, LinearMap.neg_apply, form_single_self]
    rw [K_mul_E hd, hv, smul_smul, ← vParam, ← Units.val_mul, ← zpow_add, add_neg_cancel,
      zpow_zero, Units.val_one, one_smul]
  rw [CartanDatum.mul_pow_eq hc, K_pow, dividedE, mul_smul_comm, smul_comm,
    ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, q_eq_vParam_pow (n := D.d i) (hd i),
    ← zpow_natCast, ← zpow_mul]
  congr 3
  ring

/-- The integral form contains the divided powers of `-F_i K_i`. -/
theorem invFactorial_smul_neg_F_mul_K_pow_mem (n : ℕ) :
    invFactorial d i n • (-(F D.a d i * mk D.a d (kSeries d i (freeH i)))) ^ n ∈
      integralForm D.a d := by
  rw [← K_single_one, ← neg_one_smul (PowerSeries k) (F D.a d i * _), smul_pow, smul_comm,
    invFactorial_smul_F_mul_K_pow hd, smul_smul]
  exact sign_q_zpow_smul_mem_integralForm (hd i) _ _
    (mul_mem (dividedF_mem_integralForm i n) (K_mem_integralForm _))

/-- The integral form contains the divided powers of `-K_i⁻¹ E_i`. -/
theorem invFactorial_smul_neg_K_mul_E_pow_mem (n : ℕ) :
    invFactorial d i n • (-(mk D.a d (kSeries d i (-freeH i)) * E D.a d i)) ^ n ∈
      integralForm D.a d := by
  rw [← K_single_neg_one, ← neg_one_smul (PowerSeries k) (_ * E D.a d i), smul_pow, smul_comm,
    invFactorial_smul_K_mul_E_pow hd, smul_smul]
  exact sign_q_zpow_smul_mem_integralForm (hd i) _ _
    (mul_mem (K_mem_integralForm _) (dividedE_mem_integralForm i n))

end Canon.FormalQuantumGroup

end
