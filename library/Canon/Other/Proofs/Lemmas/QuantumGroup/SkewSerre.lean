import Canon.Other.Proofs.QuantumGroup.Serre
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Quantum Serre elements under skew derivations

The `2 × 2` matrices `!![c • a, e; 0, a]` encode skew derivations. The Serre element of such
matrices has corner entry zero, so skew derivations kill Serre elements.
-/

noncomputable section

namespace Canon

open Finset

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- The matrix `!![c • a, e; 0, a]`, for scalars `c` and `e`. -/
def skewMatrix (c e : k) (a : A) : Matrix (Fin 2) (Fin 2) A :=
  !![c • a, algebraMap k A e; 0, a]

lemma skewMatrix_pow (c e : k) (a : A) (n : ℕ) :
    skewMatrix c e a ^ n = !![c ^ n • a ^ n, (e * ∑ t ∈ range n, c ^ t) • a ^ (n - 1); 0,
        a ^ n] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih, skewMatrix, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [pow_succ, smul_smul, mul_comm]
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [Algebra.algebraMap_eq_smul_one]
      · simp [Algebra.algebraMap_eq_smul_one, sum_range_succ, smul_smul, ← pow_succ,
          Nat.sub_add_cancel hn, ← add_smul, mul_add, add_comm]
    · simp
    · simp [pow_succ]

lemma skewMatrix_pow_mul_mul_pow (c c' e e' : k) (a b : A) (p s : ℕ) :
    skewMatrix c e a ^ p * skewMatrix c' e' b * skewMatrix c e a ^ s =
      !![(c ^ p * c' * c ^ s) • (a ^ p * b * a ^ s),
        e' • (c ^ p • a ^ (p + s)) +
          e • ((∑ t ∈ range p, c ^ t) • (a ^ (p - 1) * b * a ^ s) +
            (c ^ p * c' * ∑ t ∈ range s, c ^ t) • (a ^ p * b * a ^ (s - 1)));
        0, a ^ p * b * a ^ s] := by
  rw [skewMatrix_pow, skewMatrix_pow, skewMatrix, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [smul_smul, mul_comm]
  · simp [Algebra.algebraMap_eq_smul_one, smul_smul, pow_add, mul_assoc, smul_add, add_mul]
    module
  · simp
  · simp

variable (q : kˣ)

lemma sum_range_zpow_eq (n : ℕ) :
    ∑ t ∈ range n, ((q ^ (-2 : ℤ) : kˣ) : k) ^ t =
      ((q ^ (1 - (n : ℤ)) : kˣ) : k) * qNat q n := by
  rw [qNat, Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_mul, ← zpow_add]
  congr 2
  ring

lemma sum_skew_cancel (a b : A) (r : ℕ) :
    ∑ s ∈ range (r + 1), ((-1 : k) ^ s * qBinom q r s) •
      ((∑ t ∈ range (r - s), ((q ^ (-2 : ℤ) : kˣ) : k) ^ t) • (a ^ (r - s - 1) * b * a ^ s) +
        (((q ^ (-2 : ℤ) : kˣ) : k) ^ (r - s) * ((q ^ ((r : ℤ) - 1) : kˣ) : k) *
          ∑ t ∈ range s, ((q ^ (-2 : ℤ) : kˣ) : k) ^ t) • (a ^ (r - s) * b * a ^ (s - 1))) = 0 := by
  simp only [smul_add, sum_add_distrib]
  rw [sum_range_succ, sum_range_succ' _ r]
  simp only [Nat.sub_self, range_zero, sum_empty, zero_smul, smul_zero, add_zero, mul_zero]
  rw [← sum_add_distrib]
  refine sum_eq_zero fun s hs => ?_
  rw [mem_range] at hs
  rw [Nat.sub_sub r s 1, Nat.add_sub_cancel, smul_smul, smul_smul, ← add_smul]
  convert zero_smul k _ using 2
  rw [sum_range_zpow_eq, sum_range_zpow_eq, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
    ← zpow_mul]
  have h := qNat_mul_qBinom q r s
  have e : ((q ^ ((-2 : ℤ) * ((r - (s + 1) : ℕ) : ℤ)) : kˣ) : k) *
      ((q ^ ((r : ℤ) - 1) : kˣ) : k) * ((q ^ (1 - ((s + 1 : ℕ) : ℤ)) : kˣ) : k) =
        ((q ^ (1 - ((r - s : ℕ) : ℤ)) : kˣ) : k) := by
    rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 2
    omega
  linear_combination ((-1 : k) ^ (s + 1) * qBinom q r (s + 1) * qNat q (s + 1)) * e
    - ((-1 : k) ^ s * ((q ^ (1 - ((r - s : ℕ) : ℤ)) : kˣ) : k)) * h

end Canon

namespace Canon.CartanDatum

open Finset

variable {I : Type*} (D : CartanDatum I) {k : Type*} [CommRing k] (q : kˣ)
  {A : Type*} [Ring A] [Algebra k A]

/-- For the matrices that encode a skew derivation with respect to `m`, only the diagonal of a
Serre element survives. -/
lemma quantumSerre_skewMatrix [DecidableEq I] (m : I) (x : I → A) {i j : I} (hij : i ≠ j) :
    D.quantumSerre q
        (fun l => skewMatrix ((q ^ (-D.dot m l) : kˣ) : k) (if l = m then 1 else 0) (x l)) i j =
      !![(((q ^ (-D.dot m i) : kˣ) : k) ^ (1 - D.a i j).toNat *
          ((q ^ (-D.dot m j) : kˣ) : k)) • D.quantumSerre q x i j, 0;
        0, D.quantumSerre q x i j] := by
  have ha := D.a_nonpos hij
  set r := (1 - D.a i j).toNat with hr
  have hr0 : r ≠ 0 := by omega
  have hrz : (r : ℤ) = 1 - D.a i j := by omega
  rw [quantumSerre, ← hr]
  ext u v
  fin_cases u <;> fin_cases v
  · simp [skewMatrix_pow_mul_mul_pow, Matrix.sum_apply, quantumSerre, ← hr, smul_sum, smul_smul]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    rw [mul_right_comm _ _ (_ ^ s), ← pow_add, Nat.sub_add_cancel (by omega)]
    congr 1
    ring
  · simp only [skewMatrix_pow_mul_mul_pow, Matrix.sum_apply]
    by_cases hi : i = m
    · subst hi
      have hc : (q ^ (-D.dot i i) : kˣ) = ((q ^ D.d i) ^ (-2 : ℤ) : kˣ) := by
        rw [← zpow_natCast, ← zpow_mul, dot_self]
        congr 1
        ring
      have hc' : (q ^ (-D.dot i j) : kˣ) = ((q ^ D.d i) ^ ((r : ℤ) - 1) : kˣ) := by
        rw [← zpow_natCast, ← zpow_mul, dot, hrz]
        congr 1
        ring
      simp only [hc, hc']
      simpa [hij.symm] using sum_skew_cancel (q ^ D.d i) (x i) (x j) r
    · by_cases hj : j = m
      · subst hj
        have hc : (q ^ (-D.dot j i) : kˣ) = ((q ^ D.d i) ^ ((r : ℤ) - 1) : kˣ) := by
          rw [← zpow_natCast, ← zpow_mul, dot_comm, dot, hrz]
          congr 1
          ring
        have h0 : ∑ s ∈ range (r + 1), (-1 : k) ^ s * qBinom (q ^ D.d i) r s *
            (((q ^ D.d i) ^ (1 - (r : ℤ)) : kˣ) : k) ^ s = 0 := by
          rw [← sum_neg_one_pow_mul_qBinom (q ^ D.d i) (Nat.pos_of_ne_zero hr0)]
          refine sum_congr rfl fun s _ => ?_
          rw [← Units.val_pow_eq_pow_val _ s, ← zpow_natCast _ s, ← zpow_mul,
            show (1 - (r : ℤ)) * s = -((s : ℤ) * ((r : ℤ) - 1)) by ring]
          ring
        simp only [hi, hc, ↓reduceIte, zero_smul, add_zero, Matrix.smul_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_smul, Fin.isValue, Fin.zero_eta, Fin.mk_one]
        rw [sum_congr rfl (g := fun s => ((((q ^ D.d i) ^ ((r : ℤ) - 1) : kˣ) : k) ^ r *
          ((-1 : k) ^ s * qBinom (q ^ D.d i) r s *
            (((q ^ D.d i) ^ (1 - (r : ℤ)) : kˣ) : k) ^ s)) • x i ^ r), ← sum_smul, ← mul_sum,
          h0, mul_zero, zero_smul]
        intro s hs
        rw [mem_range] at hs
        rw [Nat.sub_add_cancel (by omega)]
        congr 1
        have e2 : (((q ^ D.d i) ^ ((r : ℤ) - 1) : kˣ) : k) ^ r =
            (((q ^ D.d i) ^ ((r : ℤ) - 1) : kˣ) : k) ^ (r - s) *
              (((q ^ D.d i) ^ ((r : ℤ) - 1) : kˣ) : k) ^ s := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [e2]
        have e : (((q ^ D.d i) ^ ((r : ℤ) - 1) : kˣ) : k) ^ s *
            (((q ^ D.d i) ^ (1 - (r : ℤ)) : kˣ) : k) ^ s = 1 := by
          rw [← mul_pow, ← Units.val_mul, ← zpow_add]
          simp
        linear_combination (-((((q ^ D.d i) ^ ((r : ℤ) - 1) : kˣ) : k) ^ (r - s) *
          ((-1 : k) ^ s * qBinom (q ^ D.d i) r s))) * e
      · simp [hi, hj]
  · simp [skewMatrix_pow_mul_mul_pow, Matrix.sum_apply]
  · simp [skewMatrix_pow_mul_mul_pow, Matrix.sum_apply, quantumSerre, ← hr]

end Canon.CartanDatum
