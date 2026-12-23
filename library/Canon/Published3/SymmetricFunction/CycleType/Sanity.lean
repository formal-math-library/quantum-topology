/-
Tests for the power sum of the cycle type of a permutation.
-/
import Canon.Published3.SymmetricFunction.CycleType
import Canon.SymmetricFunction.PowerSum.Sanity
import Canon.SymmetricFunction.Schur.Sanity
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `Published3.cyclePowerSum`

* On two points the identity goes to `p₁ ^ 2` and the transposition to `p₂`.
* The sum of all permutations of three points goes to `6 h₃`, and their sum with signs to `6 e₃`.
* The value at `x y` is that at `y x`, and disjoint permutations `v`, `w` of `n` points satisfy
  `p₁ ^ n ψ(v w) = ψ(v) ψ(w)`.
-/

namespace Published3
namespace CyclePowerSumSanity

open SymmetricFunction MvPolynomial Equiv

/-- The value at a permutation. -/
theorem cyclePowerSum_single {R : Type*} [CommRing R] {n : ℕ} (w : Perm (Fin n)) :
    cyclePowerSum R n (MonoidAlgebra.single w 1) = (w.partition.parts.map (powerSum R)).prod :=
  (MonoidAlgebra.basis (Perm (Fin n)) R).constr_basis R _ w

/-- The value at a multiple of a permutation. -/
theorem cyclePowerSum_single_smul {R : Type*} [CommRing R] {n : ℕ} (w : Perm (Fin n)) (c : R) :
    cyclePowerSum R n (MonoidAlgebra.single w c) =
      c • (w.partition.parts.map (powerSum R)).prod := by
  rw [← cyclePowerSum_single, ← map_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Value: the identity and the transposition of two points. -/
theorem cyclePowerSum_two :
    cyclePowerSum ℤ 2 (MonoidAlgebra.single 1 1) = powerSum ℤ 1 ^ 2 ∧
      cyclePowerSum ℤ 2 (MonoidAlgebra.single (swap 0 1) 1) = powerSum ℤ 2 := by
  rw [cyclePowerSum_single, cyclePowerSum_single,
    show (1 : Perm (Fin 2)).partition.parts = {1, 1} by decide,
    show (swap 0 1 : Perm (Fin 2)).partition.parts = {2} by decide]
  simp [sq]

/-- Value: the sum of all permutations of three points goes to six times the complete function. -/
theorem cyclePowerSum_sum_three :
    cyclePowerSum ℤ 3 (∑ w, MonoidAlgebra.single w 1) = 6 * complete ℤ 3 := by
  have h : (Finset.univ : Finset (Perm (Fin 3))).val.map (fun w => w.partition.parts) =
      {{1, 1, 1}, {2, 1}, {2, 1}, {2, 1}, {3}, {3}} := by decide
  have h' := congrArg (fun s => (s.map fun t => (t.map (powerSum ℤ)).prod).sum) h
  rw [Multiset.map_map] at h'
  rw [map_sum, Finset.sum_congr rfl fun w _ => cyclePowerSum_single w]
  refine h'.trans ?_
  obtain ⟨-, h1, h2, h3⟩ := Sanity.powerSum_values
  simp [h1, h2, h3, complete]
  ring

/-- Value: the sum of all permutations of three points with their signs goes to six times the
elementary function, the Schur function of a column. -/
theorem cyclePowerSum_sum_sign_three :
    cyclePowerSum ℤ 3 (∑ w, MonoidAlgebra.single w (Perm.sign w : ℤ)) =
      6 * schur ℤ (YoungDiagram.ofRowLens [1, 1, 1] (by decide)) := by
  have h : (Finset.univ : Finset (Perm (Fin 3))).val.map
      (fun w => ((Perm.sign w : ℤ), w.partition.parts)) =
      {(1, {1, 1, 1}), (-1, {2, 1}), (-1, {2, 1}), (-1, {2, 1}), (1, {3}), (1, {3})} := by decide
  have h' := congrArg (fun s => (s.map fun t => t.1 • (t.2.map (powerSum ℤ)).prod).sum) h
  rw [Multiset.map_map] at h'
  rw [map_sum, Finset.sum_congr rfl fun w _ => cyclePowerSum_single_smul w _]
  refine h'.trans ?_
  obtain ⟨-, h1, h2, h3⟩ := Sanity.powerSum_values
  rw [Sanity.schur_column_three]
  simp [h1, h2, h3]
  ring

/-- Property: the map is a trace. -/
theorem cyclePowerSum_mul_comm {R : Type*} [CommRing R] {n : ℕ}
    (x y : MonoidAlgebra R (Perm (Fin n))) :
    cyclePowerSum R n (x * y) = cyclePowerSum R n (y * x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, mul_zero]
  | add x x' hx hx' => rw [add_mul, mul_add, map_add, map_add, hx, hx']
  | single v c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, mul_zero]
    | add y y' hy hy' => rw [add_mul, mul_add, map_add, map_add, hy, hy']
    | single w d =>
      have h : IsConj (v * w) (w * v) := isConj_iff.2 ⟨w, by rw [mul_assoc, mul_inv_cancel_right]⟩
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        cyclePowerSum_single_smul, cyclePowerSum_single_smul, mul_comm c,
        Perm.partition_eq_of_isConj.1 h]

/-- Property: disjoint permutations `v`, `w` of `n` points satisfy `p₁ ^ n ψ(v w) = ψ(v) ψ(w)`. -/
theorem cyclePowerSum_mul_of_disjoint {R : Type*} [CommRing R] {n : ℕ} {v w : Perm (Fin n)}
    (h : v.Disjoint w) :
    powerSum R 1 ^ n * cyclePowerSum R n (MonoidAlgebra.single (v * w) 1) =
      cyclePowerSum R n (MonoidAlgebra.single v 1) *
        cyclePowerSum R n (MonoidAlgebra.single w 1) := by
  have h1 := h.card_support_mul
  have h2 : (v * w).support.card ≤ n := by simpa using (v * w).support.card_le_univ
  simp only [cyclePowerSum_single, Perm.parts_partition, Multiset.map_add, Multiset.prod_add,
    Multiset.map_replicate, Multiset.prod_replicate, h.cycleType_mul, Fintype.card_fin]
  have h3 : powerSum R 1 ^ n * powerSum R 1 ^ (n - (v * w).support.card) =
      powerSum R 1 ^ (n - v.support.card) * powerSum R 1 ^ (n - w.support.card) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  linear_combination
    (v.cycleType.map (powerSum R)).prod * (w.cycleType.map (powerSum R)).prod * h3

end CyclePowerSumSanity
end Published3
