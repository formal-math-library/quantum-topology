import Canon.Topology.Knot.Braid.Burau
import Canon.LawrenceKrammer.Matrix
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for the Lawrence–Krammer–Bigelow generators

* `BraidGroup.LKBIndex n` is the set of pairs `(i, j)` of positions with `i < j`: it has
  `n (n - 1) / 2` elements, none for `n ≤ 1`, one for `n = 2`, and the free module on it has rank
  `n (n - 1) / 2`.
* `BraidGroup.lkbGenerator q t k` is the action of the generator `σ_(k+1)` on the free module with
  basis `e_(i+1,j+1)`, the basis vector of the pair `(i, j)`. Its values on all basis vectors are
  computed for two, three and four strands, which covers each of the seven cases of the source,
  and on some basis vectors for five strands, where the exponents of `q` are larger.
* For every `n` the vector `e_(k,k+1)` is an eigenvector of `σ_k` with eigenvalue `t q²`, and
  `σ_k` fixes `e_(i,j)` when `k < i - 1` or `k > j`.
* For three and four strands the generators satisfy the braid relations, far generators commute,
  and each generator is killed by `(X - 1) (X + q) (X - t q²)`. So for invertible `q` and `t` they
  are invertible and define a representation of the braid group.
* For five strands the values of the four generators on all ten basis vectors are computed, and
  the braid relations and the commutation of far generators are proved: there the exponent of `q`
  in case (5) of the source takes the values `1` and `2`.
* Over the integers with `q = 2`, `t = 1` the generator on two strands is multiplication by `4`
  and is not onto: invertibility of `q` and `t` is needed.
* On two strands the generator is Bigelow's matrix `LawrenceKrammer.genMatrix` with `t` replaced
  by `-t`.
-/

namespace BurauSanity

open BraidGroup

variable {R : Type*} [CommRing R]

/-! ### The index set -/

/-- A pair `(i, j)` of positions is an index exactly when `i < j`: the diagonal and the pairs in
decreasing order are left out. -/
theorem lkbIndex_exists_iff {n : ℕ} (i j : Fin n) : (∃ p : LKBIndex n, p.1 = (i, j)) ↔ i < j :=
  ⟨by rintro ⟨⟨_, h⟩, rfl⟩; exact h, fun h => ⟨⟨(i, j), h⟩, rfl⟩⟩

/-- The number of indices is `n (n - 1) / 2`. -/
theorem card_lkbIndex (n : ℕ) : Nat.card (LKBIndex n) = n * (n - 1) / 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have h : ∀ i : Fin n, (∑ j : Fin n, if i < j then 1 else 0) = n - 1 - (i : ℕ) := by
    intro i
    rw [← Finset.card_filter, ← Fin.card_Ioi]
    congr 1
    ext j
    simp
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, Finset.sum_range_reflect (fun i => i) n,
    Finset.sum_range_id]

/-- The free module with basis indexed by `LKBIndex n` has rank `n (n - 1) / 2`. -/
theorem finrank_lkbIndex [Nontrivial R] (n : ℕ) :
    Module.finrank R (LKBIndex n →₀ R) = n * (n - 1) / 2 := by
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, card_lkbIndex]

/-- For at most one strand there is no index. -/
theorem isEmpty_lkbIndex : IsEmpty (LKBIndex 0) ∧ IsEmpty (LKBIndex 1) := by
  constructor <;> exact ⟨by decide⟩

/-- For two strands the only index is `(0, 1)`. -/
theorem lkbIndex_two (p : LKBIndex 2) : p = ⟨(0, 1), by decide⟩ := by
  revert p
  decide

/-- For three strands the indices are `(0, 1)`, `(0, 2)` and `(1, 2)`. -/
theorem lkbIndex_three (p : LKBIndex 3) :
    p = ⟨(0, 1), by decide⟩ ∨ p = ⟨(0, 2), by decide⟩ ∨ p = ⟨(1, 2), by decide⟩ := by
  revert p
  decide

/-- For four strands there are six indices. -/
theorem lkbIndex_four (p : LKBIndex 4) :
    p = ⟨(0, 1), by decide⟩ ∨ p = ⟨(0, 2), by decide⟩ ∨ p = ⟨(0, 3), by decide⟩ ∨
      p = ⟨(1, 2), by decide⟩ ∨ p = ⟨(1, 3), by decide⟩ ∨ p = ⟨(2, 3), by decide⟩ := by
  revert p
  decide

/-! ### Values of the generators on basis vectors

The basis vector `e_(i+1,j+1)` of the source is `Finsupp.single ⟨(i, j), _⟩ 1`. -/

/-- The value of a generator on a multiple of a basis vector. -/
theorem lkbGenerator_single {n : ℕ} (q t : R) (k : Fin (n - 1)) (p : LKBIndex n) (c : R) :
    lkbGenerator q t k (Finsupp.single p c) = c • lkbImage q t k p.1.1 p.1.2 := by
  rw [lkbGenerator, Finsupp.linearCombination_single]

/-- Two strands: `σ_1 e_(1,2) = t q² e_(1,2)`. -/
theorem lkbGenerator_two (q t : R) :
    lkbGenerator q t (0 : Fin (2 - 1)) (Finsupp.single ⟨(0, 1), by decide⟩ 1) =
      (t * q ^ 2) • Finsupp.single ⟨(0, 1), by decide⟩ 1 := by
  rw [lkbGenerator_single]
  simp [lkbImage, lkbBasis]

/-- Three strands, `σ_1` on `e_(1,2)`, `e_(1,3)`, `e_(2,3)`: cases (4), (3) and (2) of the
source. -/
theorem lkbGenerator_three_zero (q t : R) :
    lkbGenerator q t (0 : Fin (3 - 1)) (Finsupp.single ⟨(0, 1), by decide⟩ 1) =
        (t * q ^ 2) • Finsupp.single ⟨(0, 1), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (3 - 1)) (Finsupp.single ⟨(0, 2), by decide⟩ 1) =
        (t * q * (q - 1)) • Finsupp.single ⟨(0, 1), by decide⟩ 1 +
          q • Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (3 - 1)) (Finsupp.single ⟨(1, 2), by decide⟩ 1) =
        Finsupp.single ⟨(0, 2), by decide⟩ 1 + (1 - q) • Finsupp.single ⟨(1, 2), by decide⟩ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [lkbGenerator_single] <;> simp [lkbImage, lkbBasis]

/-- Three strands, `σ_2` on `e_(1,2)`, `e_(1,3)`, `e_(2,3)`: cases (7), (6) and (4) of the
source. -/
theorem lkbGenerator_three_one (q t : R) :
    lkbGenerator q t (1 : Fin (3 - 1)) (Finsupp.single ⟨(0, 1), by decide⟩ 1) =
        (1 - q) • Finsupp.single ⟨(0, 1), by decide⟩ 1 + q • Finsupp.single ⟨(0, 2), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (3 - 1)) (Finsupp.single ⟨(0, 2), by decide⟩ 1) =
        Finsupp.single ⟨(0, 1), by decide⟩ 1 +
          (t * q ^ 2 * (q - 1)) • Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (3 - 1)) (Finsupp.single ⟨(1, 2), by decide⟩ 1) =
        (t * q ^ 2) • Finsupp.single ⟨(1, 2), by decide⟩ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [lkbGenerator_single] <;> simp [lkbImage, lkbBasis]

/-- Four strands, `σ_1` on the six basis vectors: cases (4), (3), (3), (2), (2) and (1) of the
source. -/
theorem lkbGenerator_four_zero (q t : R) :
    lkbGenerator q t (0 : Fin (4 - 1)) (Finsupp.single ⟨(0, 1), by decide⟩ 1) =
        (t * q ^ 2) • Finsupp.single ⟨(0, 1), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (4 - 1)) (Finsupp.single ⟨(0, 2), by decide⟩ 1) =
        (t * q * (q - 1)) • Finsupp.single ⟨(0, 1), by decide⟩ 1 +
          q • Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (4 - 1)) (Finsupp.single ⟨(0, 3), by decide⟩ 1) =
        (t * q * (q - 1)) • Finsupp.single ⟨(0, 1), by decide⟩ 1 +
          q • Finsupp.single ⟨(1, 3), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (4 - 1)) (Finsupp.single ⟨(1, 2), by decide⟩ 1) =
        Finsupp.single ⟨(0, 2), by decide⟩ 1 + (1 - q) • Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (4 - 1)) (Finsupp.single ⟨(1, 3), by decide⟩ 1) =
        Finsupp.single ⟨(0, 3), by decide⟩ 1 + (1 - q) • Finsupp.single ⟨(1, 3), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (4 - 1)) (Finsupp.single ⟨(2, 3), by decide⟩ 1) =
        Finsupp.single ⟨(2, 3), by decide⟩ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [lkbGenerator_single] <;> simp [lkbImage, lkbBasis]

/-- Four strands, `σ_2` on the six basis vectors: cases (7), (6), (5), (4), (3) and (2) of the
source. -/
theorem lkbGenerator_four_one (q t : R) :
    lkbGenerator q t (1 : Fin (4 - 1)) (Finsupp.single ⟨(0, 1), by decide⟩ 1) =
        (1 - q) • Finsupp.single ⟨(0, 1), by decide⟩ 1 + q • Finsupp.single ⟨(0, 2), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (4 - 1)) (Finsupp.single ⟨(0, 2), by decide⟩ 1) =
        Finsupp.single ⟨(0, 1), by decide⟩ 1 +
          (t * q ^ 2 * (q - 1)) • Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (4 - 1)) (Finsupp.single ⟨(0, 3), by decide⟩ 1) =
        Finsupp.single ⟨(0, 3), by decide⟩ 1 +
          (t * q * (q - 1) ^ 2) • Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (4 - 1)) (Finsupp.single ⟨(1, 2), by decide⟩ 1) =
        (t * q ^ 2) • Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (4 - 1)) (Finsupp.single ⟨(1, 3), by decide⟩ 1) =
        (t * q * (q - 1)) • Finsupp.single ⟨(1, 2), by decide⟩ 1 +
          q • Finsupp.single ⟨(2, 3), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (4 - 1)) (Finsupp.single ⟨(2, 3), by decide⟩ 1) =
        Finsupp.single ⟨(1, 3), by decide⟩ 1 + (1 - q) • Finsupp.single ⟨(2, 3), by decide⟩ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [lkbGenerator_single] <;> simp [lkbImage, lkbBasis]

/-- Four strands, `σ_3` on the six basis vectors: cases (1), (7), (6), (7), (6) and (4) of the
source. -/
theorem lkbGenerator_four_two (q t : R) :
    lkbGenerator q t (2 : Fin (4 - 1)) (Finsupp.single ⟨(0, 1), by decide⟩ 1) =
        Finsupp.single ⟨(0, 1), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (4 - 1)) (Finsupp.single ⟨(0, 2), by decide⟩ 1) =
        (1 - q) • Finsupp.single ⟨(0, 2), by decide⟩ 1 + q • Finsupp.single ⟨(0, 3), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (4 - 1)) (Finsupp.single ⟨(0, 3), by decide⟩ 1) =
        Finsupp.single ⟨(0, 2), by decide⟩ 1 +
          (t * q ^ 3 * (q - 1)) • Finsupp.single ⟨(2, 3), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (4 - 1)) (Finsupp.single ⟨(1, 2), by decide⟩ 1) =
        (1 - q) • Finsupp.single ⟨(1, 2), by decide⟩ 1 + q • Finsupp.single ⟨(1, 3), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (4 - 1)) (Finsupp.single ⟨(1, 3), by decide⟩ 1) =
        Finsupp.single ⟨(1, 2), by decide⟩ 1 +
          (t * q ^ 2 * (q - 1)) • Finsupp.single ⟨(2, 3), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (4 - 1)) (Finsupp.single ⟨(2, 3), by decide⟩ 1) =
        (t * q ^ 2) • Finsupp.single ⟨(2, 3), by decide⟩ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [lkbGenerator_single] <;> simp [lkbImage, lkbBasis]

/-- Five strands: the exponent of `q` is `k - i` in case (5), for `σ_2` and `σ_3` on `e_(1,5)`
and `σ_3` on `e_(2,5)`, and `j - i` in case (6), for `σ_4` on `e_(1,5)` and `e_(2,5)`. -/
theorem lkbGenerator_five (q t : R) :
    lkbGenerator q t (1 : Fin (5 - 1)) (Finsupp.single ⟨(0, 4), by decide⟩ 1) =
        Finsupp.single ⟨(0, 4), by decide⟩ 1 +
          (t * q * (q - 1) ^ 2) • Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (5 - 1)) (Finsupp.single ⟨(0, 4), by decide⟩ 1) =
        Finsupp.single ⟨(0, 4), by decide⟩ 1 +
          (t * q ^ 2 * (q - 1) ^ 2) • Finsupp.single ⟨(2, 3), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (5 - 1)) (Finsupp.single ⟨(1, 4), by decide⟩ 1) =
        Finsupp.single ⟨(1, 4), by decide⟩ 1 +
          (t * q * (q - 1) ^ 2) • Finsupp.single ⟨(2, 3), by decide⟩ 1 ∧
      lkbGenerator q t (3 : Fin (5 - 1)) (Finsupp.single ⟨(0, 4), by decide⟩ 1) =
        Finsupp.single ⟨(0, 3), by decide⟩ 1 +
          (t * q ^ 4 * (q - 1)) • Finsupp.single ⟨(3, 4), by decide⟩ 1 ∧
      lkbGenerator q t (3 : Fin (5 - 1)) (Finsupp.single ⟨(1, 4), by decide⟩ 1) =
        Finsupp.single ⟨(1, 3), by decide⟩ 1 +
          (t * q ^ 3 * (q - 1)) • Finsupp.single ⟨(3, 4), by decide⟩ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [lkbGenerator_single] <;> simp [lkbImage, lkbBasis]

/-! ### Two cases for every number of strands -/

/-- For every number of strands, `e_(k,k+1)` is an eigenvector of `σ_k` with eigenvalue
`t q²`. -/
theorem lkbGenerator_adjacent {n : ℕ} (q t : R) (k : Fin (n - 1)) (p : LKBIndex n)
    (h1 : (p.1.1 : ℕ) = k) (h2 : (p.1.2 : ℕ) = k + 1) :
    lkbGenerator q t k (Finsupp.single p 1) = (t * q ^ 2) • Finsupp.single p 1 := by
  have hn : (p.1.2 : ℕ) < n := p.1.2.2
  rw [lkbGenerator_single, one_smul, lkbImage, h1, h2]
  simp only [lkbBasis]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos trivial,
    dif_pos ⟨Nat.lt_succ_self _, h2 ▸ hn⟩]
  congr 2
  refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · exact h1.symm
  · exact h2.symm

/-- For every number of strands, `σ_k` fixes `e_(i,j)` when `k < i - 1` or `k > j`. -/
theorem lkbGenerator_far {n : ℕ} (q t : R) (k : Fin (n - 1)) (p : LKBIndex n)
    (h : (k : ℕ) + 1 < p.1.1 ∨ (p.1.2 : ℕ) < k) :
    lkbGenerator q t k (Finsupp.single p 1) = Finsupp.single p 1 := by
  have hp : (p.1.1 : ℕ) < p.1.2 := p.2
  rw [lkbGenerator_single, one_smul, lkbImage]
  simp only [h, if_true, lkbBasis]
  rw [dif_pos ⟨hp, p.1.2.2⟩]

/-! ### Relations and invertibility -/

/-- An endomorphism killed by `(X - 1) (X + q) (X - t q²)`, with `q` and `t` invertible, is
invertible. -/
theorem isUnit_of_cubic {M : Type*} [AddCommGroup M] [Module R M] {q t : R} (hq : IsUnit q)
    (ht : IsUnit t) (f : Module.End R M)
    (h : (f - 1) * (f + q • 1) * (f - (t * q ^ 2) • 1) = 0) : IsUnit f := by
  obtain ⟨u, hu⟩ := (ht.mul (hq.pow 3)).exists_left_inv
  let P : Polynomial R := (Polynomial.X - 1) * (Polynomial.X + Polynomial.C q) *
    (Polynomial.X - Polynomial.C (t * q ^ 2))
  let G : Polynomial R := Polynomial.C (-u) * (Polynomial.X ^ 2 +
    Polynomial.C (q - 1 - t * q ^ 2) * Polynomial.X - Polynomial.C (q + t * q ^ 2 * (q - 1)))
  have hP : Polynomial.aeval f P = 0 := by
    simp only [P, Polynomial.aeval_mul, Polynomial.aeval_sub, Polynomial.aeval_add,
      Polynomial.aeval_one, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact h
  have hXG : Polynomial.X * G = 1 - Polynomial.C u * P := by
    have hC := congrArg Polynomial.C hu
    simp only [map_mul, map_pow, map_one] at hC
    simp only [P, G, map_neg, map_sub, map_add, map_mul, map_pow, map_one]
    linear_combination hC
  have h1 : f * Polynomial.aeval f G = 1 := by
    have := congrArg (Polynomial.aeval f) hXG
    simpa [hP] using this
  have h2 : Polynomial.aeval f G * f = 1 := by
    have := congrArg (Polynomial.aeval f) ((mul_comm G Polynomial.X).trans hXG)
    simpa [hP] using this
  exact isUnit_iff_exists.2 ⟨_, h1, h2⟩

/-- A linear map on the module for three strands is determined by its values on the three basis
vectors. -/
theorem hom_ext_three {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : (LKBIndex 3 →₀ R) →ₗ[R] M}
    (h01 : f (Finsupp.single ⟨(0, 1), by decide⟩ 1) = g (Finsupp.single ⟨(0, 1), by decide⟩ 1))
    (h02 : f (Finsupp.single ⟨(0, 2), by decide⟩ 1) = g (Finsupp.single ⟨(0, 2), by decide⟩ 1))
    (h12 : f (Finsupp.single ⟨(1, 2), by decide⟩ 1) = g (Finsupp.single ⟨(1, 2), by decide⟩ 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro p c
  rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
  congr 1
  rcases lkbIndex_three p with rfl | rfl | rfl <;> assumption

/-- Three strands: the braid relation `σ_1 σ_2 σ_1 = σ_2 σ_1 σ_2`. -/
theorem lkbGenerator_braid_three (q t : R) :
    lkbGenerator (n := 3) q t 0 * (lkbGenerator q t 1 * lkbGenerator q t 0) =
      lkbGenerator q t 1 * (lkbGenerator q t 0 * lkbGenerator q t 1) := by
  obtain ⟨a1, a2, a3⟩ := lkbGenerator_three_zero q t
  obtain ⟨b1, b2, b3⟩ := lkbGenerator_three_one q t
  apply hom_ext_three <;>
    simp only [Module.End.mul_apply, map_add, map_smul, a1, a2, a3, b1, b2, b3] <;> module

/-- Three strands: each generator is killed by `(X - 1) (X + q) (X - t q²)`. -/
theorem lkbGenerator_cubic_three (q t : R) (k : Fin (3 - 1)) :
    (lkbGenerator (n := 3) q t k - 1) * (lkbGenerator q t k + q • 1) *
      (lkbGenerator q t k - (t * q ^ 2) • 1) = 0 := by
  obtain ⟨a1, a2, a3⟩ := lkbGenerator_three_zero q t
  obtain ⟨b1, b2, b3⟩ := lkbGenerator_three_one q t
  rcases (by decide : ∀ k : Fin (3 - 1), k = 0 ∨ k = 1) k with rfl | rfl <;>
    apply hom_ext_three <;>
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply, map_add, map_sub,
      map_smul, a1, a2, a3, b1, b2, b3] <;>
    module

/-- Three strands, `q` and `t` invertible: the generators define a representation of the braid
group by automorphisms of the free module. -/
theorem exists_monoidHom_three {q t : R} (hq : IsUnit q) (ht : IsUnit t) :
    ∃ ρ : BraidGroup 3 →* LinearMap.GeneralLinearGroup R (LKBIndex 3 →₀ R),
      ∀ k : Fin (3 - 1), (ρ (sigma k) : Module.End R (LKBIndex 3 →₀ R)) = lkbGenerator q t k := by
  have hu : ∀ k : Fin (3 - 1), IsUnit (lkbGenerator (n := 3) q t k) := fun k =>
    isUnit_of_cubic hq ht _ (lkbGenerator_cubic_three q t k)
  have hfar : ∀ i j : Fin (3 - 1), i.val + 1 < j.val →
      (hu i).unit * (hu j).unit = (hu j).unit * (hu i).unit := by
    intro i j hij
    omega
  have hadj : ∀ i j : Fin (3 - 1), i.val + 1 = j.val →
      (hu i).unit * ((hu j).unit * (hu i).unit) = (hu j).unit * ((hu i).unit * (hu j).unit) := by
    intro i j hij
    obtain ⟨rfl, rfl⟩ :=
      (by decide : ∀ i j : Fin (3 - 1), i.val + 1 = j.val → i = 0 ∧ j = 1) i j hij
    exact Units.ext (lkbGenerator_braid_three q t)
  exact ⟨lift (fun k => (hu k).unit) hfar hadj, fun k =>
    (congrArg Units.val (PresentedGroup.toGroup.of _)).trans (hu k).unit_spec⟩

/-- Three strands: `σ_1` is not the identity and is not `σ_2`, whatever `q` and `t` are. -/
theorem lkbGenerator_three_ne [Nontrivial R] (q t : R) :
    lkbGenerator (n := 3) q t 0 ≠ 1 ∧ lkbGenerator (n := 3) q t 0 ≠ lkbGenerator q t 1 := by
  obtain ⟨-, -, a3⟩ := lkbGenerator_three_zero q t
  obtain ⟨-, -, b3⟩ := lkbGenerator_three_one q t
  constructor <;> intro h <;>
    have h' := congrArg (fun f : Module.End R (LKBIndex 3 →₀ R) =>
      f (Finsupp.single ⟨(1, 2), by decide⟩ 1) ⟨(0, 2), by decide⟩) h
  · simp [a3] at h'
  · simp [a3, b3] at h'

/-- A linear map on the module for four strands is determined by its values on the six basis
vectors. -/
theorem hom_ext_four {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : (LKBIndex 4 →₀ R) →ₗ[R] M}
    (h01 : f (Finsupp.single ⟨(0, 1), by decide⟩ 1) = g (Finsupp.single ⟨(0, 1), by decide⟩ 1))
    (h02 : f (Finsupp.single ⟨(0, 2), by decide⟩ 1) = g (Finsupp.single ⟨(0, 2), by decide⟩ 1))
    (h03 : f (Finsupp.single ⟨(0, 3), by decide⟩ 1) = g (Finsupp.single ⟨(0, 3), by decide⟩ 1))
    (h12 : f (Finsupp.single ⟨(1, 2), by decide⟩ 1) = g (Finsupp.single ⟨(1, 2), by decide⟩ 1))
    (h13 : f (Finsupp.single ⟨(1, 3), by decide⟩ 1) = g (Finsupp.single ⟨(1, 3), by decide⟩ 1))
    (h23 : f (Finsupp.single ⟨(2, 3), by decide⟩ 1) = g (Finsupp.single ⟨(2, 3), by decide⟩ 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro p c
  rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
  congr 1
  rcases lkbIndex_four p with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Four strands: the far generators `σ_1` and `σ_3` commute. -/
theorem lkbGenerator_comm_four (q t : R) :
    lkbGenerator (n := 4) q t 0 * lkbGenerator q t 2 =
      lkbGenerator q t 2 * lkbGenerator q t 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := lkbGenerator_four_zero q t
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := lkbGenerator_four_two q t
  apply hom_ext_four <;>
    simp only [Module.End.mul_apply, map_add, map_smul, a1, a2, a3, a4, a5, a6, c1, c2, c3, c4,
      c5, c6] <;>
    module

/-- Four strands: the braid relations `σ_1 σ_2 σ_1 = σ_2 σ_1 σ_2` and
`σ_2 σ_3 σ_2 = σ_3 σ_2 σ_3`. -/
theorem lkbGenerator_braid_four (q t : R) :
    lkbGenerator (n := 4) q t 0 * (lkbGenerator q t 1 * lkbGenerator q t 0) =
        lkbGenerator q t 1 * (lkbGenerator q t 0 * lkbGenerator q t 1) ∧
      lkbGenerator (n := 4) q t 1 * (lkbGenerator q t 2 * lkbGenerator q t 1) =
        lkbGenerator q t 2 * (lkbGenerator q t 1 * lkbGenerator q t 2) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := lkbGenerator_four_zero q t
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := lkbGenerator_four_one q t
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := lkbGenerator_four_two q t
  constructor <;> apply hom_ext_four <;>
    simp only [Module.End.mul_apply, map_add, map_smul, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4,
      b5, b6, c1, c2, c3, c4, c5, c6] <;>
    module

/-- Four strands: each generator is killed by `(X - 1) (X + q) (X - t q²)`. -/
theorem lkbGenerator_cubic_four (q t : R) (k : Fin (4 - 1)) :
    (lkbGenerator (n := 4) q t k - 1) * (lkbGenerator q t k + q • 1) *
      (lkbGenerator q t k - (t * q ^ 2) • 1) = 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := lkbGenerator_four_zero q t
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := lkbGenerator_four_one q t
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := lkbGenerator_four_two q t
  rcases (by decide : ∀ k : Fin (4 - 1), k = 0 ∨ k = 1 ∨ k = 2) k with rfl | rfl | rfl <;>
    apply hom_ext_four <;>
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply, map_add, map_sub,
      map_smul, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6, c1, c2, c3, c4, c5, c6] <;>
    module

/-- Four strands, `q` and `t` invertible: the generators define a representation of the braid
group by automorphisms of the free module. -/
theorem exists_monoidHom_four {q t : R} (hq : IsUnit q) (ht : IsUnit t) :
    ∃ ρ : BraidGroup 4 →* LinearMap.GeneralLinearGroup R (LKBIndex 4 →₀ R),
      ∀ k : Fin (4 - 1), (ρ (sigma k) : Module.End R (LKBIndex 4 →₀ R)) = lkbGenerator q t k := by
  have hu : ∀ k : Fin (4 - 1), IsUnit (lkbGenerator (n := 4) q t k) := fun k =>
    isUnit_of_cubic hq ht _ (lkbGenerator_cubic_four q t k)
  have hfar : ∀ i j : Fin (4 - 1), i.val + 1 < j.val →
      (hu i).unit * (hu j).unit = (hu j).unit * (hu i).unit := by
    intro i j hij
    obtain ⟨rfl, rfl⟩ :=
      (by decide : ∀ i j : Fin (4 - 1), i.val + 1 < j.val → i = 0 ∧ j = 2) i j hij
    exact Units.ext (lkbGenerator_comm_four q t)
  have hadj : ∀ i j : Fin (4 - 1), i.val + 1 = j.val →
      (hu i).unit * ((hu j).unit * (hu i).unit) = (hu j).unit * ((hu i).unit * (hu j).unit) := by
    intro i j hij
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :=
      (by decide : ∀ i j : Fin (4 - 1), i.val + 1 = j.val → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2) i j hij
    · exact Units.ext (lkbGenerator_braid_four q t).1
    · exact Units.ext (lkbGenerator_braid_four q t).2
  exact ⟨lift (fun k => (hu k).unit) hfar hadj, fun k =>
    (congrArg Units.val (PresentedGroup.toGroup.of _)).trans (hu k).unit_spec⟩

/-! ### Invertible parameters are needed, and the comparison with Bigelow's matrix -/

/-! ### Five strands -/

/-- For five strands there are ten indices. -/
theorem lkbIndex_five (p : LKBIndex 5) :
    p = ⟨(0, 1), by decide⟩ ∨ p = ⟨(0, 2), by decide⟩ ∨ p = ⟨(0, 3), by decide⟩ ∨
      p = ⟨(0, 4), by decide⟩ ∨ p = ⟨(1, 2), by decide⟩ ∨ p = ⟨(1, 3), by decide⟩ ∨
      p = ⟨(1, 4), by decide⟩ ∨ p = ⟨(2, 3), by decide⟩ ∨ p = ⟨(2, 4), by decide⟩ ∨
      p = ⟨(3, 4), by decide⟩ := by
  revert p
  decide

/-- Five strands, `σ_1` on the ten basis vectors `e_(1,2)`, …, `e_(4,5)`: cases (4), (3), (3), (3),
(2), (2), (2), (1), (1), (1) of the source. -/
theorem lkbGenerator_five_zero (q t : R) :
    lkbGenerator q t (0 : Fin (5 - 1)) (Finsupp.single ⟨(0, 1), by decide⟩ 1) =
        (t * q ^ 2) • Finsupp.single ⟨(0, 1), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (5 - 1)) (Finsupp.single ⟨(0, 2), by decide⟩ 1) =
        (t * q * (q - 1)) • Finsupp.single ⟨(0, 1), by decide⟩ 1 +
          q • Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (5 - 1)) (Finsupp.single ⟨(0, 3), by decide⟩ 1) =
        (t * q * (q - 1)) • Finsupp.single ⟨(0, 1), by decide⟩ 1 +
          q • Finsupp.single ⟨(1, 3), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (5 - 1)) (Finsupp.single ⟨(0, 4), by decide⟩ 1) =
        (t * q * (q - 1)) • Finsupp.single ⟨(0, 1), by decide⟩ 1 +
          q • Finsupp.single ⟨(1, 4), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (5 - 1)) (Finsupp.single ⟨(1, 2), by decide⟩ 1) =
        Finsupp.single ⟨(0, 2), by decide⟩ 1 + (1 - q) • Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (5 - 1)) (Finsupp.single ⟨(1, 3), by decide⟩ 1) =
        Finsupp.single ⟨(0, 3), by decide⟩ 1 + (1 - q) • Finsupp.single ⟨(1, 3), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (5 - 1)) (Finsupp.single ⟨(1, 4), by decide⟩ 1) =
        Finsupp.single ⟨(0, 4), by decide⟩ 1 + (1 - q) • Finsupp.single ⟨(1, 4), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (5 - 1)) (Finsupp.single ⟨(2, 3), by decide⟩ 1) =
        Finsupp.single ⟨(2, 3), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (5 - 1)) (Finsupp.single ⟨(2, 4), by decide⟩ 1) =
        Finsupp.single ⟨(2, 4), by decide⟩ 1 ∧
      lkbGenerator q t (0 : Fin (5 - 1)) (Finsupp.single ⟨(3, 4), by decide⟩ 1) =
        Finsupp.single ⟨(3, 4), by decide⟩ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [lkbGenerator_single] <;>
    simp [lkbImage, lkbBasis]

/-- Five strands, `σ_2` on the ten basis vectors `e_(1,2)`, …, `e_(4,5)`: cases (7), (6), (5), (5),
(4), (3), (3), (2), (2), (1) of the source. -/
theorem lkbGenerator_five_one (q t : R) :
    lkbGenerator q t (1 : Fin (5 - 1)) (Finsupp.single ⟨(0, 1), by decide⟩ 1) =
        (1 - q) • Finsupp.single ⟨(0, 1), by decide⟩ 1 + q • Finsupp.single ⟨(0, 2), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (5 - 1)) (Finsupp.single ⟨(0, 2), by decide⟩ 1) =
        Finsupp.single ⟨(0, 1), by decide⟩ 1 +
          (t * q ^ 2 * (q - 1)) • Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (5 - 1)) (Finsupp.single ⟨(0, 3), by decide⟩ 1) =
        Finsupp.single ⟨(0, 3), by decide⟩ 1 +
          (t * q * (q - 1) ^ 2) • Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (5 - 1)) (Finsupp.single ⟨(0, 4), by decide⟩ 1) =
        Finsupp.single ⟨(0, 4), by decide⟩ 1 +
          (t * q * (q - 1) ^ 2) • Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (5 - 1)) (Finsupp.single ⟨(1, 2), by decide⟩ 1) =
        (t * q ^ 2) • Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (5 - 1)) (Finsupp.single ⟨(1, 3), by decide⟩ 1) =
        (t * q * (q - 1)) • Finsupp.single ⟨(1, 2), by decide⟩ 1 +
          q • Finsupp.single ⟨(2, 3), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (5 - 1)) (Finsupp.single ⟨(1, 4), by decide⟩ 1) =
        (t * q * (q - 1)) • Finsupp.single ⟨(1, 2), by decide⟩ 1 +
          q • Finsupp.single ⟨(2, 4), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (5 - 1)) (Finsupp.single ⟨(2, 3), by decide⟩ 1) =
        Finsupp.single ⟨(1, 3), by decide⟩ 1 + (1 - q) • Finsupp.single ⟨(2, 3), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (5 - 1)) (Finsupp.single ⟨(2, 4), by decide⟩ 1) =
        Finsupp.single ⟨(1, 4), by decide⟩ 1 + (1 - q) • Finsupp.single ⟨(2, 4), by decide⟩ 1 ∧
      lkbGenerator q t (1 : Fin (5 - 1)) (Finsupp.single ⟨(3, 4), by decide⟩ 1) =
        Finsupp.single ⟨(3, 4), by decide⟩ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [lkbGenerator_single] <;>
    simp [lkbImage, lkbBasis]

/-- Five strands, `σ_3` on the ten basis vectors `e_(1,2)`, …, `e_(4,5)`: cases (1), (7), (6), (5),
(7), (6), (5), (4), (3), (2) of the source. -/
theorem lkbGenerator_five_two (q t : R) :
    lkbGenerator q t (2 : Fin (5 - 1)) (Finsupp.single ⟨(0, 1), by decide⟩ 1) =
        Finsupp.single ⟨(0, 1), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (5 - 1)) (Finsupp.single ⟨(0, 2), by decide⟩ 1) =
        (1 - q) • Finsupp.single ⟨(0, 2), by decide⟩ 1 + q • Finsupp.single ⟨(0, 3), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (5 - 1)) (Finsupp.single ⟨(0, 3), by decide⟩ 1) =
        Finsupp.single ⟨(0, 2), by decide⟩ 1 +
          (t * q ^ 3 * (q - 1)) • Finsupp.single ⟨(2, 3), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (5 - 1)) (Finsupp.single ⟨(0, 4), by decide⟩ 1) =
        Finsupp.single ⟨(0, 4), by decide⟩ 1 +
          (t * q ^ 2 * (q - 1) ^ 2) • Finsupp.single ⟨(2, 3), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (5 - 1)) (Finsupp.single ⟨(1, 2), by decide⟩ 1) =
        (1 - q) • Finsupp.single ⟨(1, 2), by decide⟩ 1 + q • Finsupp.single ⟨(1, 3), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (5 - 1)) (Finsupp.single ⟨(1, 3), by decide⟩ 1) =
        Finsupp.single ⟨(1, 2), by decide⟩ 1 +
          (t * q ^ 2 * (q - 1)) • Finsupp.single ⟨(2, 3), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (5 - 1)) (Finsupp.single ⟨(1, 4), by decide⟩ 1) =
        Finsupp.single ⟨(1, 4), by decide⟩ 1 +
          (t * q * (q - 1) ^ 2) • Finsupp.single ⟨(2, 3), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (5 - 1)) (Finsupp.single ⟨(2, 3), by decide⟩ 1) =
        (t * q ^ 2) • Finsupp.single ⟨(2, 3), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (5 - 1)) (Finsupp.single ⟨(2, 4), by decide⟩ 1) =
        (t * q * (q - 1)) • Finsupp.single ⟨(2, 3), by decide⟩ 1 +
          q • Finsupp.single ⟨(3, 4), by decide⟩ 1 ∧
      lkbGenerator q t (2 : Fin (5 - 1)) (Finsupp.single ⟨(3, 4), by decide⟩ 1) =
        Finsupp.single ⟨(2, 4), by decide⟩ 1 + (1 - q) • Finsupp.single ⟨(3, 4), by decide⟩ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [lkbGenerator_single] <;>
    simp [lkbImage, lkbBasis]

/-- Five strands, `σ_4` on the ten basis vectors `e_(1,2)`, …, `e_(4,5)`: cases (1), (1), (7), (6),
(1), (7), (6), (7), (6), (4) of the source. -/
theorem lkbGenerator_five_three (q t : R) :
    lkbGenerator q t (3 : Fin (5 - 1)) (Finsupp.single ⟨(0, 1), by decide⟩ 1) =
        Finsupp.single ⟨(0, 1), by decide⟩ 1 ∧
      lkbGenerator q t (3 : Fin (5 - 1)) (Finsupp.single ⟨(0, 2), by decide⟩ 1) =
        Finsupp.single ⟨(0, 2), by decide⟩ 1 ∧
      lkbGenerator q t (3 : Fin (5 - 1)) (Finsupp.single ⟨(0, 3), by decide⟩ 1) =
        (1 - q) • Finsupp.single ⟨(0, 3), by decide⟩ 1 + q • Finsupp.single ⟨(0, 4), by decide⟩ 1 ∧
      lkbGenerator q t (3 : Fin (5 - 1)) (Finsupp.single ⟨(0, 4), by decide⟩ 1) =
        Finsupp.single ⟨(0, 3), by decide⟩ 1 +
          (t * q ^ 4 * (q - 1)) • Finsupp.single ⟨(3, 4), by decide⟩ 1 ∧
      lkbGenerator q t (3 : Fin (5 - 1)) (Finsupp.single ⟨(1, 2), by decide⟩ 1) =
        Finsupp.single ⟨(1, 2), by decide⟩ 1 ∧
      lkbGenerator q t (3 : Fin (5 - 1)) (Finsupp.single ⟨(1, 3), by decide⟩ 1) =
        (1 - q) • Finsupp.single ⟨(1, 3), by decide⟩ 1 + q • Finsupp.single ⟨(1, 4), by decide⟩ 1 ∧
      lkbGenerator q t (3 : Fin (5 - 1)) (Finsupp.single ⟨(1, 4), by decide⟩ 1) =
        Finsupp.single ⟨(1, 3), by decide⟩ 1 +
          (t * q ^ 3 * (q - 1)) • Finsupp.single ⟨(3, 4), by decide⟩ 1 ∧
      lkbGenerator q t (3 : Fin (5 - 1)) (Finsupp.single ⟨(2, 3), by decide⟩ 1) =
        (1 - q) • Finsupp.single ⟨(2, 3), by decide⟩ 1 + q • Finsupp.single ⟨(2, 4), by decide⟩ 1 ∧
      lkbGenerator q t (3 : Fin (5 - 1)) (Finsupp.single ⟨(2, 4), by decide⟩ 1) =
        Finsupp.single ⟨(2, 3), by decide⟩ 1 +
          (t * q ^ 2 * (q - 1)) • Finsupp.single ⟨(3, 4), by decide⟩ 1 ∧
      lkbGenerator q t (3 : Fin (5 - 1)) (Finsupp.single ⟨(3, 4), by decide⟩ 1) =
        (t * q ^ 2) • Finsupp.single ⟨(3, 4), by decide⟩ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [lkbGenerator_single] <;>
    simp [lkbImage, lkbBasis]

/-- A linear map on the module for five strands is determined by its values on the ten basis
vectors. -/
theorem hom_ext_five {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : (LKBIndex 5 →₀ R) →ₗ[R] M}
    (h01 : f (Finsupp.single ⟨(0, 1), by decide⟩ 1) = g (Finsupp.single ⟨(0, 1), by decide⟩ 1))
    (h02 : f (Finsupp.single ⟨(0, 2), by decide⟩ 1) = g (Finsupp.single ⟨(0, 2), by decide⟩ 1))
    (h03 : f (Finsupp.single ⟨(0, 3), by decide⟩ 1) = g (Finsupp.single ⟨(0, 3), by decide⟩ 1))
    (h04 : f (Finsupp.single ⟨(0, 4), by decide⟩ 1) = g (Finsupp.single ⟨(0, 4), by decide⟩ 1))
    (h12 : f (Finsupp.single ⟨(1, 2), by decide⟩ 1) = g (Finsupp.single ⟨(1, 2), by decide⟩ 1))
    (h13 : f (Finsupp.single ⟨(1, 3), by decide⟩ 1) = g (Finsupp.single ⟨(1, 3), by decide⟩ 1))
    (h14 : f (Finsupp.single ⟨(1, 4), by decide⟩ 1) = g (Finsupp.single ⟨(1, 4), by decide⟩ 1))
    (h23 : f (Finsupp.single ⟨(2, 3), by decide⟩ 1) = g (Finsupp.single ⟨(2, 3), by decide⟩ 1))
    (h24 : f (Finsupp.single ⟨(2, 4), by decide⟩ 1) = g (Finsupp.single ⟨(2, 4), by decide⟩ 1))
    (h34 : f (Finsupp.single ⟨(3, 4), by decide⟩ 1) = g (Finsupp.single ⟨(3, 4), by decide⟩ 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro p c
  rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
  congr 1
  rcases lkbIndex_five p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    assumption

/-- Five strands: far generators commute, `σ_1 σ_3 = σ_3 σ_1`, `σ_1 σ_4 = σ_4 σ_1` and
`σ_2 σ_4 = σ_4 σ_2`. -/
theorem lkbGenerator_comm_five (q t : R) :
    lkbGenerator (n := 5) q t 0 * lkbGenerator q t 2 = lkbGenerator q t 2 * lkbGenerator q t 0 ∧
      lkbGenerator (n := 5) q t 0 * lkbGenerator q t 3 =
        lkbGenerator q t 3 * lkbGenerator q t 0 ∧
      lkbGenerator (n := 5) q t 1 * lkbGenerator q t 3 =
        lkbGenerator q t 3 * lkbGenerator q t 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := lkbGenerator_five_zero q t
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := lkbGenerator_five_one q t
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := lkbGenerator_five_two q t
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := lkbGenerator_five_three q t
  refine ⟨?_, ?_, ?_⟩ <;> apply hom_ext_five <;>
    simp only [Module.End.mul_apply, map_add, map_smul, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, b1,
      b2, b3, b4, b5, b6, b7, b8, b9, b10, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, d1, d2, d3, d4,
      d5, d6, d7, d8, d9, d10] <;>
    module

/-- Five strands: the braid relations `σ_1 σ_2 σ_1 = σ_2 σ_1 σ_2`, `σ_2 σ_3 σ_2 = σ_3 σ_2 σ_3` and
`σ_3 σ_4 σ_3 = σ_4 σ_3 σ_4`. Here case (5) of the source enters with the exponents `q` and `q²`
and case (6) with `q²`, `q³` and `q⁴`. -/
theorem lkbGenerator_braid_five (q t : R) :
    lkbGenerator (n := 5) q t 0 * (lkbGenerator q t 1 * lkbGenerator q t 0) =
        lkbGenerator q t 1 * (lkbGenerator q t 0 * lkbGenerator q t 1) ∧
      lkbGenerator (n := 5) q t 1 * (lkbGenerator q t 2 * lkbGenerator q t 1) =
        lkbGenerator q t 2 * (lkbGenerator q t 1 * lkbGenerator q t 2) ∧
      lkbGenerator (n := 5) q t 2 * (lkbGenerator q t 3 * lkbGenerator q t 2) =
        lkbGenerator q t 3 * (lkbGenerator q t 2 * lkbGenerator q t 3) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := lkbGenerator_five_zero q t
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := lkbGenerator_five_one q t
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := lkbGenerator_five_two q t
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := lkbGenerator_five_three q t
  refine ⟨?_, ?_, ?_⟩ <;> apply hom_ext_five <;>
    simp only [Module.End.mul_apply, map_add, map_smul, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, b1,
      b2, b3, b4, b5, b6, b7, b8, b9, b10, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, d1, d2, d3, d4,
      d5, d6, d7, d8, d9, d10] <;>
    module

/-! ### Invertibility of the parameters, and Bigelow's matrices -/

/-- Over the integers with `q = 2` and `t = 1` the generator on two strands is multiplication by
`4`, so it is not onto: the parameters `q` and `t` have to be invertible for the generators to be
automorphisms. -/
theorem lkbGenerator_int_not_surjective :
    ¬ Function.Surjective (lkbGenerator (n := 2) (2 : ℤ) 1 0) := by
  intro h
  obtain ⟨x, hx⟩ := h (Finsupp.single ⟨(0, 1), by decide⟩ 1)
  have h4 : ∀ y : LKBIndex 2 →₀ ℤ, lkbGenerator (n := 2) (2 : ℤ) 1 0 y = (4 : ℤ) • y := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
    | single a b =>
      rw [lkbIndex_two a, ← mul_one b, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
        lkbGenerator_two, smul_comm]
      norm_num
  rw [h4] at hx
  have h1 := congrArg (fun f : LKBIndex 2 →₀ ℤ => f ⟨(0, 1), by decide⟩) hx
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at h1
  omega

/-- On two strands the generator is the matrix of Theorem 4.1 of Bigelow's paper with `t`
replaced by `-t`: both are `t q²` on the one basis vector. -/
theorem lkbGenerator_two_eq_genMatrix (q t : R) (p r : LKBIndex 2) :
    lkbGenerator q t (0 : Fin (2 - 1)) (Finsupp.single p 1) r =
      LawrenceKrammer.genMatrix q (-t) 2 0 r p := by
  rw [lkbIndex_two p, lkbIndex_two r, lkbGenerator_two]
  simp [LawrenceKrammer.genMatrix, LawrenceKrammer.coeff]

end BurauSanity
