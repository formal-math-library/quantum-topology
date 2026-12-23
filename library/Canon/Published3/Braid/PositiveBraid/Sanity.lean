import Canon.Published3.Braid.PositiveBraid
import Canon.Lemmas.Braid.ClassicalGarside
import Canon.Lemmas.Braid.GarsideDivisors

/-!
# Tests for length and runs of positive braids

The length counts letters; it is the exponent sum, and the least number of generators in a product.
Runs carry generators to neighbouring ones, and the half twist is the product of all runs.
-/

namespace Published3.PositiveBraid.Sanity

open Braid

variable {n : ℕ}

/-! ### The length -/

/-- The length is the length of positive braids of the library. -/
theorem length_eq (n : ℕ) : length n = PositiveBraidMonoid.length n :=
  rfl

/-- A positive word represents an element whose length is the number of its letters. -/
theorem length_mk (w : FreeMonoid (Fin (n - 1))) :
    (length n (PositiveBraidMonoid.mk n w)).toAdd = w.length :=
  congrArg Multiplicative.toAdd (PositiveBraidMonoid.length_mk w)

/-- Every generator has length one. -/
theorem length_σ (i : Fin (n - 1)) : (length n (PositiveBraidMonoid.σ i)).toAdd = 1 :=
  length_mk (FreeMonoid.of i)

/-- The length of a product is the sum of the lengths. -/
theorem length_mul (x y : PositiveBraidMonoid n) :
    (length n (x * y)).toAdd = (length n x).toAdd + (length n y).toAdd := by
  rw [map_mul, toAdd_mul]

/-- Only the identity has length zero. -/
theorem length_eq_zero_iff (x : PositiveBraidMonoid n) : (length n x).toAdd = 0 ↔ x = 1 :=
  PositiveBraidMonoid.length_eq_one_iff

/-- The length is the exponent sum of the braid. -/
theorem natCast_length (x : PositiveBraidMonoid n) : ((length n x).toAdd : ℤ) =
    (BraidGroup.exponentSum n (PositiveBraidMonoid.toBraidGroup n x)).toAdd := by
  obtain ⟨w, rfl⟩ := PositiveBraidMonoid.mk_surjective n x
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul i w ih =>
    rw [map_mul, length_mul, map_mul, map_mul, toAdd_mul, Nat.cast_add, ih,
      PositiveBraidMonoid.mk_of, PositiveBraidMonoid.toBraidGroup_σ,
      BraidGroup.toAdd_exponentSum_σ, length_σ, Nat.cast_one]

/-- The length is the least number of generators in a product equal to the braid. -/
theorem length_eq_positiveLength (x : PositiveBraidMonoid n) : (length n x).toAdd =
    Garside.positiveLength (Set.range (BraidGroup.σ (n := n)))
      (PositiveBraidMonoid.toBraidGroup n x) := by
  have h : PositiveBraidMonoid.toBraidGroup n x ∈ positiveSubmonoid n := by
    rw [← mrange_toBraidGroup]
    exact ⟨x, rfl⟩
  exact_mod_cast (natCast_length x).trans (natCast_positiveLength_of_mem h).symm

/-- The half twist on three strands has length three. -/
theorem length_three : (length 3 (PositiveBraidMonoid.σ 0 * PositiveBraidMonoid.σ 1 *
    PositiveBraidMonoid.σ 0)).toAdd = 3 := by
  rw [length_mul, length_mul, length_σ, length_σ]

/-! ### Runs of generators -/

/-- The run of no generator is trivial. -/
theorem ascendingRun_zero (n : ℕ) : ascendingRun (0 : Fin (n + 1)) = 1 := rfl

/-- A longer run has one more generator at the end. -/
theorem ascendingRun_succ {k : ℕ} (h : k + 1 < n) :
    ascendingRun (⟨k + 1, h⟩ : Fin n) =
      ascendingRun ⟨k, by omega⟩ * PositiveBraidMonoid.σ ⟨k, by omega⟩ := by
  have hk : k < (List.finRange (n - 1)).length := by rw [List.length_finRange]; omega
  simp only [ascendingRun]
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, List.getElem_finRange]
  rfl

/-- The run of two generators on four strands. -/
theorem ascendingRun_two_of_four :
    ascendingRun (2 : Fin 4) = PositiveBraidMonoid.σ 0 * PositiveBraidMonoid.σ 1 := by
  rw [show (2 : Fin 4) = ⟨1 + 1, by decide⟩ from rfl, ascendingRun_succ,
    show (⟨1, by decide⟩ : Fin 4) = ⟨0 + 1, by decide⟩ from rfl, ascendingRun_succ]
  exact congrArg (· * _) (one_mul _)

/-- The run of `k` generators has length `k`. -/
theorem length_ascendingRun (k : Fin n) : (length n (ascendingRun k)).toAdd = k := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact congrArg Multiplicative.toAdd (map_one (length (m + 1)))
  | succ k ih => rw [ascendingRun_succ hk, length_mul, ih, length_σ]

/-- A run commutes with the generators beyond its neighbour. -/
theorem ascendingRun_mul_σ_comm {k : ℕ} {j : Fin (n - 1)} (h : k < j) :
    ascendingRun (⟨k, by omega⟩ : Fin n) * PositiveBraidMonoid.σ j =
      PositiveBraidMonoid.σ j * ascendingRun ⟨k, by omega⟩ := by
  induction k with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (one_mul _).trans (mul_one _).symm
  | succ k ih =>
    have hc : PositiveBraidMonoid.σ (⟨k, by omega⟩ : Fin (n - 1)) * PositiveBraidMonoid.σ j =
        PositiveBraidMonoid.σ j * PositiveBraidMonoid.σ ⟨k, by omega⟩ :=
      PositiveBraidMonoid.σ_comm h
    rw [ascendingRun_succ (by omega), mul_assoc, hc, ← mul_assoc, ih (by omega), mul_assoc]

/-- A run carries each generator, except its last one, to the next generator:
`ascendingRun k * σ i = σ (i + 1) * ascendingRun k` for `i + 1 < k`. -/
theorem ascendingRun_mul_σ {k i : ℕ} (hk : k < n) (h : i + 1 < k) :
    ascendingRun (⟨k, hk⟩ : Fin n) * PositiveBraidMonoid.σ ⟨i, by omega⟩ =
      PositiveBraidMonoid.σ ⟨i + 1, by omega⟩ * ascendingRun ⟨k, hk⟩ := by
  induction k, h using Nat.le_induction with
  | base =>
    have hb : PositiveBraidMonoid.σ (⟨i, by omega⟩ : Fin (n - 1)) *
        PositiveBraidMonoid.σ ⟨i + 1, by omega⟩ * PositiveBraidMonoid.σ ⟨i, by omega⟩ =
          PositiveBraidMonoid.σ ⟨i + 1, by omega⟩ * PositiveBraidMonoid.σ ⟨i, by omega⟩ *
            PositiveBraidMonoid.σ ⟨i + 1, by omega⟩ :=
      PositiveBraidMonoid.σ_braid rfl
    have hc := ascendingRun_mul_σ_comm (n := n) (k := i) (j := ⟨i + 1, by omega⟩)
      (Nat.lt_succ_self i)
    rw [mul_assoc] at hb
    rw [ascendingRun_succ (by omega), ascendingRun_succ (by omega), mul_assoc, mul_assoc, hb]
    simp only [← mul_assoc]
    rw [hc]
  | succ k hik ih =>
    have hc : PositiveBraidMonoid.σ (⟨i, by omega⟩ : Fin (n - 1)) *
        PositiveBraidMonoid.σ ⟨k, by omega⟩ =
          PositiveBraidMonoid.σ ⟨k, by omega⟩ * PositiveBraidMonoid.σ ⟨i, by omega⟩ :=
      PositiveBraidMonoid.σ_comm hik
    rw [ascendingRun_succ (by omega), mul_assoc, ← hc, ← mul_assoc, ih (by omega), mul_assoc]

/-- The half twist is the product of all runs, from the longest to the shortest. -/
theorem toBraidGroup_prod_ascendingRun (n : ℕ) : PositiveBraidMonoid.toBraidGroup n
    ((List.finRange n).reverse.map ascendingRun).prod = garside n := by
  have hrun : ∀ k : Fin n, PositiveBraidMonoid.toBraidGroup n (ascendingRun k) =
      (((List.finRange (n - 1)).take k).map BraidGroup.σ).prod := by
    intro k
    rw [ascendingRun, map_list_prod, List.map_map]
    congr 2
  obtain _ | m := n
  · rfl
  rw [map_list_prod, garside_eq_prod_ascending, List.map_map]
  have h : (List.finRange (m + 1)).reverse.map
      (PositiveBraidMonoid.toBraidGroup (m + 1) ∘ ascendingRun) =
      (List.range (m + 1)).map fun k =>
        (((List.finRange m).take (m - k)).map (BraidGroup.σ (n := m + 1))).prod := by
    refine List.ext_getElem (by simp) fun t h1 h2 => ?_
    simp [hrun]
  rw [h, List.range_succ, List.map_append, List.prod_append]
  simp

end Published3.PositiveBraid.Sanity
