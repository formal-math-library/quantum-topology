/-
Tests for the crossing of two blocks of strands in the Hecke algebra.
-/
import Canon.Lemmas.Braid.BlockCrossing
import Canon.Lemmas.Links3.Hecke.BlockWord
import Canon.Published3.Hecke.BlockCrossing

/-!
# Tests for the crossing of two blocks of strands

* Values on two and three strands.
* The crossing moves the generators of both blocks across the other block.
* It is the image of the braid in which a cable of `m` strands crosses a cable of `n` strands.
-/

namespace Published3.HeckeBlockCrossingSanity

open Hecke HeckeAlgebraB Garside.Perm Published2.HeckeA

variable {R : Type*} [CommRing R] (a b : R)

/-- A permutation that moves two neighbours, in their order, to two neighbours takes the generator
between the first two to the generator between the others. -/
theorem standardBasis_mul_T {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin (n - 1))
    (h : ∀ u v : Fin n, (u : ℕ) = i → (v : ℕ) = i + 1 → (π u : ℕ) = j ∧ (π v : ℕ) = j + 1) :
    standardBasis a b n π * T a b i = T a b j * standardBasis a b n π := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have h₁ : π (Fin.castSucc (n := m) i) = Fin.castSucc (n := m) j :=
      Fin.ext (h (Fin.castSucc (n := m) i) (Fin.succ (n := m) i) rfl rfl).1
    have h₂ : π (Fin.succ (n := m) i) = Fin.succ (n := m) j :=
      Fin.ext (h (Fin.castSucc (n := m) i) (Fin.succ (n := m) i) rfl rfl).2
    have h₃ : π * adjSwap (m := m) i = adjSwap (m := m) j * π := by
      rw [adjSwap, Equiv.mul_swap_eq_swap_mul, h₁, h₂, adjSwap]
    have h₄ : invCount (π * adjSwap (m := m) i) = invCount π + 1 :=
      invCount_mul_adjSwap_of_lt (by rw [h₁, h₂]; exact Fin.castSucc_lt_succ)
    have h₅ := standardBasis_mul a b (π := π) (ρ := adjSwap (m := m) i)
      (by rw [h₄, invCount_adjSwap])
    have h₆ := standardBasis_mul a b (π := adjSwap (m := m) j) (ρ := π)
      (by rw [← h₃, h₄, invCount_adjSwap, add_comm])
    rw [h₃, ← h₆, standardBasis_adjSwap, standardBasis_adjSwap] at h₅
    exact h₅

/-- The permutation of the crossing of two blocks. -/
abbrev blockPerm (m n : ℕ) : Equiv.Perm (Fin (m + n)) :=
  finAddFlip.trans (finCongr (Nat.add_comm n m))

/-- The first block moves up. -/
theorem blockPerm_of_lt {m n : ℕ} {i : Fin (m + n)} (h : (i : ℕ) < m) :
    (blockPerm m n i : ℕ) = i + n := by
  obtain ⟨i, rfl⟩ : ∃ j : Fin m, i = Fin.castAdd n j := ⟨⟨i, h⟩, rfl⟩
  simp [add_comm]

/-- The second block moves down. -/
theorem blockPerm_of_le {m n : ℕ} {i : Fin (m + n)} (h : m ≤ (i : ℕ)) :
    (blockPerm m n i : ℕ) = i - m := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = Fin.natAdd m j :=
    ⟨⟨i - m, by omega⟩, Fin.ext (by simp; omega)⟩
  simp

/-- The crossing of two strands is the generator. -/
theorem blockCrossing_one_one : blockCrossing a b 1 1 = T (n := 2) a b 0 := by
  have h : blockPerm 1 1 = adjSwap (0 : Fin 1) := by decide
  change standardBasis a b 2 (blockPerm 1 1) = _
  rw [h]
  exact standardBasis_adjSwap a b (m := 1) 0

/-- One strand across two. -/
theorem blockCrossing_one_two :
    blockCrossing a b 1 2 = T (n := 3) a b 1 * T (n := 3) a b 0 := by
  have h : blockPerm 1 2 = adjSwap (1 : Fin 2) * adjSwap (0 : Fin 2) := by decide
  change standardBasis a b 3 (blockPerm 1 2) = _
  rw [h, ← standardBasis_mul a b (by decide)]
  exact congrArg₂ (· * ·) (standardBasis_adjSwap a b (m := 2) 1)
    (standardBasis_adjSwap a b (m := 2) 0)

/-- Two strands across one. -/
theorem blockCrossing_two_one :
    blockCrossing a b 2 1 = T (n := 3) a b 0 * T (n := 3) a b 1 := by
  have h : blockPerm 2 1 = adjSwap (0 : Fin 2) * adjSwap (1 : Fin 2) := by decide
  change standardBasis a b 3 (blockPerm 2 1) = _
  rw [h, ← standardBasis_mul a b (by decide)]
  exact congrArg₂ (· * ·) (standardBasis_adjSwap a b (m := 2) 0)
    (standardBasis_adjSwap a b (m := 2) 1)

/-- The crossing of two blocks takes a generator `g_i` of the block of `m` strands to `g_(i+n)`. -/
theorem blockCrossing_mul_of_lt {m n : ℕ} (i j : Fin (m + n - 1)) (h : (i : ℕ) + 1 < m)
    (hj : (j : ℕ) = i + n) :
    blockCrossing a b m n * T a b i = T a b j * blockCrossing a b m n :=
  standardBasis_mul_T a b (blockPerm m n) i j fun u v hu hv => by
    rw [blockPerm_of_lt (by omega), blockPerm_of_lt (by omega)]
    omega

/-- The crossing of two blocks takes a generator `g_i` of the block of `n` strands to `g_(i-m)`. -/
theorem blockCrossing_mul_of_le {m n : ℕ} (i j : Fin (m + n - 1)) (h : m ≤ (i : ℕ))
    (hj : (i : ℕ) = j + m) :
    blockCrossing a b m n * T a b i = T a b j * blockCrossing a b m n :=
  standardBasis_mul_T a b (blockPerm m n) i j fun u v hu hv => by
    rw [blockPerm_of_le (by omega), blockPerm_of_le (by omega)]
    omega

/-- The word of the crossing of two blocks, one strand of the first block after the other. -/
theorem blockWord_eq (n m : ℕ) : blockWord n m =
    ((List.finRange m).map fun j : Fin m => (List.finRange n).reverse.map fun i : Fin n =>
      (j : ℕ) + i).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [blockWord, ih, List.finRange_succ, List.map_cons, List.flatten_cons]
    congr 1
    · rw [← List.map_coe_finRange_eq_range, ← List.map_reverse]
      exact List.map_congr_left fun i _ => (zero_add _).symm
    · rw [List.map_flatten, List.map_map, List.map_map]
      refine congrArg List.flatten (List.map_congr_left fun j _ => ?_)
      simp [Function.comp_def, add_right_comm]

/-- The crossing of two blocks is the image of the braid in which a cable of `m` strands crosses a
cable of `n` strands. -/
theorem map_blockCrossing {m n : ℕ}
    (φ : Braid.BraidGroup (m + n) →* HeckeAlgebraB R a b (m + n))
    (hφ : ∀ i, φ (Braid.BraidGroup.σ i) = T a b i) :
    φ (Braid.blockCrossing m n) = blockCrossing a b m n := by
  rw [blockCrossing, standardBasis_eq_blockWord a b (Nat.add_comm m n) (blockPerm m n) fun x => by
    split_ifs with h
    exacts [blockPerm_of_lt h, blockPerm_of_le (not_lt.1 h)], blockWord_eq, List.map_flatten,
    List.prod_flatten, Braid.blockCrossing, map_list_prod, List.map_map, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  rw [Function.comp_apply, map_list_prod, List.map_map, Function.comp_apply, Function.comp_apply,
    List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, hφ, Function.comp_apply, gen, dif_pos]

end Published3.HeckeBlockCrossingSanity
