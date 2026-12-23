/-
Tests for the Jucys–Murphy elements of the Hecke algebra.
-/
import Canon.Hecke.BraidHom
import Canon.Lemmas.Hecke.Basic
import Canon.Lemmas.Hecke.SkeinDescent
import Canon.Lemmas.Links.Hecke.JucysMurphy
import Canon.Published3.Hecke.JucysMurphy
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for `Published3.heckeJucysMurphy`

* The recursion `L_(i+1) = T_i L_i T_i`, which starts from `L_0 = 1`.
* The element of a strand commutes with the generators that do not move this strand, and the
  elements of all strands commute.
* The element of a strand is the image of the braid in which it runs once around the strands
  before it.
* The additive Jucys–Murphy elements `M_i` of `Published.Hecke.jucysMurphy` determine them, by
  `L_i = b ^ i (1 + a M_i)`.
* Values on two strands, and in the group algebra of the symmetric group.
-/

namespace Published3
namespace HeckeJucysMurphySanity

open HeckeAlgebraB Braid.BraidGroup

variable {R : Type*} [CommRing R] (a b : R) {n : ℕ}

/-- Value: the element of the first strand is `1`. -/
theorem heckeJucysMurphy_zero (h : 0 < n) : heckeJucysMurphy a b (⟨0, h⟩ : Fin n) = 1 := by
  simp [heckeJucysMurphy]

/-- Property: the recursion `L_(i+1) = T_i L_i T_i`. -/
theorem heckeJucysMurphy_succ (i : ℕ) (h : i + 1 < n) :
    heckeJucysMurphy a b (⟨i + 1, h⟩ : Fin n) =
      T a b ⟨i, Nat.lt_sub_of_add_lt h⟩ * heckeJucysMurphy a b (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) *
        T a b ⟨i, Nat.lt_sub_of_add_lt h⟩ := by
  simp only [heckeJucysMurphy, List.finRange_succ_last, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.map_append, List.map_cons, List.map_nil, List.map_map,
    List.map_reverse, List.prod_append, List.prod_singleton, mul_assoc]
  rfl

/-- Value: the element of the first strand, numbered in `Fin (n + 1)`. -/
theorem heckeJucysMurphy_fin_zero : heckeJucysMurphy a b (0 : Fin (n + 1)) = 1 :=
  heckeJucysMurphy_zero a b n.succ_pos

/-- Property: the recursion, with strands numbered in `Fin (n + 1)`. -/
theorem heckeJucysMurphy_fin_succ (i : Fin n) :
    heckeJucysMurphy a b i.succ =
      T a b (n := n + 1) i * heckeJucysMurphy a b i.castSucc * T a b (n := n + 1) i :=
  heckeJucysMurphy_succ a b i i.succ.isLt

/-- If `x` and `y` satisfy the braid relation and `c` commutes with `y`, then `x` commutes with
`y (x c x) y`. -/
theorem braid_commute {M : Type*} [Monoid M] {x y c : M} (h : x * y * x = y * x * y)
    (hc : Commute c y) : Commute (y * (x * c * x) * y) x := by
  have h1 : y * (x * c * x) * y * x = y * x * c * (x * y * x) := by simp only [mul_assoc]
  have h2 : x * (y * (x * c * x) * y) = x * y * x * c * x * y := by simp only [mul_assoc]
  have h3 : y * x * c * (y * x * y) = y * x * (c * y) * x * y := by simp only [mul_assoc]
  rw [Commute, SemiconjBy, h1, h2, h, h3, hc.eq]
  simp only [mul_assoc]

/-- Property: the element of a strand commutes with every generator that does not move it. -/
theorem commute_heckeJucysMurphy_T (i : Fin n) (j : Fin (n - 1)) (h : j.val + 1 < i ∨ i < j.val) :
    Commute (heckeJucysMurphy a b i) (T a b j) := by
  obtain ⟨i, hi⟩ := i
  induction i using Nat.strong_induction_on generalizing j with
  | _ i ih =>
    cases i with
    | zero =>
      rw [heckeJucysMurphy_zero]
      exact Commute.one_left _
    | succ i =>
      rw [heckeJucysMurphy_succ]
      by_cases hj : j.val + 1 = i
      · subst hj
        have hbr := T_braid a b j ⟨j.val + 1, Nat.lt_sub_of_add_lt hi⟩ rfl
        have hc := ih j.val (by omega) ⟨j.val + 1, Nat.lt_sub_of_add_lt hi⟩ (by omega)
          (.inr (Nat.lt_succ_self _))
        rw [heckeJucysMurphy_succ]
        exact braid_commute hbr hc
      · have hT : Commute (T a b ⟨i, Nat.lt_sub_of_add_lt hi⟩) (T a b j) := by
          rcases h with h | h
          · exact (T_comm a b j ⟨i, _⟩ (by simp only at h ⊢; omega)).symm
          · exact T_comm a b ⟨i, _⟩ j (by simp only at h ⊢; omega)
        have hL := ih i (Nat.lt_succ_self i) j (Nat.lt_of_succ_lt hi)
          (by simp only at h ⊢; omega)
        exact (hT.mul_left hL).mul_left hT

/-- Property: the elements of any two strands commute. -/
theorem commute_heckeJucysMurphy (i j : Fin n) :
    Commute (heckeJucysMurphy a b i) (heckeJucysMurphy a b j) := by
  wlog h : j < i generalizing i j
  · rcases (not_lt.1 h).eq_or_lt with rfl | h'
    · exact Commute.refl _
    · exact (this j i h').symm
  · refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact commute_heckeJucysMurphy_T a b i _ (.inl (lt_of_le_of_lt k.2 h))

/-- Property: the element of a strand is the image of the braid in which this strand runs once
around all strands before it. -/
theorem heckeJucysMurphy_eq_braidHom [Invertible b] (i : Fin n) :
    heckeJucysMurphy a b i = braidHom a b n
      (((List.finRange i).map fun j => σ (j.castLE (Nat.le_sub_one_of_lt i.2))).reverse.prod *
        ((List.finRange i).map fun j => σ (j.castLE (Nat.le_sub_one_of_lt i.2))).prod) := by
  simp only [heckeJucysMurphy, map_mul, map_list_prod, List.map_map, List.map_append,
    List.prod_append, ← List.map_reverse, Function.comp_def, braidHom_σ]

/-- Property: in terms of the additive Jucys–Murphy elements `M_i`, sums over transpositions, the
elements are `b ^ i (1 + a M_i)`. -/
theorem heckeJucysMurphy_eq [Invertible b] (i : Fin (n + 1)) :
    heckeJucysMurphy a b i = b ^ (i : ℕ) • (1 + a • Published.Hecke.jucysMurphy a b i) := by
  induction i using Fin.induction with
  | zero => rw [heckeJucysMurphy_fin_zero, Published.Hecke.jucysMurphy_zero, smul_zero, add_zero,
      Fin.val_zero, pow_zero, one_smul]
  | succ i ih =>
    have h2 : T a b (n := n + 1) i * T a b (n := n + 1) i =
        a • T a b (n := n + 1) i + b • (1 : HeckeAlgebraB R a b (n + 1)) :=
      (T_mul_self a b _).trans (congrArg _ (Algebra.algebraMap_eq_smul_one b))
    have h3 : b ^ ((i : ℕ) + 1) * (a * ⅟b) = b ^ (i : ℕ) * a := by
      linear_combination b ^ (i : ℕ) * a * mul_invOf_self b
    rw [heckeJucysMurphy_fin_succ, ih, Published.Hecke.jucysMurphy_succ]
    simp only [Fin.val_succ, Fin.val_castSucc, smul_add, smul_smul, mul_assoc, h3, mul_smul_comm,
      smul_mul_assoc, mul_add, add_mul, mul_one, h2]
    module

/-- Value: on two strands the element of the second strand is `T ^ 2 = a T + b`. -/
theorem heckeJucysMurphy_two :
    heckeJucysMurphy a b (1 : Fin 2) =
      a • T a b (n := 2) (0 : Fin 1) + algebraMap R (HeckeAlgebraB R a b 2) b := by
  rw [← T_mul_self]
  exact (heckeJucysMurphy_succ a b 0 Nat.one_lt_two).trans (by
    rw [heckeJucysMurphy_zero, mul_one]
    rfl)

/-- Value: in the group algebra of the symmetric group, where `T ^ 2 = 1`, the element is `1`. -/
theorem heckeJucysMurphy_zero_one : heckeJucysMurphy (0 : ℤ) 1 (1 : Fin 2) = 1 := by
  have h : ∀ (R : Type) [CommRing R], heckeJucysMurphy (0 : R) 1 (1 : Fin 2) = 1 := fun R _ => by
    rw [heckeJucysMurphy_two, zero_smul, zero_add, map_one]
  exact h ℤ

/-- Value: on three strands the element of the last strand commutes with the generator that crosses
the two others, here for the relation `T ^ 2 = T + 2`. -/
theorem commute_heckeJucysMurphy_three :
    Commute (heckeJucysMurphy (1 : ℤ) 2 (2 : Fin 3)) (T (1 : ℤ) 2 (n := 3) (0 : Fin 2)) :=
  commute_heckeJucysMurphy_T 1 2 2 0 (.inl (by decide))

end HeckeJucysMurphySanity
end Published3
