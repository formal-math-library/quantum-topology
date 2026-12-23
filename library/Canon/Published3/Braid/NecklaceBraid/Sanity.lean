/-
Tests for the necklace braid.
-/
import Canon.Lemmas.Braid.Pure
import Canon.Published3.Braid.BrunnianBraid.Sanity
import Canon.Published3.Braid.NecklaceBraid

/-!
# Tests for the necklace braid

* The strands end where they start, and the clasps and the windings around the axis cancel in the
  exponent sum.
* With two rings it is the braid of the Borromean rings or its inverse.
* The chain of four rings is written out.
-/

namespace Published3.NecklaceBraid.Sanity

open Braid PureBraidGroup

/-- The necklace braid is pure. -/
theorem necklaceBraid_mem (m : ℕ) (ε δ : ℤ) :
    necklaceBraid m ε δ ∈ PureBraidGroup (2 * m + 1) := by
  have h (a b : Fin (2 * m + 1)) (k : ℤ) : A a b ^ k ∈ PureBraidGroup (2 * m + 1) :=
    zpow_mem (A_mem a b) k
  refine mul_mem (mul_mem (Subgroup.list_prod_mem _ fun x hx => ?_)
    (Subgroup.list_prod_mem _ fun x hx => ?_)) (mul_mem (mul_mem (h _ _ _) (h _ _ _)) (h _ _ _)) <;>
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact h _ _ _

/-- Without rings the braid is trivial. -/
theorem necklaceBraid_zero (ε δ : ℤ) : necklaceBraid 0 ε δ = 1 := by
  simp [necklaceBraid]

/-- The necklace of two rings. -/
theorem necklaceBraid_one (ε δ : ℤ) : necklaceBraid 1 ε δ =
    A 1 2 ^ ε * (A 0 1 ^ δ * A 1 2 ^ (-ε) * A 0 1 ^ (-δ)) := by
  simp [necklaceBraid]

/-- Two rings and the axis form the Borromean rings. -/
theorem necklaceBraid_borromean : necklaceBraid 1 1 1 = (brunnianBraid 1)⁻¹ := by
  have h : BraidGroup.inclSucc 2 (A 0 1) = A 0 1 := by
    have h1 : A (0 : Fin 2) 1 = BraidGroup.σ (0 : Fin (2 - 1)) ^ 2 := A_adjacent 0
    rw [h1, map_pow, BraidGroup.inclSucc_σ]
    exact (A_adjacent (n := 3) 0).symm
  have h2 : brunnianBraid 1 = A 0 1 * A 1 2 * (A 0 1)⁻¹ * (A 1 2)⁻¹ := by
    rw [← h]
    rfl
  rw [necklaceBraid_one, h2]
  group

/-- The necklace of four rings. -/
theorem necklaceBraid_two (ε δ : ℤ) : necklaceBraid 2 ε δ =
    A 1 2 ^ ε * A 3 4 ^ ε * A 2 3 ^ (-ε) * (A 0 1 ^ δ * A 1 4 ^ (-ε) * A 0 1 ^ (-δ)) := by
  simp [necklaceBraid, List.ofFn_succ]

/-- The exponent sum of the necklace braid is `0`. -/
theorem exponentSum_necklaceBraid (m : ℕ) (ε δ : ℤ) :
    BraidGroup.exponentSum (2 * m + 1) (necklaceBraid m ε δ) = 1 := by
  obtain rfl | ⟨m, rfl⟩ : m = 0 ∨ ∃ l, m = l + 1 := by cases m <;> simp
  · rw [necklaceBraid_zero, map_one]
  have h {a b : Fin (2 * (m + 1) + 1)} (hab : a ≠ b) (k : ℤ) :
      BraidGroup.exponentSum _ (A a b ^ k) = Multiplicative.ofAdd 2 ^ k := by
    rw [map_zpow, exponentSum_A hab]
  have h0 {a b : Fin (2 * (m + 1) + 1)} (hab : a.val < b.val) : a ≠ b := by
    rintro rfl
    exact lt_irrefl _ hab
  have h1 : ((1 : Fin (2 * (m + 1) + 1)) : ℕ) = 1 :=
    (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
  have h2 : (0 : Fin (2 * (m + 1) + 1)) ≠ 1 := h0 (by rw [h1]; exact one_pos)
  have h3 : (1 : Fin (2 * (m + 1) + 1)) ≠ Fin.last _ := h0 (by rw [h1, Fin.val_last]; omega)
  rw [necklaceBraid, map_mul, map_mul, map_mul, map_mul, map_list_prod, map_list_prod,
    List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn, h h2, h h2, h h3]
  simp only [Function.comp_apply]
  rw [Finset.prod_congr rfl fun j _ => h (h0 (Nat.lt_succ_self _)) ε,
    Finset.prod_congr rfl fun j _ => h (h0 (Nat.lt_succ_self _)) (-ε)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  rw [pow_succ]
  simp only [zpow_neg, inv_pow]
  group

end Published3.NecklaceBraid.Sanity
