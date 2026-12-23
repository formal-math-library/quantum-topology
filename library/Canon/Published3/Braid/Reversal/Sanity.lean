import Canon.Braid.ExponentSum
import Canon.Braid.Perm
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.GarsideDivisors
import Canon.Lemmas.Braid.Generators
import Canon.Lemmas.Braid.Perm
import Canon.Published3.Braid.Reversal

/-!
# Tests for the reversal of braids

A word is read backwards; two braids change their order; reading twice gives the braid back. The
exponent sum is kept and the permutation is inverted. The Garside element is a palindrome, while
`σ 0 * σ 1` is not, and reversal is neither the identity nor the inversion. It is the only
anti-automorphism that keeps the generators.
-/

namespace Published3.BraidReversalSanity

open Braid MulOpposite

/-- The braid of a word becomes the braid of the word read backwards. -/
theorem unop_braidReversal_mk (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    unop (braidReversal n (BraidGroup.mk n (FreeGroup.mk w))) =
      BraidGroup.mk n (FreeGroup.mk w.reverse) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : unop (braidReversal n (BraidGroup.mk n (FreeGroup.mk [a]))) =
        BraidGroup.mk n (FreeGroup.mk [a]) := by
      obtain ⟨i, _ | _⟩ := a <;> rfl
    rw [List.reverse_cons, ← FreeGroup.mul_mk, map_mul, ← ih, ← List.singleton_append,
      ← FreeGroup.mul_mk, map_mul, map_mul, unop_mul, ha]

/-- The reversal of a product is the product of the reversals in the opposite order. -/
theorem unop_braidReversal_mul (n : ℕ) (a b : BraidGroup n) :
    unop (braidReversal n (a * b)) = unop (braidReversal n b) * unop (braidReversal n a) := by
  rw [map_mul, unop_mul]

/-- Reading a braid backwards twice gives the braid back. -/
theorem braidReversal_braidReversal (n : ℕ) (b : BraidGroup n) :
    unop (braidReversal n (unop (braidReversal n b))) = b :=
  unop_reversalHom_unop n b

/-- An anti-automorphism that keeps every generator is the reversal. -/
theorem eq_braidReversal (n : ℕ) (f : BraidGroup n ≃* (BraidGroup n)ᵐᵒᵖ)
    (hf : ∀ i, f (BraidGroup.σ i) = op (BraidGroup.σ i)) : f = braidReversal n :=
  MulEquiv.toMonoidHom_injective (BraidGroup.hom_ext fun i => (hf i).trans rfl)

/-- On three strands `σ 0 * σ 1⁻¹` becomes `σ 1⁻¹ * σ 0`. -/
theorem three_mixed :
    braidReversal 3 (BraidGroup.σ 0 * (BraidGroup.σ 1)⁻¹) =
      op ((BraidGroup.σ 1)⁻¹ * BraidGroup.σ 0) :=
  rfl

/-- The exponent sum of a braid does not change. -/
theorem exponentSum_braidReversal (n : ℕ) (b : BraidGroup n) :
    BraidGroup.exponentSum n (unop (braidReversal n b)) = BraidGroup.exponentSum n b := by
  have h : (MonoidHom.fromOpposite (BraidGroup.exponentSum n) fun _ _ => mul_comm _ _).comp
      (braidReversal n).toMonoidHom = BraidGroup.exponentSum n :=
    BraidGroup.hom_ext fun i => rfl
  exact DFunLike.congr_fun h b

/-- The permutation of a braid is inverted. -/
theorem toPerm_braidReversal (n : ℕ) (b : BraidGroup n) :
    BraidGroup.toPerm n (unop (braidReversal n b)) = (BraidGroup.toPerm n b)⁻¹ := by
  have h : (MonoidHom.op (BraidGroup.toPerm n)).comp (braidReversal n).toMonoidHom =
      (MulEquiv.inv' (Equiv.Perm (Fin n))).toMonoidHom.comp (BraidGroup.toPerm n) :=
    BraidGroup.hom_ext fun i => by
      show op (BraidGroup.toPerm n (BraidGroup.σ i)) = op (BraidGroup.toPerm n (BraidGroup.σ i))⁻¹
      rw [← map_inv, BraidGroup.toPerm_σ, BraidGroup.toPerm_σ_inv]
  exact op_injective (DFunLike.congr_fun h b)

/-- A positive braid read backwards is positive. -/
theorem braidReversal_mem_positiveSubmonoid (n : ℕ) (b : BraidGroup n)
    (hb : b ∈ positiveSubmonoid n) : unop (braidReversal n b) ∈ positiveSubmonoid n := by
  induction hb using Submonoid.closure_induction with
  | mem b hb =>
    obtain ⟨i, rfl⟩ := hb
    exact σ_mem_positiveSubmonoid i
  | one => exact Submonoid.one_mem _
  | mul a b _ _ ha hb =>
    rw [map_mul, unop_mul]
    exact Submonoid.mul_mem _ hb ha

/-- The Garside element reads the same from both ends. -/
theorem braidReversal_garside (n : ℕ) : braidReversal n (garside n) = op (garside n) := by
  refine unop_injective (eq_garside_of_toPerm_eq_revPerm
    (braidReversal_mem_positiveSubmonoid n _ (garside_mem_positiveSubmonoid n)) ?_ ?_)
  · rw [toPerm_braidReversal, toPerm_garside]
    rfl
  · rw [exponentSum_braidReversal, toAdd_exponentSum_garside]

/-- The braid `σ 0 * σ 1` on three strands is not a palindrome. -/
theorem three_braidReversal_ne :
    unop (braidReversal 3 (BraidGroup.σ 0 * BraidGroup.σ 1)) ≠ BraidGroup.σ 0 * BraidGroup.σ 1 :=
  fun h => BraidGroup.σ_zero_mul_σ_one_ne le_rfl h.symm

/-- Reversal is not inversion: a generator is not its own inverse. -/
theorem braidReversal_ne_inv (n : ℕ) (i : Fin (n - 1)) :
    unop (braidReversal n (BraidGroup.σ i)) ≠ (BraidGroup.σ i)⁻¹ := fun h =>
  BraidGroup.σ_not_isConj_inv i (h ▸ IsConj.refl _)

end Published3.BraidReversalSanity
