/-
Tests for the conjugation relations of the pure braid group.
-/
import Canon.Published2.PureBraid.ConjugationWord
import Canon.Braid.Pure.Sanity
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Order.Fin.Basic

/-!
# Tests for `Published2.PureBraid.conjWord`

* The relations hold for the generators `A r s` of the official pure braid group
  (`inv_mul_A_mul_eq_lift`), and no other words satisfy them (`inv_mul_A_mul_eq_lift_iff`).
* The words depend only on the order of the strands (`map_conjWord`), and each is a conjugate of its
  own letter (`isConj_conjWord`).
* A braid on the strands before `j` fixes the product of the generators `A k j` in their order, the
  braid in which the strand `j` goes around all the others (`prod_conjWord`); it need not fix the
  product in the reverse order (`prod_conjWord_reverse`).
-/

namespace Published2.PureBraid.ConjugationWordTests

open Braid.PureBraidGroup Braid.PureBraidGroup.Sanity

/-- Property: the relations hold in the pure braid group. -/
theorem inv_mul_A_mul_eq_lift {n : ℕ} {r s i j : Fin n} (hrs : r < s) (hsj : s < j) (hij : i < j) :
    (A r s)⁻¹ * A i j * A r s = FreeGroup.lift (fun k => A k j) (conjWord r s i) := by
  rcases lt_trichotomy i s with his | rfl | hsi
  · rcases lt_trichotomy i r with hir | rfl | hri
    · rw [A_rel_nested hir hrs hsj, conjWord, if_neg his.ne, if_neg hir.ne,
        if_neg fun h => h.1.not_gt hir, FreeGroup.lift_apply_of]
    · rw [A_rel_left hrs hsj, conjWord, if_neg hrs.ne, if_pos rfl]
      simp
    · rw [A_rel_mid hri his hsj, conjWord, if_neg his.ne, if_neg hri.ne', if_pos ⟨hri, his⟩]
      simp
  · rw [A_rel_right hrs hsj, conjWord, if_pos rfl]
    simp
  · rw [A_rel_disjoint hrs hsi hij, conjWord, if_neg hsi.ne', if_neg (hrs.trans hsi).ne',
      if_neg fun h => h.2.not_gt hsi, FreeGroup.lift_apply_of]

/-- Property: the word depends only on the order of the strands. -/
theorem map_conjWord {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {f : ι → κ} (hf : StrictMono f)
    (r s i : ι) : FreeGroup.map f (conjWord r s i) = conjWord (f r) (f s) (f i) := by
  simp only [conjWord, hf.injective.eq_iff, hf.lt_iff_lt]
  split_ifs <;> simp

/-- Property: the word is determined by the relation in the pure braid group with one more strand.
-/
theorem inv_mul_A_mul_eq_lift_iff {n : ℕ} {r s i : Fin n} (hrs : r < s) (w : FreeGroup (Fin n)) :
    (A r.castSucc s.castSucc)⁻¹ * A i.castSucc (Fin.last n) * A r.castSucc s.castSucc =
        FreeGroup.lift (fun k => A k.castSucc (Fin.last n)) w ↔ w = conjWord r s i := by
  rw [inv_mul_A_mul_eq_lift (Fin.castSucc_lt_castSucc_iff.2 hrs) (Fin.castSucc_lt_last s)
    (Fin.castSucc_lt_last i), ← map_conjWord Fin.strictMono_castSucc, ← MonoidHom.comp_apply,
    show (FreeGroup.lift fun k => A k (Fin.last n)).comp (FreeGroup.map Fin.castSucc) =
      FreeGroup.lift fun k : Fin n => A k.castSucc (Fin.last n) from
        FreeGroup.ext_hom _ _ (by simp),
    (A_last_free n).eq_iff, eq_comm]

/-- Property: the word of `A i j` is a conjugate of the letter `i`. -/
theorem isConj_conjWord {ι : Type*} [LinearOrder ι] (r s i : ι) :
    IsConj (FreeGroup.of i) (conjWord r s i) := by
  rw [conjWord]
  split_ifs with h1 h2
  · exact isConj_iff.2 ⟨_, rfl⟩
  · exact isConj_iff.2 ⟨FreeGroup.of i * FreeGroup.of s, by simp [mul_assoc]⟩
  · exact isConj_iff.2 ⟨_, rfl⟩
  · rfl

/-- Value: for four strands before `j`, conjugation fixes the product of the generators `A k j` in
their order. -/
theorem prod_conjWord : ∀ r s : Fin 4, r < s →
    (List.ofFn fun i => conjWord r s i).prod =
      (List.ofFn fun i : Fin 4 => FreeGroup.of i).prod := by
  decide

/-- Non-example: conjugation by `A 0 1` does not fix the product in the reverse order. -/
theorem prod_conjWord_reverse :
    conjWord 0 1 1 * conjWord 0 1 0 ≠ FreeGroup.of (1 : Fin 2) * FreeGroup.of 0 := by
  decide

end Published2.PureBraid.ConjugationWordTests
