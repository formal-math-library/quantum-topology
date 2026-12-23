/-
The braid word and the framings of a monodromy of a planar page.
-/
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Braid.PureGenerators
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Cells

/-!
# The framed braid of a monodromy

An expression of a framed pure braid has a braid word and a framing for each strand.  Every pure
braid with every choice of framings has an expression.

## Main definitions

* `PlanarBook.Monodromy.word b`, `PlanarBook.Monodromy.framing b`: the word and the framings.

## Main results

* `PlanarBook.Monodromy.strandPerm_word`: the word is pure.
* `PlanarBook.Monodromy.exists_word_framing`: every framed pure braid has an expression.
-/

open Braid

namespace FurtherProofs.PlanarBook.Monodromy

variable {n : ℕ}

/-- A half twist of the strands `i` and `i + 1`, positive or negative, as a letter. -/
def letter (i : Fin n) (e : Bool) : Fin (n + 1 - 1) × Bool :=
  (i, e)

/-- The braid word of an expression, its first letter first. -/
def word : Monodromy n → List (Fin (n + 1 - 1) × Bool)
  | twist _ => []
  | pair i => [letter i true, letter i true]
  | comp b c => b.word ++ c.word
  | inv b => FreeGroup.invRev b.word
  | conj i b => letter i true :: (b.word ++ [letter i false])

/-- The framings of the strands, by the slots in which they start. -/
def framing : Monodromy n → Fin (n + 1) → ℤ
  | twist i => Pi.single i 1
  | pair i => Pi.single i.castSucc 1 + Pi.single i.succ 1
  | comp b c => b.framing + c.framing
  | inv b => -b.framing
  | conj i b => b.framing ∘ Equiv.swap i.castSucc i.succ

/-- The word of an expression is pure. -/
theorem strandPerm_word (b : Monodromy n) : strandPerm b.word = 1 := by
  have h (i : Fin n) : BraidGroup.adjSwap (n + 1) i * BraidGroup.adjSwap (n + 1) i = 1 :=
    Equiv.swap_mul_self _ _
  induction b with
  | twist i => rfl
  | pair i => simp only [word, letter, strandPerm_cons, strandPerm_nil, one_mul, h]
  | comp b c hb hc => rw [word, strandPerm_append, hb, hc, one_mul]
  | inv b hb =>
    rw [strandPerm_eq_toPerm_inv, inv_eq_one] at hb ⊢
    rw [word, ← FreeGroup.inv_mk, map_inv, map_inv, hb, inv_one]
  | conj i b hb =>
    simp only [word, letter, strandPerm_cons, strandPerm_append, strandPerm_nil, hb, one_mul,
      mul_one, h]

/-- The framings of an expression without crossings are arbitrary. -/
theorem exists_framing (f : Fin (n + 1) → ℤ) :
    ∃ b : Monodromy n, b.word = [] ∧ b.framing = f := by
  let S : AddSubgroup (Fin (n + 1) → ℤ) :=
    { carrier := {f | ∃ b : Monodromy n, b.word = [] ∧ b.framing = f}
      zero_mem' := ⟨comp (twist 0) (inv (twist 0)), rfl, add_neg_cancel _⟩
      add_mem' := by
        rintro _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
        exact ⟨comp b c, by rw [word, hb, hc, List.append_nil], rfl⟩
      neg_mem' := by
        rintro _ ⟨b, hb, rfl⟩
        exact ⟨inv b, by rw [word, hb, FreeGroup.invRev_empty], rfl⟩ }
  change f ∈ S
  rw [← Finset.univ_sum_single f]
  refine sum_mem fun i _ => ?_
  rw [← mul_one (f i), ← smul_eq_mul, Pi.single_smul']
  exact zsmul_mem (show Pi.single i 1 ∈ S from ⟨twist i, rfl, rfl⟩) _

/-- **Every framed pure braid has an expression.** -/
theorem exists_word_framing {w : List (Fin (n + 1 - 1) × Bool)} (hw : strandPerm w = 1)
    (f : Fin (n + 1) → ℤ) :
    ∃ b : Monodromy n, BraidGroup.mk (n + 1) (FreeGroup.mk b.word) =
      BraidGroup.mk (n + 1) (FreeGroup.mk w) ∧ b.framing = f := by
  let S : Subgroup (BraidGroup (n + 1)) :=
    { carrier := {β | ∃ b : Monodromy n, BraidGroup.mk (n + 1) (FreeGroup.mk b.word) = β}
      one_mem' := ⟨twist 0, map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨b, rfl⟩ ⟨c, rfl⟩
        exact ⟨comp b c, by rw [word, ← FreeGroup.mul_mk, map_mul]⟩
      inv_mem' := by
        rintro _ ⟨b, rfl⟩
        exact ⟨inv b, by rw [word, ← FreeGroup.inv_mk, map_inv]⟩ }
  have hS : PureBraidGroup (n + 1) ≤ S := by
    rw [← PureBraidGroup.closure_A_of_lt, Subgroup.closure_le]
    rintro _ ⟨s, t, hst, rfl⟩
    refine PureBraidGroup.A_induction (C := fun _ _ β => β ∈ S) (fun i => ?_)
      (fun s t _ ht x hx => ?_) hst
    · refine ⟨pair i, ?_⟩
      rw [word, ← List.singleton_append, ← FreeGroup.mul_mk, map_mul, sq]
      rfl
    · obtain ⟨b, rfl⟩ := hx
      refine ⟨conj ⟨t, by omega⟩ b, ?_⟩
      rw [word, ← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,
        ← mul_assoc]
      rfl
  obtain ⟨b, hb⟩ := hS (x := BraidGroup.mk (n + 1) (FreeGroup.mk w)) (by
    rwa [PureBraidGroup.mem_iff, ← inv_eq_one, ← strandPerm_eq_toPerm_inv])
  obtain ⟨c, hc, hf⟩ := exists_framing (f - b.framing)
  exact ⟨comp b c, by rw [word, hc, List.append_nil, hb], by rw [framing, hf, add_sub_cancel]⟩

end FurtherProofs.PlanarBook.Monodromy
