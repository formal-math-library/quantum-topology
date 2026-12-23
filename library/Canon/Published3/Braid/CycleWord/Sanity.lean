/-
Tests for the word of the cycle braid.
-/
import Canon.Lemmas.Braid.Band
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.DualSimplesCycles
import Canon.Lemmas.Braid.Mirror
import Canon.Published3.Braid.CycleWord

/-!
# Tests for `Published3.Braid.cycleWord`

* Values: the words on one, two and four strands.
* The word represents the element `δ = σ_k ⋯ σ_1` of the braid group, `Braid.dualGarside`, and the
  word of the inverse letters its mirror image, which is not its inverse.
* The permutation is one cycle through all strands, and the closure is the unknot.
-/

namespace Published3.Braid.CycleWordSanity

open _root_.Braid BraidGroup DualSimples

/-- Value. On one strand the word is empty. -/
theorem cycleWord_zero (b : Bool) : cycleWord 0 b = [] := rfl

/-- Value. On four strands the word is `σ₃ σ₂ σ₁`, with the letters numbered from `0`. -/
theorem cycleWord_three (b : Bool) : cycleWord 3 b = [(2, b), (1, b), (0, b)] := rfl

/-- **The word represents `δ`.** -/
theorem mk_cycleWord_true (k : ℕ) :
    BraidGroup.mk (k + 1) (FreeGroup.mk (cycleWord k true)) = dualGarside (k + 1) := by
  rw [mk_mk_eq_prod, dualGarside_eq_prod, cycleWord, List.map_map]
  rfl

/-- The word of the inverse letters represents the mirror image of `δ`. -/
theorem mk_cycleWord_false (k : ℕ) :
    BraidGroup.mk (k + 1) (FreeGroup.mk (cycleWord k false)) =
      mirror (k + 1) (dualGarside (k + 1)) := by
  rw [← mk_cycleWord_true, mirror_mk_mk, cycleWord, cycleWord, List.map_map]
  rfl

/-- **The permutation is one cycle**: all strands lie on the cycle of the first one. -/
theorem sameCycle_cycleWord (k : ℕ) (b : Bool) (x : Fin (k + 1)) :
    (toPerm (k + 1) (BraidGroup.mk (k + 1) (FreeGroup.mk (cycleWord k b)))).SameCycle 0 x := by
  cases b
  · rw [mk_cycleWord_false, toPerm_mirror]
    exact sameCycle_zero_dualGarside k.succ_pos x
  · rw [mk_cycleWord_true]
    exact sameCycle_zero_dualGarside k.succ_pos x

/-- The word on one more strand is the word on the given strands with the new letter in front. -/
theorem mk_cycleWord_succ (k : ℕ) (b : Bool) :
    BraidGroup.mk (k + 2) (FreeGroup.mk (cycleWord (k + 1) b)) =
      (if b then σ (n := k + 2) (Fin.last k) else (σ (n := k + 2) (Fin.last k))⁻¹) *
        inclSucc (k + 1) (BraidGroup.mk (k + 1) (FreeGroup.mk (cycleWord k b))) := by
  rw [mk_mk_eq_prod, mk_mk_eq_prod, map_list_prod, cycleWord, cycleWord, List.finRange_succ_last,
    List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
    List.map_cons, List.prod_cons, ← List.map_reverse, List.map_map, List.map_map, List.map_map,
    List.map_map]
  congr 3
  · cases b <;> rfl
  · funext i
    cases b
    · exact ((map_inv _ _).trans (congrArg _ (inclSucc_σ_castSucc k i))).symm
    · exact (inclSucc_σ_castSucc k i).symm

/-- **The closure is the unknot**, for either sign of the crossings. -/
theorem isClosure_cycleWord (k : ℕ) (b : Bool) :
    IsClosure (BraidGroup.mk (k + 1) (FreeGroup.mk (cycleWord k b))) Knot.unknot := by
  induction k with
  | zero => exact ClosedBraid.isClosure_one_unknot
  | succ k ih =>
    have h := (ih.stabilise (n := k + 1) (Fin.last k) rfl b).conj
      (if b then σ (n := k + 2) (Fin.last k) else (σ (n := k + 2) (Fin.last k))⁻¹)
    rw [← mul_assoc, mul_inv_cancel_right] at h
    exact (mk_cycleWord_succ k b).symm ▸ h

end Published3.Braid.CycleWordSanity
