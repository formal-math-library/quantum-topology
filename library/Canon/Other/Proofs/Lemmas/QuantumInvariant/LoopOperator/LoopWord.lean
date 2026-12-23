import Canon.Other.Proofs.Braid.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin

/-!
# The word of loops linked with bundles of strands through holes

`k` loops run round an axis inside a thickened disc with `g` holes, and for each hole a number of
strands outside it rise through that hole. Positions are counted from outside: the strands are the
positions below `N`, the loops those from `N` on, the loop `0` innermost. At hole `e` the loops
that pass beyond it move outwards under the strands that have already risen and under the other
loops, each strand of the hole passes under them inwards, and they return under all of these.

## Main definitions

* `Canon.LoopOperator.loopLevels`: the letters as pairs of a level and a sign;
* `Canon.LoopOperator.loopWord`: the braid word; no letter has two strands of holes crossing.
-/

namespace Canon.LoopOperator

variable {g k : ℕ} (S : Fin k → Finset (Fin g)) (n : Fin g → ℕ)

/-- The strands of the holes before a hole. -/
def strandsBefore (e : Fin g) : ℕ := ∑ i ∈ Finset.Iio e, n i

/-- The loops that pass beyond a hole, from the inside. -/
def outerLoops (e : Fin g) : List (Fin k) := (List.finRange k).filter fun a => e ∈ S a

/-- The loops further out than a loop that stay inside a hole. -/
def loopsPassed (e : Fin g) (a : Fin k) : ℕ :=
  (Finset.univ.filter fun b => a < b ∧ e ∉ S b).card

/-- A loop moves outwards under `c` neighbours. -/
def riseLevels (a : Fin k) (c : ℕ) : List (ℕ × Bool) :=
  (List.range c).map fun x => ((∑ i, n i) + k - 2 - a - x, false)

/-- A loop moves back inwards under `c` neighbours. -/
def returnLevels (a : Fin k) (c : ℕ) : List (ℕ × Bool) :=
  (List.range c).reverse.map fun x => ((∑ i, n i) + k - 2 - a - x, true)

/-- The strand `q` passes inwards under `c` loops. -/
def passLevels (q c : ℕ) : List (ℕ × Bool) :=
  (List.range c).map fun x => ((∑ i, n i) - 1 - q + x, true)

/-- The letters at one hole. -/
def holeLevels (e : Fin g) : List (ℕ × Bool) :=
  (outerLoops S e).reverse.flatMap
      (fun a => riseLevels n a (loopsPassed S e a + strandsBefore n e)) ++
    (List.range (n e)).flatMap
      (fun j => passLevels n (strandsBefore n e + j) (outerLoops S e).length) ++
    (outerLoops S e).flatMap
      (fun a => returnLevels n a (loopsPassed S e a + strandsBefore n e + n e))

/-- The letters of all holes in their order. -/
def loopLevels : List (ℕ × Bool) := (List.finRange g).flatMap (holeLevels S n)

/-- The strands of the holes before a hole and of that hole are among all strands. -/
lemma strandsBefore_add_le (e : Fin g) : strandsBefore n e + n e ≤ ∑ i, n i := by
  rw [strandsBefore, add_comm, ← Finset.sum_insert (s := Finset.Iio e) (a := e) (by simp)]
  exact Finset.sum_le_univ_sum_of_nonneg fun i => Nat.zero_le _

/-- Every level is that of two neighbouring positions. -/
lemma lt_of_mem_loopLevels {l : ℕ × Bool} (hl : l ∈ loopLevels S n) :
    l.1 < (∑ i, n i) + k - 1 := by
  obtain ⟨e, -, he⟩ := List.mem_flatMap.1 hl
  have hN := strandsBefore_add_le n e
  have hc : ∀ a : Fin k, loopsPassed S e a + a + 1 ≤ k := fun a => by
    have h := Finset.card_le_card (s := Finset.univ.filter fun b => a < b ∧ e ∉ S b)
      (t := Finset.Ioi a) fun b hb => Finset.mem_Ioi.2 (Finset.mem_filter.1 hb).2.1
    rw [Fin.card_Ioi] at h
    have := a.isLt
    unfold loopsPassed
    omega
  have hlen : (outerLoops S e).length ≤ k := by
    simpa [outerLoops] using List.length_filter_le (fun a => decide (e ∈ S a)) (List.finRange k)
  simp only [holeLevels, riseLevels, returnLevels, passLevels, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_reverse, List.mem_range] at he
  rcases he with (⟨a, -, x, hx, rfl⟩ | ⟨j, hj, x, hx, rfl⟩) | ⟨a, -, x, hx, rfl⟩
  · have := hc a; simp only; omega
  · simp only; omega
  · have := hc a; simp only; omega

/-- The word of the loops and the strands. -/
def loopWord : BraidWord ((∑ i, n i) + k) :=
  (loopLevels S n).pmap (fun l h => (⟨l.1, h⟩, l.2)) fun _ => lt_of_mem_loopLevels S n

/-- The letters of the word are the levels. -/
lemma loopWord_map_val : (loopWord S n).map (Prod.map Fin.val id) = loopLevels S n := by
  rw [loopWord, List.map_pmap]
  exact List.pmap_eq_self.2 fun _ _ => rfl

end Canon.LoopOperator
