/-
Some of the strands of a braid.
-/
import Canon.Braid.Perm
import Mathlib.Data.Finset.Card

/-!
# Some of the strands of a braid word

Given some of the strands of a braid, one may delete the others, or count the crossings of these
strands with others. For the strands that close to some components of a link this gives a braid of
the sublink, and the linking number with other components.

## Main definitions

* `Published2.Braid.subword`: the braid word formed by the strands of a set.
* `Published2.Braid.crossingSum`: the signed number of crossings of the strands of two sets.
-/

open Finset

namespace Published2.Braid

variable {n : ℕ}

/-- The places at which the strands at the places in `s` stand after the crossing at the place
`i`. -/
def afterCrossing (s : Finset (Fin n)) (i : Fin (n - 1)) : Finset (Fin n) :=
  s.map (Braid.BraidGroup.adjSwap n i).toEmbedding

/-- The strands to the left of two neighbouring strands of a set are at least two fewer than all. -/
theorem card_filter_lt {m : ℕ} {s : Finset (Fin n)} (h : s.card = m) {i i' : Fin n}
    (hi : i.val + 1 = i'.val) (hs : i ∈ s ∧ i' ∈ s) : (s.filter (· < i)).card < m - 1 := by
  have h1 : insert i' (insert i (s.filter (· < i))) ⊆ s := by
    intro j hj
    simp only [mem_insert, mem_filter] at hj
    rcases hj with rfl | rfl | hj
    exacts [hs.2, hs.1, hj.1]
  have h2 := card_le_card h1
  rw [card_insert_of_notMem, card_insert_of_notMem] at h2
  · omega
  · simp
  · simp only [mem_insert, mem_filter, Fin.ext_iff, Fin.lt_def]
    omega

/-- The braid word that is left of a braid word when all strands are deleted except the ones that
start at the places in `s`.

See more: cdm-vassiliev-book p.361
Convention: the word is read from the top of the braid and `s` consists of places at the top, numbered from `0` on the left; the remaining `m` strands are renumbered from the left. -/
def subword {m : ℕ} : (s : Finset (Fin n)) → s.card = m → List (Fin (n - 1) × Bool) →
    List (Fin (m - 1) × Bool)
  | _, _, [] => []
  | s, h, (i, b) :: w =>
    if hs : ⟨i, by omega⟩ ∈ s ∧ ⟨i + 1, by omega⟩ ∈ s then
      (⟨(s.filter (· < ⟨i, by omega⟩)).card, card_filter_lt h rfl hs⟩, b) ::
        subword (afterCrossing s i) ((card_map _).trans h) w
    else subword (afterCrossing s i) ((card_map _).trans h) w

/-- The signed number of crossings in a braid word of a strand that starts at a place in `s` with a
strand that starts at a place in `t`. If these are the strands of two different components of the
closed braid, it is twice their linking number.

See more: ldh-homfly-polynomial-links p.4
Convention: a generator counts `1` and the inverse of a generator `-1`; the word is read from the top of the braid, and `s` and `t` consist of places at the top. -/
def crossingSum : (s t : Finset (Fin n)) → List (Fin (n - 1) × Bool) → ℤ
  | _, _, [] => 0
  | s, t, (i, b) :: w =>
    (if ⟨i, by omega⟩ ∈ s ∧ ⟨i + 1, by omega⟩ ∈ t ∨ ⟨i, by omega⟩ ∈ t ∧ ⟨i + 1, by omega⟩ ∈ s then
      cond b 1 (-1) else 0) + crossingSum (afterCrossing s i) (afterCrossing t i) w

end Published2.Braid
