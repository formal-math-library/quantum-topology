import Canon.Combinatorics.NoncrossingPartition
import Mathlib.Data.Set.Defs
import Mathlib.Order.Fin.Basic

/-!
# Restricting and extending noncrossing partitions

A noncrossing partition stays noncrossing when points are taken out of their blocks, and when a new
point is inserted that is a block by itself.

## Main definitions

* `Published.Combinatorics.NoncrossingPartition.restrict p s`: the partition `p` on the points of
  `s`, with every point outside `s` a block by itself.
* `Published.Combinatorics.NoncrossingPartition.insertSingleton i p`: the partition `p` with a new
  point at the place `i`, a block by itself.
-/

namespace Published.Combinatorics.NoncrossingPartition

variable {n : ℕ}

/-- The restriction of a noncrossing partition `p` to a set `s` of its points: two different points
lie in one block when both belong to `s` and `p` has them in one block. The blocks are the nonempty
intersections of the blocks of `p` with `s`, and the single points outside `s`.

See more: standard textbooks
Convention: the restriction is a partition of all points, those outside `s` forming blocks by themselves. -/
def restrict (p : NoncrossingPartition n) (s : Set (Fin n)) : NoncrossingPartition n :=
  ⟨{ r := fun a b => a = b ∨ a ∈ s ∧ b ∈ s ∧ p.1 a b
     iseqv := by
      refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
      · rintro a b (rfl | ⟨ha, hb, h⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb, ha, p.1.symm h⟩
      · rintro a b c (rfl | ⟨ha, hb, h⟩) (rfl | ⟨hb', hc, h'⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb', hc, h'⟩
        · exact Or.inr ⟨ha, hb, h⟩
        · exact Or.inr ⟨ha, hc, p.1.trans h h'⟩ }, by
    rintro a b c d hab hbc hcd (rfl | ⟨ha, -, hac⟩) (rfl | ⟨hb, -, hbd⟩)
    · exact absurd (hab.trans hbc) (lt_irrefl a)
    · exact absurd (hab.trans hbc) (lt_irrefl a)
    · exact absurd (hbc.trans hcd) (lt_irrefl b)
    · exact Or.inr ⟨ha, hb, p.2 a b c d hab hbc hcd hac hbd⟩⟩

/-- The noncrossing partition of `n + 1` points obtained from a noncrossing partition `p` of `n`
points by inserting a new point at the place `i`, which is a block by itself. The old points keep
their order and their blocks: the point `a` becomes `i.succAbove a`, that is `a` if `a < i` and
`a + 1` otherwise.

See more: standard textbooks -/
def insertSingleton (i : Fin (n + 1)) (p : NoncrossingPartition n) :
    NoncrossingPartition (n + 1) :=
  ⟨{ r := fun a b => a = b ∨ ∃ x y, i.succAbove x = a ∧ i.succAbove y = b ∧ p.1 x y
     iseqv := by
      refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
      · rintro a b (rfl | ⟨x, y, hx, hy, h⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨y, x, hy, hx, p.1.symm h⟩
      · rintro a b c (rfl | ⟨x, y, hx, hy, h⟩) (rfl | ⟨y', z, hy', hz, h'⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨y', z, hy', hz, h'⟩
        · exact Or.inr ⟨x, y, hx, hy, h⟩
        · obtain rfl : y = y' := i.succAbove_right_injective (hy.trans hy'.symm)
          exact Or.inr ⟨x, z, hx, hz, p.1.trans h h'⟩ }, by
    rintro a b c d hab hbc hcd (rfl | ⟨x, z, rfl, rfl, hxz⟩) (rfl | ⟨y, w, rfl, rfl, hyw⟩)
    · exact absurd (hab.trans hbc) (lt_irrefl a)
    · exact absurd (hab.trans hbc) (lt_irrefl a)
    · exact absurd (hbc.trans hcd) (lt_irrefl b)
    · rw [i.strictMono_succAbove.lt_iff_lt] at hab hbc hcd
      exact Or.inr ⟨x, y, rfl, rfl, p.2 x y z w hab hbc hcd hxz hyw⟩⟩

end Published.Combinatorics.NoncrossingPartition
