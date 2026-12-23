/-
The pure braids of simple tree claspers.
-/
import Canon.Braid.Pure
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Ring.Int.Units

/-!
# The pure braids of simple tree claspers

Surgery along a simple tree clasper whose leaves are discs around different strands changes these
strands by a pure braid.  If the tree lies in a standard position, along the strands, this braid is
an iterated commutator of clasps, taken along the tree.

## Main definitions

* `Published2.Braid.IsTreeCommutator s b`: the braid `b` is such a commutator for a tree with leaves
  at the strands in `s`.
-/

namespace Published2.Braid

open _root_.Braid
open scoped commutatorElement

/-- The braid `b` on `n` strands is an **iterated commutator along a tree** whose leaves are the
strands in `s`: a commutator of the generators `A i j` of the pure braid group and their inverses,
which are clasps of two strands, bracketed as the tree says.  For a tree with two leaves `i` and `j`
it is a clasp, a full twist of these two strands in one of the two senses.  A larger tree arises
when a new leaf `j` is attached next to a leaf `i`, so that both end at the same node; then the
braid of the smaller tree is replaced by its commutator with a clasp of the strands `i` and `j`.

See more: standard textbooks
See more: habiro-claspers p.66
Convention: the tree lies in a standard position, for which its clasps are the Artin generators of the pure braid group; other positions give conjugates of these clasps. Clasps of both senses occur because the edges of a clasper may be twisted. -/
inductive IsTreeCommutator {n : ℕ} : Finset (Fin n) → BraidGroup n → Prop
  /-- A clasp of two strands. -/
  | clasp {i j : Fin n} (h : i ≠ j) (e : ℤˣ) :
      IsTreeCommutator {i, j} (PureBraidGroup.A i j ^ (e : ℤ))
  /-- The commutator for a new leaf `j` next to the leaf `i`. -/
  | grow {s : Finset (Fin n)} {b : BraidGroup n} {i j : Fin n} (h : IsTreeCommutator s b)
      (hi : i ∈ s) (hj : j ∉ s) (e : ℤˣ) :
      IsTreeCommutator (insert j s) ⁅b, PureBraidGroup.A i j ^ (e : ℤ)⁆

end Published2.Braid
