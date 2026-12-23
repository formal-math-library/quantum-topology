/-
The lattice of noncrossing partitions: its least and greatest element, its meet and its rank.
-/
import Canon.Combinatorics.NoncrossingPartition
import Mathlib.Data.Set.Card
import Mathlib.Data.Setoid.Partition

/-!
# The lattice of noncrossing partitions

The noncrossing partitions of `n` points, ordered by refinement, form a bounded graded lattice.

## Main definitions

* `Published.Combinatorics.NoncrossingPartition.singletons n`: the least element, all of whose
  blocks are singletons.
* `Published.Combinatorics.NoncrossingPartition.oneBlock n`: the greatest element, with one block.
* `Published.Combinatorics.NoncrossingPartition.meet p q`: the meet, the common refinement.
* `Published.Combinatorics.NoncrossingPartition.rank p`: the rank, `n` minus the number of blocks.
-/

namespace Published.Combinatorics.NoncrossingPartition

variable {n : ℕ}

/-- The partition into singletons is noncrossing. -/
theorem isNoncrossing_bot (n : ℕ) : (⊥ : Setoid (Fin n)).IsNoncrossing :=
  fun _ _ _ _ hab hbc _ hac _ => absurd hac (hab.trans hbc).ne

/-- The partition with one block is noncrossing. -/
theorem isNoncrossing_top (n : ℕ) : (⊤ : Setoid (Fin n)).IsNoncrossing :=
  fun _ _ _ _ _ _ _ _ _ => trivial

/-- The common refinement of two noncrossing partitions is noncrossing. -/
theorem isNoncrossing_inf {r s : Setoid (Fin n)} (hr : r.IsNoncrossing) (hs : s.IsNoncrossing) :
    (r ⊓ s).IsNoncrossing :=
  fun a b c d hab hbc hcd hac hbd =>
    ⟨hr a b c d hab hbc hcd hac.1 hbd.1, hs a b c d hab hbc hcd hac.2 hbd.2⟩

/-- The least noncrossing partition of `n` points: each block is a single point.

See more: brady-mccammond-braids-posets-orthoschemes p.26 -/
def singletons (n : ℕ) : NoncrossingPartition n :=
  ⟨⊥, isNoncrossing_bot n⟩

/-- The greatest noncrossing partition of `n` points: all points lie in one block.

See more: brady-mccammond-braids-posets-orthoschemes p.26 -/
def oneBlock (n : ℕ) : NoncrossingPartition n :=
  ⟨⊤, isNoncrossing_top n⟩

/-- The meet of two noncrossing partitions, their common refinement: two points lie in one block of
it when they lie in one block of `p` and in one block of `q`, so that its blocks are the non-empty
intersections of a block of `p` with a block of `q`.

See more: brady-mccammond-braids-posets-orthoschemes p.26 -/
def meet (p q : NoncrossingPartition n) : NoncrossingPartition n :=
  ⟨p.1 ⊓ q.1, isNoncrossing_inf p.2 q.2⟩

/-- The rank of a noncrossing partition of `n` points: `n` minus the number of its blocks.

See more: brady-mccammond-braids-posets-orthoschemes p.26 -/
noncomputable def rank (p : NoncrossingPartition n) : ℕ :=
  n - p.1.classes.ncard

end Published.Combinatorics.NoncrossingPartition
