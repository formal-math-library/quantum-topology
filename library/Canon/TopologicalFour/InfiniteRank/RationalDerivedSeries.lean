/-
The rational derived series of a group.
-/
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Torsion

/-!
# The rational derived series

Each term of the rational derived series consists of the elements of the term before with a
non-zero power among the products of commutators of that term: it is the kernel of the map of
that term to its abelianisation modulo torsion.

## Main definitions

* `TopologicalFour.rationalDerivedSeries G n`: the `n`-th term.
-/

namespace TopologicalFour

/-- The **rational derived series** of a group `G`: it starts with `G`, and the term after `H`
consists of the elements of `H` whose class in the abelianisation of `H` is torsion.

See more: chl-knot-concordance-higher p.9
Convention: the elements of finite order of the abelianisation form a subgroup, whose preimage is the next term; it is taken inside the whole group. -/
def rationalDerivedSeries (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | n + 1 =>
    ((CommGroup.torsion (Abelianization ↥(rationalDerivedSeries G n))).comap Abelianization.of).map
      (rationalDerivedSeries G n).subtype

end TopologicalFour
