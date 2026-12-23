/-
Subsets of a group that lie in finitely many cosets of a subgroup.
-/
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Set.Finite.Basic

/-!
# Subsets that are finite modulo a subgroup

Let `H` be a subgroup of a group `G`.  The ends of the pair `(G, H)` are the ends of the quotient of
`G` by `H` on the left.  In the group itself the finite subsets of this quotient become the subsets
that lie in finitely many right cosets `H g`.

## Main definition

* `Published2.RelativeEnds.IsHFinite H A`: the subset `A` lies in finitely many right cosets of `H`.
-/

open scoped Pointwise

namespace Published2.RelativeEnds

/-- The subset `A` of the group `G` is **`H`-finite**, for a subgroup `H` of `G`: it is contained in
the union `⋃ H g`, `g ∈ F`, of finitely many right cosets of `H`.

See more: standard notion (P. Scott, Ends of pairs of groups)
Convention: a right coset is a set `H g`. -/
def IsHFinite {G : Type*} [Group G] (H : Subgroup G) (A : Set G) : Prop :=
  ∃ F : Set G, F.Finite ∧ A ⊆ (H : Set G) * F

end Published2.RelativeEnds
