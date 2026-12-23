/-
The difference of the restrictions of two functions to the intersection of their domains.
-/
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The difference of restrictions

For subsets `A` and `B` of a space, a continuous function on `A` and one on `B` have a difference
on `A ∩ B`.  This is the first map after the global functions in the Mayer–Vietoris sequence.

## Main definition

* `Published2.RestrictionDifference.restrictionDifference A B G`: the difference of restrictions.
-/

namespace Published2.RestrictionDifference

/-- The **difference of restrictions** for two subsets `A` and `B` of a space: it sends a pair of
continuous functions `f` on `A` and `g` on `B`, with values in a topological abelian group `G`, to
`f - g` on `A ∩ B`.  For two open sets that cover the space this is the differential of the Čech
complex `Γ(A) × Γ(B) → Γ(A ∩ B)` of the sheaf of continuous functions with values in `G`, which for
discrete `G` is the constant sheaf; so it is the map `H⁰(A) ⊕ H⁰(B) → H⁰(A ∩ B)` of the
Mayer–Vietoris sequence.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.74.
See more: Stacks Project, Tag 01EB
Convention: the sheaf of continuous functions on a topological space; the first function counts positively; `A` and `B` may be any subsets, where the source has two open sets that cover the space. -/
def restrictionDifference {X : Type*} [TopologicalSpace X] (A B : Set X) (G : Type*)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] :
    C(A, G) × C(B, G) →+ C(↥(A ∩ B), G) where
  toFun p := p.1.comp (.inclusion Set.inter_subset_left) -
    p.2.comp (.inclusion Set.inter_subset_right)
  map_zero' := by ext; simp
  map_add' p q := by ext; simp [add_sub_add_comm]

end Published2.RestrictionDifference
