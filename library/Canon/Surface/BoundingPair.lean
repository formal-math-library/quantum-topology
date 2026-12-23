/-
Bounding pairs of simple closed curves.
-/
import Canon.Surface.Curve
import Canon.Surface.Intersection

/-!
# Bounding pairs

Two disjoint simple closed curves of a surface which together separate it, while neither does
alone, are homologous for suitable directions, so that the product of the twist about the one
with the inverse twist about the other acts trivially on homology.

## Main definitions

* `Surface.IsBoundingPair a b`: the curves `a` and `b` form a bounding pair.
-/

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- The subsets `a` and `b` of the surface `X` form a **bounding pair**: they are disjoint simple
closed curves, neither of them separates `X`, the complement of their union has exactly two
connected components, and no isotopy of `X` with compact support carries the one onto the other.

See more: hain-looijenga-mapping-class-groups p.21
See more: putman-johnson-homomorphism-its p.9
Convention: curves are subsets, without direction, of any topological space; that each alone does not separate is part of the notion, as in Putman, whose curves are homologous; in a surface with boundary, that the curves avoid the boundary is said where the notion is used. -/
def IsBoundingPair (a b : Set X) : Prop :=
  IsSimpleClosedCurve a ∧ IsSimpleClosedCurve b ∧ Disjoint a b ∧
    IsConnected aᶜ ∧ IsConnected bᶜ ∧ Nat.card (ConnectedComponents ↥(a ∪ b)ᶜ) = 2 ∧
    ¬ IsotopicWithCompactSupport a b

end Surface
