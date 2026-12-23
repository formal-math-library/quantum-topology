import Canon.RingTheory.Coalgebra.CartierDuality
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Topology.Algebra.LinearTopology

open CategoryTheory

universe u v

/-- A topological vector space `V` over a (discrete) field `κ` is *linearly compact* if it is
linearly topologised (the open subspaces form a basis of neighbourhoods of `0`), Hausdorff, and
every family of closed affine subspaces of `V` with the finite intersection property has nonempty
intersection.
See more: Lurie, Elliptic Cohomology II: Orientations, §1.3, unnumbered, prose (p. 30).
Catalogue: ht-def-linearly-compact-topological-vector-space-algebra. -/
class IsLinearlyCompact (κ : Type u) (V : Type v) [Field κ] [AddCommGroup V] [Module κ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] : Prop
    extends IsLinearTopology κ V, T2Space V where
  /-- A family of closed affine subspaces any finitely many of which meet has a common point. -/
  nonempty_iInter_of_finite : ∀ 𝒮 : Set (AffineSubspace κ V),
    (∀ s ∈ 𝒮, IsClosed (s : Set V)) →
    (∀ F : Finset (AffineSubspace κ V), ↑F ⊆ 𝒮 → (⋂ s ∈ F, (s : Set V)).Nonempty) →
    (⋂ s ∈ 𝒮, (s : Set V)).Nonempty

variable (κ : Type u) [Field κ]

/-- Bundled linearly compact topological algebras over `κ`: (not necessarily
commutative) topological `κ`-algebras, multiplication jointly continuous, whose underlying
topological vector space is linearly compact.
See more: Lurie, Elliptic Cohomology II: Orientations, §1.3, unnumbered, prose (p. 30).
Catalogue: ht-def-linearly-compact-topological-vector-space-algebra. -/
structure LinearlyCompactAlgCat where
  /-- The underlying type. -/
  carrier : Type v
  [ring : Ring carrier]
  [algebra : Algebra κ carrier]
  [topologicalSpace : TopologicalSpace carrier]
  [isTopologicalRing : IsTopologicalRing carrier]
  [isLinearlyCompact : IsLinearlyCompact κ carrier]

namespace LinearlyCompactAlgCat

attribute [instance] ring algebra topologicalSpace isTopologicalRing isLinearlyCompact

/-- A linearly compact topological algebra, as a type.
See more: Lurie, Elliptic Cohomology II: Orientations, §1.3, unnumbered, prose (p. 30).
Catalogue: ht-def-linearly-compact-topological-vector-space-algebra. -/
instance : CoeSort (LinearlyCompactAlgCat.{u, v} κ) (Type v) := ⟨carrier⟩

/-- The object of `LinearlyCompactAlgCat κ` given by a linearly compact topological algebra `A`.
See more: Lurie, Elliptic Cohomology II: Orientations, §1.3, unnumbered, prose (p. 30).
Catalogue: ht-def-linearly-compact-topological-vector-space-algebra. -/
abbrev of (A : Type v) [Ring A] [Algebra κ A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsLinearlyCompact κ A] : LinearlyCompactAlgCat.{u, v} κ :=
  ⟨A⟩

/-- Morphisms of linearly compact topological algebras are continuous `κ`-algebra homomorphisms.
See more: Lurie, Elliptic Cohomology II: Orientations, §1.3, unnumbered, prose (p. 30).
Catalogue: ht-def-linearly-compact-topological-vector-space-algebra. -/
instance : Category (LinearlyCompactAlgCat.{u, v} κ) where
  Hom A B := A →A[κ] B
  id A := ContinuousAlgHom.id κ A
  comp f g := g.comp f
  id_comp := ContinuousAlgHom.comp_id
  comp_id := ContinuousAlgHom.id_comp
  assoc _ _ _ := rfl

end LinearlyCompactAlgCat
