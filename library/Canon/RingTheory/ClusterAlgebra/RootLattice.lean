import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The root lattice in rank two

The lattice `Q = ℤα₁ ⊕ ℤα₂` of a `2 × 2` Cartan matrix `[[2, -b], [-c, 2]]`: a free abelian group
of rank two with a fixed basis of two simple roots. The lattice itself does not involve `b` and
`c`; they enter through the reflections and the roots, which live in `Q`.
-/

universe u

namespace CartanMatrix.RankTwo

/-- A root lattice of rank two: an abelian group `carrier` together with two elements
`simpleRoot 0` and `simpleRoot 1`, the simple roots `α₁` and `α₂`, which are linearly independent
over `ℤ` and generate `carrier`. Thus `carrier = ℤα₁ ⊕ ℤα₂` is free of rank two with the simple
roots as its fixed basis.
See more: fomin-zelevinsky-cluster-algebras-i p.21
See more: fomin-zelevinsky-cluster-algebras-i p.22 -/
structure RootLattice where
  /-- The underlying abelian group `Q`. -/
  carrier : Type u
  /-- The group structure of `Q`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The simple roots `α₁ = simpleRoot 0` and `α₂ = simpleRoot 1`. -/
  simpleRoot : Fin 2 → carrier
  /-- The simple roots are linearly independent over `ℤ`. -/
  linearIndependent : LinearIndependent ℤ simpleRoot
  /-- The simple roots generate `Q`. -/
  span_eq_top : Submodule.span ℤ (Set.range simpleRoot) = ⊤

/-- The group structure carried by a root lattice. -/
instance RootLattice.instAddCommGroup (Q : RootLattice.{u}) : AddCommGroup Q.carrier :=
  Q.addCommGroup

end CartanMatrix.RankTwo
