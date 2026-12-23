/-
Surfaces in 3-manifolds that are boundary π₁-injective.
-/
import Canon.TopManifold.Boundary
import Mathlib.Topology.Homotopy.Path

/-!
# Boundary π₁-injective surfaces

A surface `S` in a 3-manifold `M` has two conditions against arcs that slide into the boundary.
`Manifold3.IsBoundaryIncompressible S` is about the arcs embedded in `S`.  The condition of this
file is about all paths of `S`, so it says that the map from the homotopy classes of paths of
`(S, ∂S)` to those of `(M, ∂M)` sends only trivial classes to trivial ones.

## Main definition

* `Published2.ThreeManifold.IsBoundaryPi1Injective S`: the surface `S` is boundary π₁-injective.
-/

namespace Published2.ThreeManifold

variable {M : Type*} [TopologicalSpace M]

/-- The surface `S` in the 3-manifold `M` is *boundary π₁-injective*: a path of `S` with both ends
on `∂S` that is homotopic in `M` to a path of `∂M` is already homotopic in `S` to a path of `∂S`.
All homotopies keep the ends fixed.

See more: purcell-hyperbolic-knot-theory p.252 ; kalfagianni-tran-knot-cabling p.5
Convention: the arcs of the first source are read as paths, as in the second, so they may cross themselves; for a one-sided surface this asks more. The predicate is stated for any subset S of a space M; ∂S and ∂M are its boundary points as a 2-manifold and those of M as a 3-manifold. -/
def IsBoundaryPi1Injective (S : Set M) : Prop :=
  ∀ (x y : S) (α : Path x y), x ∈ TopManifold.boundary 2 S → y ∈ TopManifold.boundary 2 S →
    (∃ β : Path (x : M) y, (∀ t, β t ∈ TopManifold.boundary 3 M) ∧
      (α.map continuous_subtype_val).Homotopic β) →
    ∃ γ : Path x y, (∀ t, γ t ∈ TopManifold.boundary 2 S) ∧ α.Homotopic γ

end Published2.ThreeManifold
