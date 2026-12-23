import Canon.CategoryTheory.Limits.Basic
import Canon.Topology.Category.TopCat.Limits.Sequential
import Mathlib.Topology.Path

universe u u₁ v₁

open CategoryTheory

namespace TopCat

variable {Γ : Type u₁} [Quiver.{v₁} Γ]

/-- The *limit* `lim X` of a diagram of spaces `X : Γ ⥤q TopCat` over an oriented graph `Γ`.
It is the subspace of the product `∏ v, X v` of those tuples `(x_v)` with `f_e(x_v) = x_w` for
every edge `e : v ⟶ w`. The topology is the subspace topology of the product topology (the
instance below). This is the dual of the amalgamation `TopCat.Amalgamation X`. Degenerate cases:
the empty graph has a one-point limit (the empty product), and a graph without edges has the
product of its vertex spaces as limit. No commutativity of the diagram is assumed.

Original citation: Hatcher, Algebraic Topology, §4.H.
See more: Stacks Project, Tag 08ZT, definition of lim X; Sharifi, Group and Galois Cohomology;
Sharifi, Algebraic Number Theory.
Catalogue: ht-def-inverse-limit. -/
def DiagramLimit (X : Γ ⥤q TopCat.{u}) : Type (max u₁ u) :=
  {x : ∀ v, X.obj v // ∀ ⦃v w : Γ⦄ (e : v ⟶ w), (X.map e).hom (x v) = x w}

namespace DiagramLimit

variable (X : Γ ⥤q TopCat.{u})

/-- The topology of the limit `lim X`: the subspace topology inherited from the product
`∏ v, X v`.

Original citation: Hatcher, Algebraic Topology, §4.H.
See more: Stacks Project, Tag 08ZT, definition of lim X; Sharifi, Group and Galois Cohomology;
Sharifi, Algebraic Number Theory.
Catalogue: ht-def-inverse-limit. -/
instance : TopologicalSpace (DiagramLimit X) :=
  instTopologicalSpaceSubtype

/-- The projection `lim X → X v` onto the vertex space `X v`, the restriction of the projection
of the product `∏ v, X v`.

Original citation: Hatcher, Algebraic Topology, §4.H.
See more: Stacks Project, Tag 08ZT, definition of lim X; Sharifi, Group and Galois Cohomology;
Sharifi, Algebraic Number Theory.
Catalogue: ht-def-inverse-limit. -/
def π (v : Γ) (x : DiagramLimit X) : X.obj v :=
  x.1 v

end DiagramLimit

/-- The *homotopy limit* `∇X` of a diagram of spaces `X : Γ ⥤q TopCat` over an oriented graph
`Γ`. A point is a point `pt v` of each vertex space `X v` together with, for each edge
`e : v ⟶ w`, a path `path e` in `X w` from `f_e(pt v)` to `pt w`. The topology (the instance
below) is the subspace topology of `∏ v, X v × ∏ e, C(I, X w)`, with the compact-open topology on
path spaces. This is the dual of the realization `ΔX`. Degenerate cases: a graph without edges
has the product of its vertex spaces as homotopy limit. Where all the paths are constant, the
points are those of `lim X` (`TopCat.DiagramLimit X`).

Original citation: Hatcher, Algebraic Topology, §4.H.
See more: Malkiewich, Spectra and stable homotopy theory; Dugger, A primer on homotopy colimits,
definition of ∇X.
Catalogue: ht-def-homotopy-limit-4. -/
structure HomotopyLimit (X : Γ ⥤q TopCat.{u}) : Type (max u₁ v₁ u) where
  /-- The point `x_v` of the vertex space `X v`. -/
  pt : ∀ v, X.obj v
  /-- The path `γ_e` in `X w` from `f_e(x_v)` to `x_w`, for an edge `e : v ⟶ w`. -/
  path : ∀ ⦃v w : Γ⦄ (e : v ⟶ w), Path ((X.map e).hom (pt v)) (pt w)

namespace HomotopyLimit

variable (X : Γ ⥤q TopCat.{u})

/-- The topology of the homotopy limit `∇X`: the topology induced by recording each point as the
tuple `(x_v)_v` together with the family `(γ_e)_e` of paths, in
`(∏ v, X v) × ∏ v w (e : v ⟶ w), C(I, X w)`, with the compact-open topology on `C(I, X w)`. The
edges are indexed through `PLift`, since `Quiver.{v₁}` lets an edge type be a proposition.

Original citation: Hatcher, Algebraic Topology, §4.H.
See more: Malkiewich, Spectra and stable homotopy theory; Dugger, A primer on homotopy colimits,
definition of ∇X.
Catalogue: ht-def-homotopy-limit-4. -/
instance : TopologicalSpace (HomotopyLimit X) :=
  TopologicalSpace.induced
    (fun p : HomotopyLimit X =>
      ((p.pt, fun _ _ e => (p.path e.down).toContinuousMap) :
        (∀ v, X.obj v) × ∀ (v w : Γ) (_ : PLift (v ⟶ w)), C(unitInterval, X.obj w)))
    inferInstance

end HomotopyLimit

end TopCat
