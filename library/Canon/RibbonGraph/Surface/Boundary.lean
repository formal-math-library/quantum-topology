/-
Boundaries of coloured ribbon diagrams over a surface, after Cooke, Excision of skein categories
and factorisation homology, Definition 1.5 (I).
-/
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Boundaries of ribbon diagrams over a surface

The objects of the category of ribbon diagrams over a surface, and of its skein category, are
the finite sets of framed, coloured and directed points of the surface. Here the surface is an
open subset `U` of a manifold `M`, which may be all of `M`; a framed point is a non-zero tangent
vector of `M`, whose base point is the position of the point.

## Main definitions

* `RibbonGraphB.SurfaceBoundary`: finite sets of framed, coloured, directed points of a surface.
-/

open Set Bundle TopologicalSpace
open scoped Manifold

universe u

namespace RibbonGraphB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A boundary of ribbon diagrams over the surface `U`, an open subset of the manifold `M`
modelled on `I`: a finite set of points of `U`, at pairwise distinct positions, each with a
framing, a colour and a direction. These are the objects of the category of ribbon diagrams over
`U` and of its skein category.

An element `(ξ, X, ε)` of `pts` is the point whose position is the base point of the tangent
vector `ξ` of `M`, framed by the non-zero vector `ξ`, coloured by `X` and directed by `ε`, where
`true` is the direction `+` and `false` the direction `-`. For a surface the model vector space
has dimension two; the definition does not use the dimension. Neither does it use smoothness or
an orientation of `M`: as in Mathlib, a tangent vector at a point is a vector of the model
vector space, read in the chart chosen at that point, and on a smooth manifold these are its
tangent vectors. The colours form any type; in the source they are the objects of a strict
ribbon category.

See more: cooke-excision-skein-categories p.5
Convention: the surface is an open subset `U` of a space `M` with charts in `I`, in the source a smooth oriented surface; if charts are not smoothly compatible, tangent vectors are read in the chosen chart at the point. A framing is a non-zero tangent vector. Colours form any type, in the source objects of V. -/
structure SurfaceBoundary (U : Opens M) (C : Type u) where
  /-- The points, as triples of a tangent vector, a colour and a direction. -/
  pts : Set (TangentBundle I M × C × Bool)
  finite : pts.Finite
  mem_surface (a : TangentBundle I M × C × Bool) (ha : a ∈ pts) : a.1.proj ∈ U
  framing_ne_zero (a : TangentBundle I M × C × Bool) (ha : a ∈ pts) : a.1.snd ≠ 0
  position_injective (a : TangentBundle I M × C × Bool) (ha : a ∈ pts)
    (b : TangentBundle I M × C × Bool) (hb : b ∈ pts) (h : a.1.proj = b.1.proj) : a = b

end RibbonGraphB
