/-
Piecewise-linear maps from polyhedra to piecewise-linear manifolds.
-/
import Canon.PL.Groupoid
import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Piecewise-linear maps into a piecewise-linear manifold

A polyhedron is here a subset `P` of a real normed space `V`, such as the square
`Set.Icc (-1 : Fin 2 → ℝ) 1` or the boundary of a cube.  A map from `P` to a piecewise-linear
manifold `M` modelled on `I : H → E` is piecewise linear when it is continuous and, read in any
chart of the maximal piecewise-linear atlas of `M`, it is near every point a selection among
finitely many affine maps `V → E`.

## Main definitions

* `PL.IsPLMap I g`: the map `g : P → M` is piecewise linear.
-/

open Set Filter Topology

namespace PL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A map `g : P → M` from a subset `P` of a real normed space `V` to a piecewise-linear manifold
`M` modelled on `I : H → E` is *piecewise linear* if it is continuous and, for every chart `e` of
the maximal piecewise-linear atlas of `M` and every point `p` of `P` with `g p ∈ e.source`, the
coordinate expression `q ↦ I (e (g q))` is near `p` a selection among finitely many affine maps
`V → E` applied to `q`.

The definition is meant for polyhedra `P` (a segment, a square, the boundary of a cube).  A
continuous map from `P` to a normed space that is affine on each of finitely many sets covering
`P`, such as the simplices of a subdivision, is piecewise linear in this sense, and on a compact
`P` there are no others; in finite dimension the sets may be taken closed.  For a set `P` that is
not a polyhedron the formula has no meaning as piecewise linearity and only extends the notion: the
inclusion of a round disc, being the restriction of an affine map, satisfies it.  A
piecewise-linear embedding is an injective piecewise-linear map.

See more: fnop-foundations-four-manifolds p.45 ; douglas-reutter-fusion-2-categories-4-manifolds p.59
Convention: targets are PL manifolds (a vector space has its one chart); piecewise linear means, in charts of the maximal PL atlas, locally a selection among finitely many affine maps; the sources' domains are polyhedra in finite dimension, on any other set this is a default outside them. -/
def IsPLMap (I : ModelWithCorners ℝ E H) [HasGroupoid M (plGroupoid I)] {P : Set V}
    (g : P → M) : Prop :=
  Continuous g ∧ ∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ p : P, g p ∈ e.source →
    IsAffineSelectionAt (Subtype.val : P → V) (fun q => I (e (g q))) p

end PL
