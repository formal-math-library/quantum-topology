import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

section Smooth

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {G H : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- A map `φ : |K| → M` from the polyhedron of a simplicial complex to a smooth manifold is
*piecewise differentiable* if it is a smooth immersion on every closed simplex `σ` of `K`: near
each point `x` of `σ`, the map read in the chart at `φ x` is on `σ` the restriction of a smooth
map from a neighbourhood of `x` to the model vector space, and the derivative of that map at `x`
is injective on the directions of `σ`.

The smooth map goes to the model vector space, not to `M`, so that it may leave the range of the
chart: a simplex may end on the boundary of `M`, as in every triangulation of an interval.

The source (Douglas and Reutter, *Fusion 2-categories and a state-sum invariant for 4-manifolds*,
p. 60) speaks of homeomorphisms from combinatorial manifolds to closed smooth manifolds. Here `K`
is any complex and `φ` any map, injective or not, and `M` may have boundary and corners.
`Geometry.SimplicialComplex.IsPiecewiseDifferentiableHomeomorphism` asks for the homeomorphism and
the combinatorial manifold too. -/
def IsPiecewiseDifferentiable (K : SimplicialComplex ℝ E') (I : ModelWithCorners ℝ G H)
    (φ : K.space → M) : Prop :=
  ∀ s ∈ K.faces, ∀ x : K.space, (x : E') ∈ convexHull ℝ (s : Set E') →
    ∃ g : E' → G, ∃ U ∈ 𝓝 (x : E'), ContDiffOn ℝ ∞ g U ∧
      (∀ y : K.space, (y : E') ∈ U ∩ convexHull ℝ (s : Set E') →
        φ y ∈ (extChartAt I (φ x)).source ∧ g y = extChartAt I (φ x) (φ y)) ∧
      ∀ v ∈ vectorSpan ℝ (s : Set E'), fderiv ℝ g x v = 0 → v = 0

end Smooth

end Geometry.SimplicialComplex

open Geometry

open scoped Classical in
structure PLManifold (n : ℕ) (M : Type*) [TopologicalSpace M] where
  N : ℕ
  complex : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))
  isCombinatorialManifoldWithBoundary : complex.IsCombinatorialManifoldWithBoundary n
  homeo : complex.space ≃ₜ M

/-- A piecewise linear map between piecewise linear manifolds `(M, K, φ)` and `(M', K', φ')`: a
map `f : M → M'` whose transport `φ'⁻¹ ∘ f ∘ φ : |K| → |K'|` is piecewise linear as a map of
polyhedra (`Geometry.SimplicialComplex.IsPLMap`), that is, affine on each simplex of some
subdivision of `K`.

Convention: the realisations may lie in any Euclidean space, so affine stands for linear; the dimensions of the two manifolds may differ; maps between polyhedra of arbitrary finite complexes are `Geometry.SimplicialComplex.IsPLMap`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.60
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: douglas-reutter-fusion-2-categories-4-manifolds p.60 -/
def PLManifold.IsPLMap {n m : ℕ} {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    (X : PLManifold n M) (Y : PLManifold m M') (f : M → M') : Prop :=
  X.complex.IsPLMap fun x => (Y.homeo.symm (f (X.homeo x)) : EuclideanSpace ℝ (Fin Y.N))
