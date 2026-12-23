import Canon.Topology.PiecewiseLinear.CombinatorialManifold

open Set Filter Topology
open scoped Manifold ContDiff

namespace Geometry.SimplicialComplex

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {G H : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- Auxiliary: the immersion clause alone of a piecewise-differentiable homeomorphism, on any map
`φ : |K| → M` from any simplicial complex to a manifold with boundary or corners (no
homeomorphism, no combinatorial manifold, no smoothness of `M`). A *piecewise smooth immersion*,
read in charts: on each closed simplex `σ` of `K`, near
each `x ∈ σ` the chart expression `extChartAt I (φ x) ∘ φ` agrees on `σ` with some map
into the model vector space, smooth on a neighbourhood of `x`, whose derivative at `x` is
injective on the tangent directions of `σ`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, p. 60,
prose (auxiliary; the printed notion is `IsPiecewiseDifferentiableHomeomorphism`).
Catalogue: qt-def-piecewise-differentiable-homeomorphism. -/
def IsPiecewiseSmoothImmersion (K : SimplicialComplex ℝ E') (I : ModelWithCorners ℝ G H)
    (φ : K.space → M) : Prop :=
  ∀ s ∈ K.faces, ∀ x : K.space, (x : E') ∈ convexHull ℝ (s : Set E') →
    ∃ g : E' → G, ∃ U ∈ 𝓝 (x : E'), ContDiffOn ℝ ∞ g U ∧
      (∀ y : K.space, (y : E') ∈ U ∩ convexHull ℝ (s : Set E') →
        φ y ∈ (extChartAt I (φ x)).source ∧ g y = extChartAt I (φ x) (φ y)) ∧
      ∀ v ∈ vectorSpan ℝ (s : Set E'), fderiv ℝ g x v = 0 → v = 0

open scoped Classical in
/-- A homeomorphism `φ : |K| ≃ₜ M` from a combinatorial `n`-manifold `K` to a smooth manifold
`M` (modelled on `I`) is piecewise differentiable when it restricts to a smooth immersion on
each simplex of `K` (`IsPiecewiseSmoothImmersion`).
Our form: the dimension `n` is a parameter (the source names none); the combinatorial-manifold
clause is a conjunct, so the predicate is false for any other `K`; the model `I` may have
boundary or corners (the source says smooth manifold).
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, p. 60,
prose.
Catalogue: qt-def-piecewise-differentiable-homeomorphism. -/
def IsPiecewiseDifferentiableHomeomorphism (K : SimplicialComplex ℝ E') (n : ℕ)
    (I : ModelWithCorners ℝ G H) [IsManifold I ∞ M] (φ : K.space ≃ₜ M) : Prop :=
  K.IsCombinatorialManifold n ∧ K.IsPiecewiseSmoothImmersion I φ

end Geometry.SimplicialComplex
