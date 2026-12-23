import Canon.Other.Proofs.Manifold.Orientation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Convex.Hull

/-!
# Fundamental cycles of oriented manifolds

A singular chain of top degree is a fundamental cycle when its boundary lies in the boundary of
the manifold and it induces the given local orientation at every interior point. Its class in
`Hₙ(M, ∂M)` is the fundamental class.
-/

noncomputable section

open Module Set
open scoped Manifold

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

/-- The simplex `σ` is straight in the chart at `x`, has `x` in its interior, and has sign `s` for
the orientation: the frame of its edges at the first vertex is positive for `s = 1` and negative
for `s = -1`. -/
def IsLocalOrientationSimplex (o : ManifoldOrientation I M) (x : M) {n : ℕ}
    (σ : SingularSimplex M n) (s : ℤ) : Prop :=
  ∃ (h : finrank ℝ E = n) (v : Fin (n + 1) → E),
    convexHull ℝ (range v) ⊆ (extChartAt I x).target ∧
    (∃ t : stdSimplex ℝ (Fin (n + 1)), (∀ k, 0 < t k) ∧
      ∑ k, t k • v k = extChartAt I x x) ∧
    (∀ t : stdSimplex ℝ (Fin (n + 1)), σ t = (extChartAt I x).symm (∑ k, t k • v k)) ∧
    ((s = 1 ∧ IsPositiveFrame (o.orient x) fun k ↦ v (Fin.cast h k).succ - v 0) ∨
      (s = -1 ∧ IsPositiveFrame (-o.orient x) fun k ↦ v (Fin.cast h k).succ - v 0))

/-- A singular `n`-chain `c` on an oriented `n`-manifold is a fundamental cycle: its boundary is
supported in the boundary of the manifold, and at each interior point `x` it agrees, up to a
boundary and chains missing `x`, with a small positively oriented simplex around `x`. Thus its
image in `Hₙ(M, M ∖ x)` is the local orientation at every interior point.


-/
def IsFundamentalCycle (o : ManifoldOrientation I M) {n : ℕ} (c : singularChains M n) : Prop :=
  (singularChainComplex M).d n (n - 1) c ∈ chainsWithin (I.boundary M) (n - 1) ∧
    ∀ x : M, I.IsInteriorPoint x → ∃ (σ : SingularSimplex M n) (s : ℤ)
      (b : singularChains M (n + 1)), IsLocalOrientationSimplex o x σ s ∧
        c - s • σ.toChain - singularBoundary M n b ∈ chainsWithin {x}ᶜ n

/-- On a manifold without boundary a fundamental cycle is a cycle. -/
theorem IsFundamentalCycle.isSingularCycle [BoundarylessManifold I M]
    {o : ManifoldOrientation I M} {n : ℕ} {c : singularChains M n}
    (h : IsFundamentalCycle o c) : IsSingularCycle c := by
  have := h.1
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, chainsWithin_empty,
    AddSubgroup.mem_bot] at this
  exact this

end Canon

end
