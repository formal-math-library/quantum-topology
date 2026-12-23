/-
Singular chains that represent the orientation class of a subset of an oriented manifold.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.Manifold.Orientation
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Chains that represent the orientation

An orientation of a manifold `M` of dimension `n` selects a generator `θ_x` of the infinite cyclic
group `H_n(M, M ∖ {x}; ℤ)` at every interior point `x`: the class of a small affine simplex around
`x` in a chart whose edge vectors form a positive basis.  For a compact set `K` of interior points
there is exactly one class `θ_K` in `H_n(M, M ∖ K; ℤ)` that restricts to `θ_x` at every `x ∈ K`.
This file says which singular chains represent these classes.

## Main definitions

* `Published2.LocalOrientation.Represents o z x`: the chain `z` represents `θ_x`.
* `Published2.LocalOrientation.RepresentsAlong o K z`: the chain `z` is a cycle modulo `M ∖ K` and
  represents `θ_x` for every `x ∈ K`.
-/

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace Published2.LocalOrientation

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

open Classical in
/-- The singular `n`-chain `z` of the oriented manifold `M` **represents the local orientation** at
the point `x`: it is a cycle modulo `M ∖ {x}` in the class `θ_x ∈ H_n(M, M ∖ {x}; ℤ)` that the
orientation `o` selects.

In full: `n` is the dimension of `M`, and there is an affine simplex in the preferred chart at `x`,
with vertices `a_0, …, a_n` and the image of `x` in its open interior, such that `z` differs from
`± τ` by the sum of a boundary and a chain in `M ∖ {x}`. Here `τ` is the affine simplex read in `M`,
and the sign is `+` when the edge vectors `a_1 - a_0, …, a_n - a_0` form a positive basis of the
tangent space at `x`, and `-` when they form a negative one.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.173.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Lemmas 86.3–86.4; Proposition 86.11; Cohen,
Bundles, Homotopy, and Manifolds, Definition 1.2
Convention: a simplex is positive when `(a_1 - a_0, …, a_n - a_0)` is a positive basis, and a point of a manifold of dimension 0 counts with its sign; no chain represents the orientation at a boundary point. -/
def Represents (o : Manifold.Orientation I M) {n : ℕ} (z : singularChain M n) (x : M) : Prop :=
  ∃ (h : n = finrank ℝ E) (a : Fin (n + 1) → E) (b : Basis (Fin n) ℝ (TangentSpace I x))
    (t₀ : stdSimplex ℝ (Fin (n + 1))) (τ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌),
    (∀ i, b i = a i.succ - a 0) ∧ (∀ k, 0 < t₀ k) ∧ ∑ k, t₀ k • a k = extChartAt I x x ∧
      (∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t k • a k ∈ (extChartAt I x).target ∧
        TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋n⦌) τ t =
          (extChartAt I x).symm (∑ k, t k • a k)) ∧
      z - Finsupp.single τ (if (b.reindex (finCongr h)).orientation = o.toFun x then 1 else -1) ∈
        LinearMap.range (singularChainBoundary M (n + 1)) ⊔ singularChainsIn M {x}ᶜ n

/-- The singular `n`-chain `z` of the oriented manifold `M` of dimension `n` **represents the
orientation along `K`**: it is a cycle modulo `M ∖ K`, that is, its boundary is a chain in `M ∖ K`,
and at every point `x` of `K` it represents the local orientation `θ_x`. For compact `K` such a
chain represents the class `θ_K ∈ H_n(M, M ∖ K; ℤ)` which restricts to `θ_x` for all `x ∈ K`.

See more: fnop-foundations-four-manifolds p.140
Convention: `K` is any set of interior points, compact or not; the source has the class `θ_K`, and this is the statement that the chain `z` lies in it. -/
def RepresentsAlong (o : Manifold.Orientation I M) (K : Set M) {n : ℕ} (z : singularChain M n) :
    Prop :=
  n = finrank ℝ E ∧ singularChainBoundary M n z ∈ singularChainsIn M Kᶜ (n - 1) ∧
    ∀ x ∈ K, Represents o z x

end Published2.LocalOrientation
