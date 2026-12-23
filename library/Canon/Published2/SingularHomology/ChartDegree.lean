/-
The local degree of a singular chain at a point of a manifold, read in a chart.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.Published2.SingularHomology.RelativeCycles
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# The local degree of a chain in a chart

Let `X` be a manifold of dimension `n` and `z` a singular `n`-chain of `X` whose boundary misses the
point `y`.  The group `H_n(X, X ∖ {y}; ℤ)` is infinite cyclic.  A chart of `X` at `y` with values in
`ℝⁿ` selects one of its two generators, the class of a positively oriented affine simplex around
`y`, and the local degree of `z` at `y` is the integer `k` for which the class of `z` is `k` times
this generator: the number of times that `z` covers the neighbourhood of `y`.

## Main definitions

* `Published2.SingularHomology.IsPositiveSimplex φ y τ`: the singular simplex `τ` is affine and
  positively oriented in the chart `φ` and contains `y` in its open interior.
* `Published2.SingularHomology.HasChartDegree φ y z k`: the chain `z` has local degree `k` at `y` in
  the chart `φ`.
* `Published2.SingularHomology.atlasDegree A y z`: the local degree of `z` at `y` for an oriented
  atlas `A`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

universe u

namespace Published2.SingularHomology

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The singular simplex `τ : Δⁿ → X` is a **positively oriented affine simplex around `y`** in the
chart `φ`, a homeomorphism of an open subset of `X` onto an open subset of `ℝⁿ`. That is, `τ` is the
affine simplex of `ℝⁿ` with some vertices `a_0, …, a_n`, which lies in the image of the chart, read
through the inverse of the chart; the edge vectors `a_1 - a_0, …, a_n - a_0` have a positive
determinant; and `y` is a point of the domain of the chart whose image is a point of this simplex
with positive barycentric coordinates. The class of `τ` in `H_n(X, X ∖ {y}; ℤ)` is the local
orientation at `y` given by the chart.

See more: standard textbooks
Convention: `ℝⁿ` has its standard orientation; in dimension zero the point `y` itself is positively oriented. -/
def IsPositiveSimplex (φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) (y : X)
    (τ : C(stdSimplex ℝ (Fin (n + 1)), X)) : Prop :=
  ∃ (a : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (t₀ : stdSimplex ℝ (Fin (n + 1))),
    (∀ t : stdSimplex ℝ (Fin (n + 1)),
      ∑ i, t i • a i ∈ φ.target ∧ τ t = φ.symm (∑ i, t i • a i)) ∧
    0 < (Matrix.of fun i j : Fin n => (a i.succ - a 0) j).det ∧
      y ∈ φ.source ∧ (∀ i, 0 < t₀ i) ∧ φ y = ∑ i, t₀ i • a i

/-- The singular `n`-chain `z` of `X` has **local degree** `k` at the point `y`, read in the chart
`φ`, a homeomorphism of an open neighbourhood of `y` onto an open subset of `ℝⁿ`: the class of `z`
in `H_n(X, X ∖ {y}; ℤ)` is `k` times the local orientation at `y` given by the chart. In other
words, for some positively oriented affine simplex `τ` around `y` the chain `z - k τ` is the sum of
a boundary and of a chain of `X ∖ {y}`. So the boundary of `z` misses `y`.

See more: lot-bordered-heegaard-floer p.43
Convention: the source has 2-chains of an oriented surface and takes the degree as known; this is the textbook notion, for integral chains of a space that near `y` is a manifold of any dimension `n`. -/
def HasChartDegree (φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) (y : X)
    (z : singularChain X n) (k : ℤ) : Prop :=
  ∃ τ, IsPositiveSimplex φ y τ ∧
    z - Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm τ) k ∈
      relativeBoundaries ℤ {y}ᶜ n

open Classical in
/-- The **local degree**, or local multiplicity, at the point `y` of the singular `n`-chain `z` of a
manifold with the oriented atlas `A`: the integer that is the local degree of `z` at `y` read in the
charts of `A` around `y`.

See more: lot-bordered-heegaard-floer p.43
Convention: `A` may be any set of charts with values in `ℝⁿ`; in an oriented atlas all charts around `y` give one integer. If no chart of `A` gives a degree, as when the boundary of `z` meets `y`, or if two charts of `A` give different ones, the value is zero. -/
noncomputable def atlasDegree (A : Set (OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))) (y : X)
    (z : singularChain X n) : ℤ :=
  if h : ∃! k, ∃ φ ∈ A, HasChartDegree φ y z k then h.choose else 0

end Published2.SingularHomology
