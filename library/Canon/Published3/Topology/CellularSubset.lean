/-
Cellular subsets of a manifold.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cellular subsets

A subset of a manifold is cellular if it is squeezed by cells.  The quotient of a manifold by a
cellular subset is a manifold that is homeomorphic to it.

## Main definition

* `Published3.IsCellularSubset n X`: the subset `X` of an `n`-manifold is cellular.
-/

namespace Published3

open Metric Set

variable {M : Type*} [TopologicalSpace M]

/-- The subset `X` of an `n`-dimensional manifold `M` is **cellular**: it is the intersection of a
sequence of closed `n`-cells of `M`, each of them contained in the interior of the one before. The
`i`-th cell is the image of the closed unit ball of `ℝⁿ` under the map `e i`, which is continuous
and injective on it, and its interior is the image of the open unit ball, an open subset of `M`.

See more: M. Brown, A proof of the generalized Schoenflies theorem, Bull. Amer. Math. Soc. 66 (1960), p. 74
See more: Adams-Florou, Homeomorphisms, homotopy equivalences and chain complexes (PhD thesis),
arXiv:1205.3024, Definition 2.1; Ananthakrishna, Conway, Ergen, Kosanović, Kremer, Nonino, Powell,
Ray, Ruppik, Topological manifolds, Definition 7.5
Convention: the manifold is Hausdorff and has no boundary; that the interior of a cell is open in `M`, which holds by invariance of domain, is asked for. -/
def IsCellularSubset (n : ℕ) (X : Set M) : Prop :=
  ∃ e : ℕ → EuclideanSpace ℝ (Fin n) → M,
    (∀ i, ContinuousOn (e i) (closedBall 0 1) ∧ InjOn (e i) (closedBall 0 1) ∧
      IsOpen (e i '' ball 0 1)) ∧
    (∀ i, e (i + 1) '' closedBall 0 1 ⊆ e i '' ball 0 1) ∧
    ⋂ i, e i '' closedBall 0 1 = X

end Published3
