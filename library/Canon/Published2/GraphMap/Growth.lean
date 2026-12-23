import Canon.Published2.GraphMap.TransitionMatrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Irreducible maps of graphs and their growth

A self-map of a finite graph stretches the edges. How much they are stretched in the long run is
read off from the transition matrix, or from a metric on the graph that the map stretches evenly.

## Main definitions

* `Published2.Graph.IsMetric Γ ℓ`: the lengths `ℓ` of the edges form a metric on the graph `Γ`.
* `Published2.GraphMap.IsIrreducible f`: the self-map `f` is irreducible.
* `Published2.GraphMap.growth f`: the growth rate of `f`.
-/

namespace Published2

variable {V L : Type*} {Γ : LinkGraph V L}

/-- A **metric** on the graph `Γ`: every edge gets a positive length, which does not depend on its
orientation.

See more: Dowdall, Kapovich and Leininger, Dynamics on free-by-cyclic groups, arXiv:1301.7739, Section
2.2 (metric structures) and Section 2.4 (after Bestvina and Handel, 1992); Druţu and Kapovich,
Geometric Group Theory -/
def Graph.IsMetric (Γ : LinkGraph V L) (ℓ : L → ℝ) : Prop :=
  ∀ e, 0 < ℓ e ∧ ℓ (Γ.reverse e) = ℓ e

namespace GraphMap

/-- A self-map of a graph is **irreducible** if its transition matrix is: the images of every edge
under the iterates of the map run over all edges.

See more: Dowdall, Kapovich and Leininger, Dynamics on free-by-cyclic groups, arXiv:1301.7739, Section
2.4, after Remark 2.8 (after Bestvina and Handel, 1995); Kapovich and Pfaff, A train track directed
random walk on Out(F_r), arXiv:1409.8044
See more: Dowdall, Kapovich and Leininger, Dynamics on free-by-cyclic groups, arXiv:1301.7739, Section
2.2 (metric structures) and Section 2.4 (after Bestvina and Handel, 1992); Druţu and Kapovich,
Geometric Group Theory
Convention: a map that takes the only edge of a graph to a vertex is not irreducible. -/
def IsIrreducible (f : GraphMap Γ Γ) : Prop :=
  (f.transitionMatrix.map ((↑) : ℕ → ℤ)).IsIrreducible

/-- The **growth rate** of a self-map of a finite graph: the spectral radius of its transition
matrix. For an irreducible map this is the Perron–Frobenius eigenvalue of the matrix.

See more: Dowdall, Kapovich and Leininger, Dynamics on free-by-cyclic groups, arXiv:1301.7739, Section
2.4, after Remark 2.8 (after Bestvina and Handel, 1995); Kapovich and Pfaff, A train track directed
random walk on Out(F_r), arXiv:1409.8044
See more: Dowdall, Kapovich and Leininger, Dynamics on free-by-cyclic groups, arXiv:1301.7739, Section
2.2 (metric structures) and Section 2.4 (after Bestvina and Handel, 1992); Druţu and Kapovich,
Geometric Group Theory
Convention: for every self-map, irreducible or not; it is zero if all edges are taken to vertices by some iterate. -/
noncomputable def growth [Fintype (Graph.Edge Γ)] [DecidableEq (Graph.Edge Γ)]
    (f : GraphMap Γ Γ) : ℝ :=
  (spectralRadius ℂ (f.transitionMatrix.map ((↑) : ℕ → ℂ))).toReal

end GraphMap

end Published2
