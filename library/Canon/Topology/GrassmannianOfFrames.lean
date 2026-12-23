/-
The Grassmannian of `n`-planes in `ℝ^{n+k}` as a topological space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The Grassmannian `Gr(n, n + k)`

`TopCat.grassmannian n k` is the space of the linear subspaces of dimension `n` of `ℝ^{n+k}`,
with the quotient topology of the map that sends a frame of `n` linearly independent vectors
to the subspace that it spans.
-/

namespace TopCat

/-- The span of an `n`-frame of `ℝ^m`: the frame is an `n`-tuple of linearly independent
vectors, and its span is a linear subspace of dimension `n`. -/
noncomputable def grassmannianSpan {n m : ℕ}
    (v : {v : Fin n → EuclideanSpace ℝ (Fin m) // LinearIndependent ℝ v}) :
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) // Module.finrank ℝ W = n} :=
  ⟨Submodule.span ℝ (Set.range v.1), (finrank_span_eq_card v.2).trans (Fintype.card_fin n)⟩

/-- The Grassmannian `Gr(n, n + k)`, a topological space. Its points are the linear subspaces
of dimension `n` of `ℝ^{n+k}`. Its topology is the quotient topology of the map
`TopCat.grassmannianSpan` from the Stiefel manifold of `n`-frames of `ℝ^{n+k}`, the `n`-tuples
of linearly independent vectors with the topology of a subspace of the `n`-fold product of
`ℝ^{n+k}`: a set `U` of subspaces is open exactly when the frames whose span lies in `U` form
an open set of frames.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.161.
See more: May, A Concise Course in Algebraic Topology, Ch. 23 §1; Cohen, Bundles, Homotopy, and
Manifolds; Benedetti, Lectures on Differential Topology, arXiv:1907.10297 -/
noncomputable def grassmannian (n k : ℕ) : TopCat :=
  @TopCat.of {W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + k))) // Module.finrank ℝ W = n}
    (TopologicalSpace.coinduced (grassmannianSpan (n := n) (m := n + k))
      instTopologicalSpaceSubtype)

end TopCat
