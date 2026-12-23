import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The oriented Grassmannian

`TopCat.orientedGrassmannian n k` is the space of the oriented linear subspaces of dimension
`n` of `ℝ^{n+k}`: a subspace together with an orientation of it, the class of an ordered
basis. Its topology is the quotient topology of the map that sends an orthonormal frame of
`n` vectors to its span, oriented by the frame.
-/

namespace TopCat

/-- The oriented plane of an orthonormal `n`-frame of `ℝ^m`: the span of the frame, a linear
subspace of dimension `n`, with the orientation of which the frame is a positive basis. -/
noncomputable def orientedGrassmannian.ofFrame {n m : ℕ}
    (v : {v : Fin n → EuclideanSpace ℝ (Fin m) // Orthonormal ℝ v}) :
    Σ W : {W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) // Module.finrank ℝ W = n},
      {o : Orientation ℝ W.1 (Fin n) // ∃ b : Module.Basis (Fin n) ℝ W.1, b.orientation = o} :=
  ⟨⟨Submodule.span ℝ (Set.range v.1),
      (finrank_span_eq_card v.2.linearIndependent).trans (Fintype.card_fin n)⟩,
    ⟨(Module.Basis.span v.2.linearIndependent).orientation, _, rfl⟩⟩

/-- The oriented Grassmannian of oriented `n`-planes in `ℝ^{n+k}`, a topological space. Its
points are the pairs of a linear subspace of dimension `n` of `ℝ^{n+k}` and an orientation of
that subspace, a class of its ordered bases under the changes of basis of positive
determinant. Its topology is the quotient topology of the map
`TopCat.orientedGrassmannian.ofFrame` from the Stiefel manifold of orthonormal `n`-frames of
`ℝ^{n+k}`, a subspace of the `n`-fold product of `ℝ^{n+k}`: the map sends a frame to its span,
oriented by the frame.

Convention: `n = 0` is allowed: the zero subspace has the one class of its empty basis, and the space is a point. The class of a basis is its `Orientation` of Mathlib, a ray of nonzero alternating `n`-forms; two bases give the same ray exactly when their change of basis has positive determinant.

See more: schwede-global-homotopy-theory p.161
See more: schwede-global-homotopy-theory p.162 -/
noncomputable def orientedGrassmannian (n k : ℕ) : TopCat :=
  @TopCat.of (Σ W : {W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + k))) // Module.finrank ℝ W = n},
      {o : Orientation ℝ W.1 (Fin n) // ∃ b : Module.Basis (Fin n) ℝ W.1, b.orientation = o})
    (TopologicalSpace.coinduced (orientedGrassmannian.ofFrame (n := n) (m := n + k))
      instTopologicalSpaceSubtype)

end TopCat
