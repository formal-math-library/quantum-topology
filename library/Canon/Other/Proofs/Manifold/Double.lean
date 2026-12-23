import Canon.Other.Proofs.Manifold.OrientedHomeomorph

/-!
# The double of a manifold with boundary

An oriented manifold is a double of an oriented manifold with boundary `M` when it consists of a
copy of `M` and a copy with reversed orientation, glued along the boundary by the identity.
-/

namespace Canon

open Set Topology
open scoped Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) 1 M] {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) D] [IsManifold (𝓡 n) 1 D]

/-- The oriented manifold `D` is a double of the oriented manifold with boundary `M` along the
maps `i` and `j`: these are closed embeddings with union `D`, the first preserving and the second
reversing orientation, whose images meet exactly in the image of the boundary, where they agree.


-/
structure IsDoubleAlong (o : ManifoldOrientation (𝓡∂ n) M) (oD : ManifoldOrientation (𝓡 n) D)
    (i j : M → D) : Prop where
  /-- The first copy is closed and embedded. -/
  isClosedEmbedding_left : IsClosedEmbedding i
  /-- The second copy is closed and embedded. -/
  isClosedEmbedding_right : IsClosedEmbedding j
  /-- The first copy has the orientation of `M`. -/
  preserving : IsTopologicallyOrientationPreserving o oD i
  /-- The second copy has the opposite orientation. -/
  reversing : IsTopologicallyOrientationPreserving (-o) oD j
  /-- The two copies fill `D`. -/
  union_eq : range i ∪ range j = univ
  /-- The copies meet exactly in the boundary. -/
  inter_eq : range i ∩ range j = i '' (𝓡∂ n).boundary M
  /-- On the boundary the copies are glued by the identity. -/
  eq_on_boundary : ∀ x ∈ (𝓡∂ n).boundary M, i x = j x

/-- The oriented manifold `D` is a double `D(M) = M ∪ -M` of the oriented manifold with boundary
`M`: it is one along some pair of embeddings.



-/
def IsDouble (o : ManifoldOrientation (𝓡∂ n) M) (oD : ManifoldOrientation (𝓡 n) D) : Prop :=
  ∃ i j : M → D, IsDoubleAlong o oD i j

end Canon
