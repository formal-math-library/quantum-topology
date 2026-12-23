import Canon.Lemmas.Topology.OrthonormalFrameTrivial

/-!
# The bundle of orthonormal frames of a vector bundle with inner product

For a real vector bundle `E` of rank `n` over a space `B` with a continuously varying inner
product on the fibres, the orthonormal frames of the fibres form a principal bundle over `B`
for the orthogonal group `O(n)`.

## Main definitions

* `Bundle.orthonormalFrameBundle n E`: the principal `O(n)`-bundle over `B` whose total space
  consists of the pairs of a point `x : B` and an orthonormal basis of `E x` indexed by
  `Fin n`, with the topology induced from `B × (Fin n → TotalSpace F E)`, where
  `F = EuclideanSpace ℝ (Fin n)`, and the left action of the orthogonal group, in which a
  matrix `g` acts as `Bundle.OrthonormalFrameB.rotate g⁻¹`.
-/

open Bundle

namespace Bundle

variable {B : Type*} [TopologicalSpace B] (n : ℕ) (E : B → Type*)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The bundle of orthonormal frames of a real vector bundle `E` of rank `n` with inner
product over `B`, as a principal bundle for the orthogonal group. A point of the total space
is a pair `⟨x, b⟩` of a point `x : B` and an orthonormal basis `b` of the fibre `E x` indexed
by `Fin n`, equivalently a linear isometry from `ℝⁿ` onto the fibre; the topology is the
coarsest one for which the base point and the vectors of the frame, as points of the total
space of `E`, are continuous; an orthogonal matrix `g` sends `⟨x, b⟩` to `⟨x, b'⟩` with
`b' j = ∑ i, g j i • b i`; the projection sends `⟨x, b⟩` to `x`.

See more: lurie-classification-tft-cobordism-hypothesis p.52
See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: the orthogonal group acts on the left; in terms of the isometry u from ℝⁿ onto the fibre that a frame gives, g sends u to u ∘ g⁻¹. -/
noncomputable def orthonormalFrameBundle :
    PrincipalBundleB (Matrix.orthogonalGroup (Fin n) ℝ) B where
  TotalSpace := OrthonormalFrameB n E
  proj := OrthonormalFrameB.proj
  isPrincipalBundle := OrthonormalFrameB.isPrincipalBundle_proj

end Bundle
