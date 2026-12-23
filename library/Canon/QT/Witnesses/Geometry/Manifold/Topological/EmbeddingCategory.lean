import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Canon.Geometry.Manifold.Topological.EmbeddingCategory.Sanity

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.Topological.EmbeddingCategory

/-- Euclidean space `ℝⁿ` as a finitary smooth `n`-manifold: Hausdorff, charted on itself by the
identity, with the finite good cover `{ℝⁿ}` whose only (nonempty) intersection is `ℝⁿ` itself.
See more: Ayala–Francis, *A factorization homology primer*, Definition 2.1 and Terminology 2.3.
Catalogue: qt-not-standing-convention-manifold-means-finitary-smooth-manifold. -/
def euclideanSmoothMfld (n : ℕ) : SmoothMfld n where
  carrier := EuclideanSpace ℝ (Fin n)
  isFinitary := EmbeddingCategorySanity.isFinitary_euclidean n

/-- The carrier of `euclideanSmoothMfld n` is `ℝⁿ`. -/
theorem euclideanSmoothMfld_carrier (n : ℕ) :
    (euclideanSmoothMfld n).carrier = EuclideanSpace ℝ (Fin n) :=
  rfl

end QT.Witnesses.Geometry.Manifold.Topological.EmbeddingCategory

