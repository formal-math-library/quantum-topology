import Canon.Published2.EmbeddingSpace
import Canon.Topology.ConfigurationSpace.Maps

/-!
# The centres of embedded discs

## Main definition

* `Published2.EmbeddingSpace.centres p`: the map from a space of embeddings to a configuration space
  that takes the images of the point `p`.
-/

open Manifold (Orientation)

namespace Published2.EmbeddingSpace

variable {n : ℕ} {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₁}
  {I₂ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₂}
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
  [TopologicalSpace M] [ChartedSpace H₂ M] [IsManifold I₂ 1 M]
  {K : Type*} [TopologicalSpace K] {oN : Orientation I₁ N} {oM : Orientation I₂ M}

/-- The map from the space of embeddings in `M` of copies of `N`, numbered by `K`, to the
configuration space of `K` in `M` that sends an embedding to the images of the point `p` in the
copies.  For discs and their centre `p` it sends a family of disjoint discs to the family of their
centres.

See more: lurie-ha p.925
Convention: as in `Published2.EmbeddingSpace` only the embeddings that preserve orientation are taken, of copies of any manifold; the images can be those of any point, not only of the centre of a disc. -/
def centres (p : N) : C(EmbeddingSpace K oN oM, TopCat.configurationSpace K M) where
  toFun e := ⟨fun k => e.1 (k, p), fun _ _ h => congrArg Prod.fst (e.2.1.injective h)⟩
  continuous_toFun := continuous_induced_rng.2 <| continuous_pi fun k =>
    (continuous_eval_const (k, p)).comp continuous_subtype_val

end Published2.EmbeddingSpace
