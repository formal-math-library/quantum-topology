/-
Embeddings of planes that are framed little discs.
-/
import Canon.FactorizationHomology.DiskCells

/-!
# Round embeddings of discs

The framed little discs are the embeddings of open discs in open discs that are rotations,
dilations and translations.  When the plane is identified with the open unit disc, they are some of
the embeddings of planes in planes.

## Main definitions

* `Published2.DiscEmbeddings.IsOrientedProjectiveIsometry f`: the map `f` of the open unit ball of
  `ℝᵏ` is a rotation about the centre, followed by a dilation and a translation.
* `Published2.DiscEmbeddings.IsRound φ f`: the embedding `f` of planes in planes consists of such
  maps when the homeomorphism `φ` identifies the plane with the open unit disc.
-/

open Metric FactorizationHomology.Disk2Op

namespace Published2.DiscEmbeddings

/-- Let `B` be the open unit ball of `ℝᵏ`.  The map `f` from `B` to `B` is a *projective isometry
that preserves the orientation*: `f w = v + r • γ w` for a point `v` of `B`, a number `r > 0` and a
linear isometry `γ` of `ℝᵏ` of positive determinant.

See more: lurie-ha p.932 ; entries p.4594 -/
def IsOrientedProjectiveIsometry {k : ℕ}
    (f : ball (0 : EuclideanSpace ℝ (Fin k)) 1 → ball (0 : EuclideanSpace ℝ (Fin k)) 1) : Prop :=
  ∃ (γ : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) (r : ℝ)
    (v : ball (0 : EuclideanSpace ℝ (Fin k)) 1),
    0 < LinearMap.det (γ.toLinearEquiv : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) ∧
      0 < r ∧ ∀ w, (f w : EuclideanSpace ℝ (Fin k)) = v + r • γ w

/-- The embedding `f` of `m` planes in `n` planes is *round*: it belongs to the framed little discs.
Here a homeomorphism `φ` identifies the plane with the open unit disc, and each of the `m` discs
goes into one of the `n` discs by a projective isometry that preserves the orientation.

See more: lurie-ha p.932 ; entries p.4594
Convention: the discs are two-dimensional, and the embedding is smooth in the coordinates of the plane. -/
def IsRound (φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {m n : ℕ}
    (f : PlanesEmbedding m n) : Prop :=
  ∀ i, IsOrientedProjectiveIsometry (φ ∘ f.map i ∘ φ.symm)

end Published2.DiscEmbeddings
