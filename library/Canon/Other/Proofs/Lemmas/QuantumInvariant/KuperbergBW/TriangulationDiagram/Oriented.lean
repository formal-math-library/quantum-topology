import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Atlas
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Circles
import Canon.Other.Proofs.Manifold.Oriented

/-!
# The middle level as a closed surface in the triangulated manifold

The middle level of a triangulated three-manifold is a closed oriented surface; carried into the
manifold it is the common part of the images of the two bodies, and the collar is an open embedding
which is below the surface at negative heights.

## Main definitions

* `surfaceManifold T`: the middle level as a closed oriented manifold.

## Main results

* `isOpenEmbedding_comp_collar`, `range_comp_collar_zero`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Kuperberg.TriangulationDiagram

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- The middle level as a closed oriented surface. -/
def surfaceManifold (T : OrientedSingularManifold V) : ClosedOrientedManifold 2 where
  carrier := Surface T
  orientation := surfaceOrientation T

variable {M : Type*} [TopologicalSpace M]
  (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M)

/-- The collar carried into the manifold is an open embedding. -/
theorem isOpenEmbedding_comp_collar : IsOpenEmbedding fun p => f (collar T p) :=
  f.isOpenEmbedding.comp isOpenEmbedding_collar

/-- The middle level carried into the manifold is embedded. -/
theorem isEmbedding_comp_collar_zero : IsEmbedding fun x : Surface T => f (collar T (x, 0)) :=
  (isOpenEmbedding_comp_collar f).isEmbedding.comp (isEmbedding_prodMkLeft 0)

/-- The middle level is the common part of the two sides. -/
theorem range_comp_collar_zero :
    (range fun x : Surface T => f (collar T (x, 0))) = f '' lowerBody T ∩ f '' upperBody T := by
  rw [← image_inter f.injective, ← range_collar_zero, ← range_comp]
  rfl

/-- The collar is in the side of the triangles at nonpositive heights only. -/
theorem comp_collar_mem_image_lowerBody_iff (p : Surface T × ℝ) :
    f (collar T p) ∈ f '' lowerBody T ↔ p.2 ≤ 0 :=
  f.injective.mem_set_image.trans (collar_mem_lowerBody_iff p)

/-- The collar is in the side of the edges at nonnegative heights only. -/
theorem comp_collar_mem_image_upperBody_iff (p : Surface T × ℝ) :
    f (collar T p) ∈ f '' upperBody T ↔ 0 ≤ p.2 :=
  f.injective.mem_set_image.trans (collar_mem_upperBody_iff p)

/-- The two sides are closed and cover the manifold. -/
theorem isClosed_image_bodies_and_union : IsClosed (f '' lowerBody T) ∧
    IsClosed (f '' upperBody T) ∧ f '' lowerBody T ∪ f '' upperBody T = univ :=
  ⟨f.isClosedMap _ isClosed_lowerBody, f.isClosedMap _ isClosed_upperBody, by
    rw [← image_union, lowerBody_union_upperBody, image_univ, f.surjective.range_eq]⟩

end Canon.Kuperberg.TriangulationDiagram

end
