/-
Connected sums of oriented topological manifolds, as a relation.
-/
import Canon.TopManifold.OrientationPreserving
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Connected sums of oriented topological manifolds

## Main definition

* `TopManifold.IsConnectedSum M N P`: the oriented manifold `P` is a connected sum of the
  oriented manifolds `M` and `N`.

The notion is a relation and not a construction: existence of a sum and its independence of the
balls are theorems about the relation.  It is the topological form of
`Manifold3.IsConnectedSum`, which speaks of smooth manifolds.
-/

open Set Topology

universe u

namespace TopManifold

/-- The oriented manifold `P` is a **connected sum** `M # N` of the oriented manifolds `M` and
`N` of dimension `n`: there are open embeddings `i₁ : ℝⁿ → M` and `i₂ : ℝⁿ → N`, whose restrictions
to the closed unit ball are the two tame balls, and maps `j₁ : M → P`, `j₂ : N → P` such that

* `j₁` is an open embedding of `M` minus the centre `i₁ 0` and preserves orientation there, and
  likewise `j₂` on `N` minus `i₂ 0`;
* the two images cover `P` and meet exactly in the image of the punctured ball `i₁ (ℝⁿ ∖ {0})`;
* on the punctured ball the two copies are matched by the inversion in the unit sphere,
  `j₁ (i₁ x) = j₂ (i₂ (x / ‖x‖²))`.

So `P` is `M` and `N`, each minus an open tame ball, glued along the boundary spheres by
`i₁ x ↦ i₂ x`, with the orientation of both pieces.  As both copies keep their orientations and
the inversion reverses orientation, one of the two charts preserves and the other reverses
orientation, so that the gluing map of the spheres reverses their orientations as boundaries.

See more: fnop-foundations-four-manifolds p.31; afw-3-manifold-groups p.7
Convention: a tame ball is one that extends to an open embedding of `ℝⁿ`, and the spheres are glued by reparametrised collars, which is the gluing of the boundary spheres by a homeomorphism reversing their orientations; in dimension 0, where there is no boundary sphere, only the removed points play a part, and a sum is never empty. -/
def IsConnectedSum {n : ℕ} (M N P : OrientedManifold.{u} n) : Prop :=
  ∃ (i₁ : EuclideanSpace ℝ (Fin n) → M.carrier) (i₂ : EuclideanSpace ℝ (Fin n) → N.carrier)
    (j₁ : M.carrier → P.carrier) (j₂ : N.carrier → P.carrier),
    IsOpenEmbedding i₁ ∧ IsOpenEmbedding i₂ ∧
    IsOpenEmbedding (({i₁ 0}ᶜ : Set M.carrier).domRestrict j₁) ∧
    IsOpenEmbedding (({i₂ 0}ᶜ : Set N.carrier).domRestrict j₂) ∧
    M.orientation.PreservesOn P.orientation j₁ {i₁ 0}ᶜ ∧
    N.orientation.PreservesOn P.orientation j₂ {i₂ 0}ᶜ ∧
    j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ ∧
    j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))

end TopManifold
