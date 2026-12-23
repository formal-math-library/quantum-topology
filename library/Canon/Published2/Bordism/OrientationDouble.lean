/-
The orientation double covers of closed manifolds and of bordisms.
-/
import Canon.Bordism.Basic
import Canon.Bordism.Unoriented.Basic
import Canon.Lemmas.Links2.Bordism.OrientationCoverCollar

/-!
# Orientation double covers in the bordism categories

The points of the orientation double cover of a manifold are the pairs of a point and an
orientation of the tangent space there.  It is an oriented manifold, with the orientation which
each of its points carries.  The double cover of a closed manifold is a closed oriented manifold,
and the double cover of a bordism is an oriented bordism between the double covers of its ends.

## Main definitions

* `Published2.Bordism.manifoldDouble M`: the double cover of a closed manifold.
* `Published2.Bordism.bordismDouble W`: the double cover of a bordism.
-/

open Manifold Manifold.TwistedIBundle Published2.OrientationCover
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Bordism

variable {m : ℕ}

/-- The **orientation double cover** of a closed manifold `M`, as a closed oriented manifold.  Its
points are the pairs `(x, o)` of a point `x` of `M` and an orientation `o` of the tangent space
of `M` at `x`.  The projection to `M` is a local diffeomorphism, which identifies the tangent
space at `(x, o)` with that of `M` at `x`, and the orientation at `(x, o)` is `o`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.114.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §17.2, proof of Proposition 17.3; Cohen,
Bundles, Manifolds, and Homotopy; Cohen, Bundles, Homotopy, and Manifolds -/
def manifoldDouble (M : Unoriented.BordismB.ClosedManifold m) :
    BordismB.ClosedOrientedManifold m where
  carrier := Cover (𝓡 m) M.carrier
  compactSpace := ⟨Cover.isCompact_preimage_proj isCompact_univ⟩
  orientation := Cover.orientation

/-- The orientation double cover of a bordism `W` from `M` to `N`, as an oriented bordism between
the orientation double covers of `M` and `N`.  Its points are the pairs `(x, o)` of a point `x` of
`W` and an orientation `o` of the tangent space of `W` at `x`, and the orientation at `(x, o)` is
`o`.  The collars lie over those of `W`: the pair of `t` and a point `(y, ω)` over `M` goes to the
image of `(t, y)` with the orientation for which the direction of increasing `t` followed by a
positive basis of `ω` is positive, and for a point over `N` the direction of decreasing `t` comes
first.

See more: standard textbooks -/
def bordismDouble {M N : Unoriented.BordismB.ClosedManifold m} (W : Unoriented.BordismB M N) :
    BordismB (manifoldDouble M) (manifoldDouble N) where
  carrier := Cover (𝓡∂ (m + 1)) W.carrier
  compactSpace := ⟨Cover.isCompact_preimage_proj isCompact_univ⟩
  orientation := Cover.orientation
  inCollar := collarLift BordismB.halfLine W.isLocalDiffeomorph_inCollar
  outCollar := collarLift (-BordismB.halfLine) W.isLocalDiffeomorph_outCollar
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_collarLift _ _
  injective_inCollar := injective_collarLift _ _ W.injective_inCollar
  preserves_inCollar := preserves_collarLift _ _
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_collarLift _ _
  injective_outCollar := injective_collarLift _ _ W.injective_outCollar
  reverses_outCollar := by
    have h := preserves_collarLift (-BordismB.halfLine) W.isLocalDiffeomorph_outCollar
    rw [Manifold.Orientation.neg_prod] at h
    exact Manifold.Orientation.neg_preserves_iff.1 h
  disjoint_range := by
    refine (W.disjoint_range.preimage Cover.proj).mono ?_ ?_ <;>
    · rintro - ⟨q, rfl⟩
      exact ⟨(q.1, Cover.proj q.2), rfl⟩
  boundary_eq := by
    have h : (𝓡∂ (m + 1)).boundary (Cover (𝓡∂ (m + 1)) W.carrier) =
        Cover.proj ⁻¹' (𝓡∂ (m + 1)).boundary W.carrier :=
      ((Cover.isLocalDiffeomorph_proj (n := 1)).preimage_boundary one_ne_zero).symm
    rw [h, W.boundary_eq, Set.preimage_union]
    exact (congrArg₂ (· ∪ ·) (image_collarLift _ _ {t | t.1 0 = 0})
      (image_collarLift _ _ {t | t.1 0 = 0})).symm

end Published2.Bordism

end
