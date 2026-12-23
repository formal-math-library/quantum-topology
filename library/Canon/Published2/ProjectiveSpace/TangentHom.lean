import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Tangent vectors of a projective space as linear maps

The tangent space of a projective space at a line `ℓ` is the space of linear maps from `ℓ` to its
orthogonal complement.  So the tangent bundle is a subbundle of the trivial bundle whose fibre is
the space of endomorphisms.

## Main definitions

* `Published2.ProjectiveSpace.tangentHom v ξ`: the linear map of a tangent vector in homogeneous
  coordinates.
-/

open scoped InnerProductSpace

namespace Published2.ProjectiveSpace

/-- The linear map that stands for a *tangent vector of the projective space* of the inner product
space `V`, in homogeneous coordinates.  The vector `v ≠ 0` stands for the line `ℓ` that it spans,
and `ξ` for the tangent vector in whose direction `v` moves with the velocity `ξ`.  The map sends
`v` to the part of `ξ` normal to `v`, and the complement of `ℓ` to zero: it is the element of `Hom
(ℓ, ℓᗮ)`, the tangent space at `ℓ`, as an endomorphism of `V`.

Original citation: Milnor, Stasheff, Characteristic Classes, Lemma 4.4.
See more: standard notion (Cohen, Bundles, Manifolds, and Homotopy, Theorem 3.10)
Convention: the scalars are the real or the complex numbers; a map from the line to its complement is extended by zero. -/
noncomputable def tangentHom {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (v ξ : V) : V →L[𝕜] V :=
  (‖v‖ ^ 2 : 𝕜)⁻¹ • InnerProductSpace.rankOne 𝕜 ((𝕜 ∙ v)ᗮ.starProjection ξ) v

end Published2.ProjectiveSpace
