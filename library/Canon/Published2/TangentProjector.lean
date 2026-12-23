/-
The projector onto the tangent space of a Grassmannian.
-/
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The projector onto the tangent space of a Grassmannian

An idempotent endomorphism `p` of a vector space `V` gives the point `im p` of a Grassmannian of `V`
and a complement `ker p` of it. The tangent space of the Grassmannian at this point is the space of
linear maps from `im p` to `ker p`, a direct summand of the space of all endomorphisms of `V`.

## Main definitions

* `Published2.Grassmannian.tangentProjector R p`: the projector of the endomorphisms onto the
  tangent space.
-/

namespace Published2.Grassmannian

/-- The *projector onto the tangent space* of the Grassmannian at the image of an idempotent `p`:
the operator `X ↦ (1 - p) X p` on an algebra `A` of endomorphisms or matrices. It keeps the part of
`X` that maps the image of `p` to the kernel of `p`.

See more: standard textbooks
Convention: `A` is any algebra and `p` any element, so that the operator depends linearly on `X` and is defined before `p` is known to be idempotent; it is a projector if `p` is idempotent. -/
def tangentProjector (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] (p : A) :
    A →ₗ[R] A :=
  LinearMap.mulLeft R (1 - p) ∘ₗ LinearMap.mulRight R p

end Published2.Grassmannian
