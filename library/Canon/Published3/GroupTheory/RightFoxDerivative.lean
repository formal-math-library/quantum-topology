/-
The right Fox derivatives of the group ring of a free group.
-/
import Canon.Alexander.FoxCalculus

/-!
# Right Fox derivatives

The left Fox derivatives of the group ring of a free group satisfy `∂(u v) = ∂u + u ∂v` for group
elements `u` and `v`.  The right ones satisfy `∂(u v) = (∂u) v + ∂v`; they are the mirror images of
the left ones under the reversal of words.

## Main definition

* `Published3.rightFoxDerivative j`: the right Fox derivative with respect to the generator `x j`.
-/

noncomputable section

namespace Published3

variable {α : Type*}

/-- The reversal of words, the anti-automorphism of the free group that fixes the generators. -/
def reverseWord (w : FreeGroup α) : FreeGroup α :=
  (FreeGroup.lift (fun a => (FreeGroup.of a)⁻¹) w)⁻¹

variable [DecidableEq α]

/-- The *right Fox derivative* `∂/∂x_j` of the integral group ring of the free group on the
generators `x a`: the linear map with `∂(u v) = (∂u) v + ε(u) ∂v`, where `ε` is the augmentation,
and with value `1` on `x j` and `0` on the other generators.  On group elements the rule reads
`∂(u v) = (∂u) v + ∂v`.  It is given as the mirror image of the left Fox derivative: the word is
reversed, derived from the left, and the result is reversed.

See more: massuyeau-formal-descriptions-turaev p.6
Convention: the algebra is the integral group ring of a free group; the page has the rule for right derivatives and fixes the values on generators for left ones, and they are fixed here in the same way. -/
def rightFoxDerivative (j : α) :
    MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α) :=
  MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord ∘ₗ FreeGroup.foxDerivativeB j ∘ₗ
    MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord

end Published3
