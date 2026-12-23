/-
Isometries of the Blanchfield forms of Seifert matrices.
-/
import Canon.LinearAlgebra.Matrix.SeifertForm

/-!
# Isometries of Blanchfield forms

A Seifert matrix `V` of a knot presents the Alexander module of the knot over `Λ = ℤ[T;T⁻¹]`, and it
gives the Blanchfield form on this module, with values in `ℚ(T) / Λ`.  An isomorphism between the
Alexander modules of two Seifert matrices is an isometry when it carries one Blanchfield form to the
other.

## Main definitions

* `Published.Alexander.IsBlanchfieldIsometry`: isometries between the Blanchfield forms of two
  Seifert matrices.
-/

namespace Published.Alexander

open LaurentPolynomial

variable {n m : ℕ} {V : Matrix (Fin n) (Fin n) ℤ} {W : Matrix (Fin m) (Fin m) ℤ}

/-- The isomorphism `φ` from the Alexander module of the Seifert matrix `V` to that of the Seifert
matrix `W` is an *isometry*: the Blanchfield form of `W` has the same value on the images of two
elements as the Blanchfield form of `V` has on the elements.  The elements and their images are
given by vectors over `Λ` that represent them.

See more: friedl-powell-calculation-blanchfield-pairings p.4
See more: borodzik-zarzycki-real-seifert-forms p.10
Convention: used for Seifert matrices of knots, or more generally for `det (V - Vᵀ) = ±1`, where the values do not depend on the representatives. -/
def IsBlanchfieldIsometry (φ : V.seifertModule ≃ₗ[ℤ[T;T⁻¹]] W.seifertModule) : Prop :=
  ∀ (x y : Fin n → ℤ[T;T⁻¹]) (x' y' : Fin m → ℤ[T;T⁻¹]),
    φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk x' →
    φ (Submodule.Quotient.mk y) = Submodule.Quotient.mk y' →
      W.blanchfieldValue x' y' = V.blanchfieldValue x y

end Published.Alexander
