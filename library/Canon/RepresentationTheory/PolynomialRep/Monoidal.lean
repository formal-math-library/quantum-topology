/-
The polynomial representations of a monoid of matrices form a monoidal subcategory.
-/
import Canon.Lemmas.PolynomialRep.Basic
import Canon.RepresentationTheory.ExteriorPower
import Canon.RepresentationTheory.PolynomialRep
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The monoidal category of polynomial representations

The property `FDRep.IsPolynomial ι` holds for the trivial representation and is stable under
tensor products, so by Mathlib the full subcategory `(FDRep.IsPolynomial ι).FullSubcategory`
is a monoidal category, with the tensor product of representations. It contains the vector
representation and its exterior powers.
-/

universe u v

namespace FDRep

open CategoryTheory MonoidalCategory

variable {k : Type u} [Field k] [Infinite k] {G : Type v} [Monoid G] {n : Type} [Fintype n] [DecidableEq n]
  {ι : G →* Matrix n n k}

/-- The trivial representation is polynomial. -/
theorem isPolynomial_unit (ι : G →* Matrix n n k) : IsPolynomial ι (𝟙_ (FDRep k G)) :=
  fun v φ => PolynomialRep.polyCoeff_id v φ

/-- The tensor product of two polynomial representations is polynomial. -/
theorem IsPolynomial.tensor {V W : FDRep k G} (hV : IsPolynomial ι V) (hW : IsPolynomial ι W) :
    IsPolynomial ι (V ⊗ W) :=
  fun x φ => PolynomialRep.polyCoeff_tensor (fun g => V.ρ g) (fun g => W.ρ g) hV hW x φ

/-- The polynomial representations contain the trivial representation and are stable under
tensor products. -/
instance isMonoidal_isPolynomial (ι : G →* Matrix n n k) : (IsPolynomial ι).IsMonoidal where
  prop_unit := isPolynomial_unit ι
  prop_tensor _ _ hV hW := hV.tensor hW

/-- The vector representation is polynomial. -/
theorem isPolynomial_vector (ι : G →* Matrix n n k) : IsPolynomial ι (vector ι) :=
  fun v φ => PolynomialRep.polyCoeff_mulVec (⇑ι) v φ

/-- The exterior powers of a polynomial representation are polynomial. -/
theorem IsPolynomial.exteriorPower {V : FDRep k G} (hV : IsPolynomial ι V) (r : ℕ) :
    IsPolynomial ι (V.exteriorPower r) :=
  fun x φ => PolynomialRep.polyCoeff_exteriorPower (fun g => V.ρ g) hV r x φ

end FDRep
