import Canon.StatementNotions.WebsterWilliamson.DerivedMap
import Canon.StatementNotions.WebsterWilliamson.FrobeniusSheaf
import Canon.StatementNotions.WebsterWilliamson.GradedComplex

/-!
# Extensions of sheaves with a Frobenius map and their weight pieces

A list of closed subsets with signs tells how a complex of sheaves with Frobenius maps is restricted
to the open complements, one after the other, and extended again: by the direct image for the sign
`true` and by zero for the sign `false`. The localisation triangles filter the result, and the
graded pieces form a complex.

## Main definitions

* `WebsterWilliamson.FrobeniusSheaf.extension`: the restriction, extended again.
* `WebsterWilliamson.FrobeniusSheaf.localComplex`: the complex of the graded pieces.
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace WebsterWilliamson.FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {X : TopCat.{0}} (φ : X ⟶ X)

/-- The closed subsets `Z` with `φ⁻¹ Z = Z`. -/
abbrev InvariantClosed := {Z : Closeds X // φ ⁻¹' Z = Z}

variable {φ} (Z : InvariantClosed φ)

/-- A closed subset, as a subset. -/
abbrev InvariantClosed.toSet : {S : Set X // φ ⁻¹' S = S} := ⟨Z.1, Z.2⟩

/-- The complement of a closed subset. -/
abbrev InvariantClosed.compl : {S : Set X // φ ⁻¹' S = S} :=
  ⟨(Z.1 : Set X)ᶜ, congrArg (·ᶜ) Z.2⟩

variable (L : List (InvariantClosed φ × Bool))

/-- The functor that restricts to the complements of closed sets and extends again, one set after
the other: by the direct image for the sign `true` and by zero for the sign `false`. -/
def extension : DerivedCategory.Plus (FrobeniusSheaf φ) ⥤ DerivedCategory.Plus (FrobeniusSheaf φ) :=
  L.foldr
    (fun
      | (Z, true), F => (restrict Z.compl).rightDerivedFunctorPlus ⋙ F
      | (Z, false), F => (kernel (restriction Z.toSet)).rightDerivedFunctorPlus ⋙ F)
    (𝟭 _)

/-- The complex of the graded pieces of `extension L`, built from the map of sections supported in
`Z` to all sections for the sign `true` and from the restriction to `Z` for the sign `false`. -/
def localComplex : DerivedCategory.Plus (FrobeniusSheaf φ) ⥤
    CochainComplex (DerivedCategory.Plus (FrobeniusSheaf φ)) ℤ :=
  L.foldr
    (fun
      | (Z, true), W => coneFunctor
        (Functor.whiskerRight (derivedMap (kernel.ι (restriction Z.compl))) W)
      | (Z, false), W => coneFunctor
        (Functor.whiskerRight (derivedMap (restriction Z.toSet)) W) ⋙ shiftFunctor _ (-1 : ℤ))
    (HomologicalComplex.single _ _ 0)

end WebsterWilliamson.FrobeniusSheaf
