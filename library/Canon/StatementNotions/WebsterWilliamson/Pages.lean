import Canon.Lemmas.StatementNotions.WebsterWilliamson.CohomologyRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.Filtration

/-!
# The pages of the chromatographic spectral sequence

The extension of a complex of sheaves with Frobenius maps has a filtration with a complex of graded
pieces. The hypercohomology of these pieces, graded by the weights, is the first page of a spectral
sequence, and its cohomology is the second page.

## Main definitions

* `WebsterWilliamson.FrobeniusSheaf.twistedConstant φ m`: the constant sheaf, shifted by `m` and
  twisted by `m / 2`.
* `WebsterWilliamson.FrobeniusSheaf.firstPage`, `WebsterWilliamson.FrobeniusSheaf.secondPage`: the
  pages.
-/

open CategoryTheory Limits TopologicalSpace StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

/-- The functor that multiplies the structure map of a coalgebra by a number. -/
def scale {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] (F : C ⥤ C) (c : ℂ) :
    Endofunctor.Coalgebra F ⥤ Endofunctor.Coalgebra F :=
  mapCoalgebra (𝟭 C) { app X := c • 𝟙 (F.obj X) }

namespace FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard sheafLinear

variable {X : TopCat.{0}} {φ : X ⟶ X}

variable (φ) in
/-- The constant sheaf, shifted by `m` and twisted by `m / 2`. -/
def twistedConstant (m : ℤ) : DerivedCategory.Plus (FrobeniusSheaf φ) :=
  ((DerivedCategory.Plus.singleFunctor _ 0).obj
    ((scale _ (√2 ^ (-m) : ℝ)).obj (constant φ)))⟦m⟧

variable (L : List (InvariantClosed φ × Bool)) (E : DerivedCategory.Plus (FrobeniusSheaf φ))

/-- The complex of the graded pieces of the extension of `E`. -/
def chromatographicComplex : {K : CochainComplex (DerivedCategory.Plus (FrobeniusSheaf φ)) ℤ //
    IsGradedComplex ((extension L).obj E) K} :=
  ⟨(localComplex L).obj E, isGradedComplex_localComplex L E⟩

/-- The first page: the part of weight `r` of the hypercohomology in degree `i` of the graded
pieces. -/
def firstPage (i r : ℤ) : CochainComplex (ModuleCat.{0} ℂ) ℤ :=
  ((hypercohomology _ i ⋙ weightPart r).mapHomologicalComplex _).obj (chromatographicComplex L E).1

/-- The second page: the cohomology of the first page in degree `-l`. -/
def secondPage (i r l : ℤ) : ModuleCat.{0} ℂ := (firstPage L E i r).homology (-l)

end FrobeniusSheaf

end WebsterWilliamson
