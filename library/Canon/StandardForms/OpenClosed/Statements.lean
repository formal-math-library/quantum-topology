/-
The Frobenius algebra objects of an open-closed TQFT in a symmetric monoidal category.
-/
import Canon.Bordism.OpenClosed.TQFT
import Canon.Bordism.OpenClosed.WordGenerators
import Canon.CategoryTheory.Monoidal.Frobenius

/-!
# The algebraic data of an open-closed TQFT in any symmetric monoidal category

* `StandardForms.OpenClosed.exists_frobeniusObj`: with the images of the generators, the value on
  the circle is a commutative Frobenius object, the value on the interval a symmetric one, and the
  image of the zipper is a homomorphism of monoids which satisfies the knowledge relation.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj OpenClosedWord

universe v u

namespace StandardForms.OpenClosed

/-- Let `Z` be an open-closed TQFT with values in a symmetric monoidal category `V`, with
comparisons `Z X ⊗ Z Y ≅ Z (X ⊗ Y)` and `𝟙 ≅ Z 𝟙`. Through these, the pair of pants, the disc and
their reverses make `Z (S¹)` a commutative Frobenius object; the flat strip, the half disc and
their reverses make `Z I` a symmetric Frobenius object; the image `ι` of the zipper is a
homomorphism of the monoids, and `μ ∘ (ι ⊗ 1) = μ ∘ (1 ⊗ ι) ∘ σ` on `Z (S¹) ⊗ Z I`.

Catalogue: qt-thm-w-std-algebraic-data-extracted-from-an-openclosed-2d-t -/
theorem exists_frobeniusObj (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [SymmetricCategory V] (Z : OpenClosedTQFT V) :
    ∃ (_ : FrobeniusObj (Z.obj circle)) (_ : FrobeniusObj (Z.obj interval)),
      (μ[Z.obj circle] = Functor.LaxMonoidal.μ Z.toFunctor circle circle ≫ Z.map pantsHom ∧
        η[Z.obj circle] = Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map discHom ∧
        Δ[Z.obj circle] = Z.map copantsHom ≫ Functor.OplaxMonoidal.δ Z.toFunctor circle circle ∧
        ε[Z.obj circle] = Z.map capHom ≫ Functor.OplaxMonoidal.η Z.toFunctor) ∧
      (μ[Z.obj interval] = Functor.LaxMonoidal.μ Z.toFunctor interval interval ≫ Z.map mergeHom ∧
        η[Z.obj interval] = Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map halfDiscHom ∧
        Δ[Z.obj interval] =
          Z.map splitHom ≫ Functor.OplaxMonoidal.δ Z.toFunctor interval interval ∧
        ε[Z.obj interval] = Z.map halfDiscCapHom ≫ Functor.OplaxMonoidal.η Z.toFunctor) ∧
      IsCommMonObj (Z.obj circle) ∧ IsSymmetricFrobeniusObj (Z.obj interval) ∧
      IsMonHom (Z.map zipperHom) ∧
      (Z.map zipperHom ▷ Z.obj interval) ≫ μ[Z.obj interval] =
        (β_ (Z.obj circle) (Z.obj interval)).hom ≫ (Z.obj interval ◁ Z.map zipperHom) ≫
          μ[Z.obj interval] :=
  sorry

end StandardForms.OpenClosed
