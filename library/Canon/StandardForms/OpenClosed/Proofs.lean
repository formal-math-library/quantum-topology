/-
Proof that an open-closed TQFT in a symmetric monoidal category carries Frobenius objects.
-/
import Canon.Lemmas.StandardForms.OpenClosed.FunctorImage
import Canon.StandardForms.OpenClosed.Statements

/-!
# The algebraic data of an open-closed TQFT in any symmetric monoidal category

The generators of `2Cob^ext` satisfy the relations of a knowledgeable Frobenius object, and a
symmetric monoidal functor preserves these relations.

## Main results

* `StandardForms.OpenClosed.exists_frobeniusObj_proved`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj OpenClosedWord

universe v u

namespace StandardForms.OpenClosed

/-- The images of the generators give the Frobenius objects and the central homomorphism.

Route: the relations among the generators, Lauda–Pfeiffer's Proposition 3.10, are the fields of
`OpenClosedWord.PlanarGenerators.knowledgeable`, and
`StandardForms.OpenClosed.exists_frobeniusObj_image` and
`StandardForms.OpenClosed.zipper_central` carry them through the functor. Departure: as for the
theorem in vector spaces, the cobordisms are compared by the data of marked surfaces
(`OpenClosedWord.eq_of_hasData`) rather than by exhibiting diffeomorphisms. -/
theorem exists_frobeniusObj_proved (V : Type u) [Category.{v} V] [MonoidalCategory V]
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
          μ[Z.obj interval] := by
  obtain ⟨fC, fA, hC, hA, hcomm, hsymm, hι⟩ := exists_frobeniusObj_image Z
  refine ⟨fC, fA, hC, hA, hcomm, hsymm, hι, ?_⟩
  rw [hA.1]
  exact zipper_central Z

end StandardForms.OpenClosed
