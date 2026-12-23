import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.EvalComponents
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.HomSquares
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Model
import Canon.Other.Proofs.TQFT.Extended.StellarFrobenius

/-!
# The components of a morphism of stellar Frobenius algebras

A morphism of stellar separable symmetric Frobenius algebras gives components between the
evaluations in the models of source and target: tensor powers of its bimodule, with the squares at
the two elbows.
-/

universe u

namespace Canon.StellarFrobenius.Hom

open CategoryTheory Bicategory Alg2 Bord2 Bord2.Unoriented SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] {X Y : StellarFrobenius k} (f : Hom X Y)

/-- The components of a morphism at all words. -/
noncomputable abbrev components :
    Components (evalHomomorphism X.model).toSymmetricMonoidalHomomorphismData
      (evalHomomorphism Y.model).toSymmetricMonoidalHomomorphismData :=
  evalComponents fun _ => f.context.hom

/-- The squares of a morphism at the generating 1-morphisms. -/
noncomputable def generatorSquare :
    ∀ {x y : Word Unoriented.presentation.Obj} (e : Unoriented.presentation.Hom x y),
      f.components.SquareAt (ofHom e)
  | _, _, .ev => f.toStellarHom.evSquare
  | _, _, .coev => f.toStellarHom.coevSquare

end Canon.StellarFrobenius.Hom
