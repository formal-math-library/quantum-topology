import Canon.Other.Proofs.Lemmas.TQFT.Extended.ElbowSentences
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.HomComponents
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.HomNatural

/-!
# The transformation of a morphism of stellar Frobenius algebras

The squares of a morphism of stellar separable symmetric Frobenius algebras at the two elbows
commute with the values of death of a circle, separating saddle, death of a zigzag and the twists,
hence with the values of all ten generating 2-morphisms.
-/

universe u

namespace Canon.StellarFrobenius.Hom

open CategoryTheory Bicategory Alg2 Bord2 Bord2.Unoriented SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] {X Y : StellarFrobenius k} (f : Hom X Y)

lemma trace_compatible (m : space f.context.hom) (n : space f.context.inv) :
    Y.frobenius.counit (counitPairing f.context m n) =
      X.frobenius.counit (unitPairing f.context n m) :=
  (isFrobeniusCompatible_iff _ _ X.isSymmetric _).1 f.frobenius_compatible m n

/-- The squares of a morphism commute with all generating 2-morphisms. -/
theorem isNaturalAtGenerators : f.components.IsNaturalAtGenerators f.generatorSquare := by
  refine isNaturalAtGenerators_of_elbows (I := X.model) (J := Y.model) (fun _ => f.context.hom)
    f.generatorSquare ?_ ?_ ?_ ?_ ?_
  · exact f.cap_natural X.isSymmetric Y.isSymmetric f.trace_compatible
  · exact f.saddle_natural (X.frobenius.isBicentralTensor X.isSymmetric)
      (Y.frobenius.isBicentralTensor Y.isSymmetric) f.frobenius_compatible.2
  · exact f.cusp_natural
  · exact f.evTwist_natural
  · exact f.coevTwist_natural

/-- A morphism of stellar separable symmetric Frobenius algebras as a transformation between the
evaluations in the models. -/
noncomputable def transformation :
    SymmetricMonoidalTransformation (evalHomomorphism X.model) (evalHomomorphism Y.model) :=
  f.components.transformation f.generatorSquare f.isNaturalAtGenerators

end Canon.StellarFrobenius.Hom
