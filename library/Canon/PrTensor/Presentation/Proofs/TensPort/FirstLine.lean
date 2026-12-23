import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomFibrant
import Canon.PrTensor.Presentation.Proofs.TensPort.MorphismClass
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionSlice

/-!
# Completeness of the lines along the first index of spaces of morphisms

In an injectively fibrant multi-simplicial space that is complete in every direction, the spaces of
morphisms are so too, and the line along the first index is a complete Segal space.

See more: Calaque, Scheimbauer, *A note on the (∞,n)-category of cobordisms*, Sections 1.2-1.3.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe.MultiSimplicialSpace

open Canon Canon.MultiSimplicialSpace

variable {n : ℕ} {X : MultiSimplicialSpace.{w} (n + 1)}

/-- The spaces of morphisms are complete in every direction. -/
theorem isCompleteSegalSpace_direction_hom_of_forall (hX : IsInjectivelyFibrant X)
    (h : ∀ i k, (X.direction i k).IsCompleteSegalSpace) (x y : X.Object) (j : Fin n)
    (k : MultiSimplex n) : ((Hom x y).direction j k).IsCompleteSegalSpace :=
  isCompleteSegalSpace_direction_hom hX (h _ _) (h _ _) x y

/-- The line along the first index is complete with the first direction. -/
theorem isCompleteSegalSpace_firstLine (hX : IsInjectivelyFibrant X)
    (h : ∀ i k, (X.direction i k).IsCompleteSegalSpace) :
    (firstLine X).IsCompleteSegalSpace :=
  (h 0 (MultiSimplex.zero (n + 1))).of_levelwise_target
    (F := ((directionFirstIso X).app (op (MultiSimplex.zero (n + 1)))).hom)
    (fun a ↦ IsWeakEquivalence.of_isIso
      (((directionFirstIso X).app (op (MultiSimplex.zero (n + 1)))).hom.app a))
    fun _ ↦ IsInjectivelyFibrant.kanComplex_obj hX _

end BraidedDualizability.BrTensModel.Universe.MultiSimplicialSpace
