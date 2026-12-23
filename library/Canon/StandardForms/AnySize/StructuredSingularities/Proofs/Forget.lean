import Canon.CobordismSingularities.Proofs.Structured.Assembly.ForgetInstances
import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse
import Canon.StandardForms.AnySize.StructuredSingularities.Proofs.Pairs

/-!
# Forgetting the smoothings of lifted frames

The lifted frames and smoothed frames are free Kan complexes.  So when forgetting the smoothings is
a weak equivalence, restriction of equivariant maps along it is one in every universe, for any
target, and so is the map of pairs when the target has Kan levels.

## Main results

* `StandardForms.AnySize.isWeakEquivalence_liftedForgetFramed`
* `StandardForms.AnySize.isWeakEquivalence_liftedForgetBoundary`
* `StandardForms.AnySize.isWeakEquivalence_liftedForgetPairs`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord CobordismLurie
open CobordismLurie.AnyUniverse CobordismSingularities
open CobordismLow (equivariantVertex)

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

noncomputable section

namespace StandardForms.AnySize

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1)) [SSet.KanComplex X.smoothFrames]
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)

/-- Restriction of equivariant maps along forgetting the smoothings of lifted frames is a weak
equivalence. -/
theorem isWeakEquivalence_precomp_liftedForgetVertex (hw : IsWeakEquivalence X.forgetSmoothing)
    (Y : SSet.{w}) [ModObj (liftSSet.{w} (orthogonalSing (n - (k + 1)))) Y] :
    IsWeakEquivalence (equivariantHom.precomp (Y := Y) (liftedForgetVertex.{w} X)) :=
  have := X.isModHom_forgetSmoothing
  have := liftSSet.isModHom_map.{w} (G := orthogonalSing (n - (k + 1))) X.forgetSmoothing
  have : SSet.KanComplex X.singularFrames := extSing.kanComplex _
  have : SSet.KanComplex (liftSSet.{w} X.singularFrames) :=
    CobordismGeneral.Localisation.kanComplex_ulift _
  have : SSet.KanComplex (liftSSet.{w} X.smoothFrames) :=
    CobordismGeneral.Localisation.kanComplex_ulift _
  Structured.isWeakEquivalence_precomp_of_free (liftSSet.map.{w} X.forgetSmoothing)
    (smulApp_liftSSet_injective_of_free (Structured.smulApp_topFrames_injective X))
    (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map hw) Y

/-- Restriction of the equivariant families of framed theories along forgetting is a weak
equivalence. -/
theorem isWeakEquivalence_liftedForgetFramed (hw : IsWeakEquivalence X.forgetSmoothing) :
    IsWeakEquivalence (liftedForgetFramed X C) :=
  isWeakEquivalence_precomp_liftedForgetVertex X hw _

/-- Restriction of the equivariant families of theories with free boundary along forgetting is a
weak equivalence. -/
theorem isWeakEquivalence_liftedForgetBoundary (hw : IsWeakEquivalence X.forgetSmoothing) :
    IsWeakEquivalence (liftedForgetBoundary X C) :=
  isWeakEquivalence_precomp_liftedForgetVertex X hw _

omit [SSet.KanComplex X.smoothFrames] in
/-- On the functors and the theories of pairs, forgetting the smoothings keeps the functors and
restricts the theories. -/
theorem liftedForgetPairs_comp_forgetGraph :
    liftedForgetPairs X C ≫ forgetGraph (liftedLinkValues X C) _ _ =
      forgetGraph (liftedLinkValues X C) _ _ ≫ hoPullback.map (𝟙 _) (liftedForgetBoundary X C)
        (𝟙 _) rfl (liftedForgetPairs_condition X C) :=
  map_forgetGraph _ _ _ _

variable {C} in
/-- Forgetting the smoothings on pairs is a weak equivalence. -/
theorem isWeakEquivalence_liftedForgetPairs (hw : IsWeakEquivalence X.forgetSmoothing)
    (hC : HasKanLevels C) : IsWeakEquivalence (liftedForgetPairs X C) := by
  have hS := smulApp_liftSSet_injective_of_free.{w} (Structured.smulApp_smoothFrames_injective X)
  have hF := smulApp_liftSSet_injective_of_free.{w} (Structured.smulApp_topFrames_injective X)
  have : SSet.KanComplex (symmMonoidalFun (liftGamma.{w} X.below.bord) C).core :=
    kanComplex_symmMonoidalFun_obj_of_hasKanLevels _ hC _
  have : SSet.KanComplex (liftedFramedLoopTheories k (n - (k + 1)) X.length_eq C).X :=
    KeepsKan.coherentFrom _ C hC
  have : SSet.KanComplex (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X :=
    KeepsKan.coherentFrom _ C hC
  have := Equivariant.kanComplex_equivariantHom (G := liftSSet.{w} (orthogonalSing (n - (k + 1))))
    (Y := (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X) hF
  have := Equivariant.kanComplex_equivariantHom (G := liftSSet.{w} (orthogonalSing (n - (k + 1))))
    (Y := (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X) hS
  have := Equivariant.kanComplex_equivariantHom (G := liftSSet.{w} (orthogonalSing (n - (k + 1))))
    (Y := (liftedFramedLoopTheories k (n - (k + 1)) X.length_eq C).X) hS
  refine .of_comp_right (isWeakEquivalence_forgetGraph _ _ _)
    (Eq.mpr (congrArg IsWeakEquivalence (liftedForgetPairs_comp_forgetGraph X C)) ?_)
  exact (isWeakEquivalence_forgetGraph _ _ _).comp (isWeakEquivalence_hoPullback_map
    (isWeakEquivalence_id _) (isWeakEquivalence_liftedForgetBoundary X C hw) _ _)

end StandardForms.AnySize

end
