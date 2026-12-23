import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Theories
import Canon.StandardForms.AnySize.StructuredOne.Statements

/-!
# The cobordism hypothesis for `(X, ζ)`-manifolds in dimension one, any size: proof

Each clause is decided on small pieces of the target, which inherit the duals and are lifts of small
targets, where the framed theorem and its consequence for `(X, ζ)`-manifolds are proved.

## Main results

* `StandardForms.AnySize.structured_dimension_one_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie
open CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis for `(X, ζ)`-manifolds in dimension one, for targets of any size.**

Route: Lurie deduces his Theorem 2.4.18 from the framed one, Theorem 2.4.6, by building `X` out of
points.  For small targets the framed theorem is `HigherBord.cobordism_hypothesis_framed_proved` and
the deduction `CobordismLow.framed_implies_structured_cobordism_hypothesis_proved`, both taken at
n = 1; the excision in `X` used there is proved directly, as said at that theorem.
Departure: the source says nothing of the size of the target; targets of any universe are reduced
to small pieces by `CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalPoint`,
`CobordismLurie.AnyUniverse.isEssentiallyConstant_liftedStructuredTheories` and
`CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalFrames`. -/
theorem structured_dimension_one_proved
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 1)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) E] :
    IsWeakEquivalence (liftedEvalPoint 1 C) ∧
      IsEssentiallyConstant
        (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) E 1 1)) C) ∧
      IsWeakEquivalence (liftedEvalFrames 1 E C) :=
  ⟨isWeakEquivalence_liftedEvalPoint hC hd, isEssentiallyConstant_liftedStructuredTheories E hC hd,
    isWeakEquivalence_liftedEvalFrames E hC hd⟩

end StandardForms.AnySize
