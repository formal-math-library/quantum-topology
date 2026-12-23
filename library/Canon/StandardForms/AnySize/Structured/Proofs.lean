import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Theories
import Canon.StandardForms.AnySize.Structured.Statements

/-!
# The cobordism hypothesis for `(X, ζ)`-manifolds, for targets of any size: proof

Each clause is decided on small pieces of the target, which are lifts of small targets, where the
theorem is proved.

## Main results

* `StandardForms.AnySize.structured_cobordism_hypothesis_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie
open CobordismLurie.AnyUniverse

namespace StandardForms.AnySize

-- The instances that the statement elaborates to; other imports would pick equal ones.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver RCLike.instContinuousStar

/-- **The cobordism hypothesis for `(X, ζ)`-manifolds, for targets of any size.**

Route: Lurie deduces Theorem 2.4.18 from Theorem 2.4.6, both sides taking homotopy colimits in the
base to limits; for small targets the two are
`CobordismLow.framed_implies_structured_cobordism_hypothesis_proved` and
`HigherBord.cobordism_hypothesis_framed_proved`.  Departure: the source says nothing of the size of
the target; targets of any universe are reduced to small pieces, clause by clause, by
`CobordismLurie.AnyUniverse.isEssentiallyConstant_liftedStructuredTheories`,
`CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalPoint` and
`CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalFrames`, the last for the restriction of
theories along the lifted frames, `CobordismLurie.liftedEvalFrames`, which is the equivalence of
the third clause. -/
theorem structured_cobordism_hypothesis_proved (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsEssentiallyConstant
        (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
      IsWeakEquivalence (liftedEvalPoint n C) ∧
      ∃ f : (symmMonoidalFun
            (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core ⟶
          (equivariantHom
            (liftSSet.{w}
              (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
            (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
              (Bundle.orthonormalFrameBundle n E).TotalSpace))
            (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core).toSSet,
        IsWeakEquivalence f :=
  ⟨isEssentiallyConstant_liftedStructuredTheories E hC hd,
    isWeakEquivalence_liftedEvalPoint hC hd,
    liftedEvalFrames n E C, isWeakEquivalence_liftedEvalFrames E hC hd⟩

end StandardForms.AnySize
