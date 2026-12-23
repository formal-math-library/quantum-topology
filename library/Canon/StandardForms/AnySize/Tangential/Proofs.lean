import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Theories
import Canon.Lemmas.StandardForms.AnySize.FrameValue
import Canon.StandardForms.AnySize.Tangential.Statements

/-!
# The cobordism hypothesis for `(X, ζ)`-manifolds, for targets of any size: proof

The equivalence is decided on small pieces of the target, which are lifts of small targets, where
the theorem is known; the value at a frame and the framed point is computed from the definitions
of the lifted maps.

## Main results

* `StandardForms.AnySize.tangential_cobordism_hypothesis_proved`: the theorem.
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord CobordismLurie
open CobordismLurie.AnyUniverse

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis for `(X, ζ)`-manifolds, with its map, for targets of any size.**

Route: Lurie derives 2.4.18 from 2.4.6; for small targets this is
`CobordismLow.framed_implies_structured_cobordism_hypothesis_proved` with
`HigherBord.cobordism_hypothesis_framed_proved`.  Departure: he says nothing of the size of the
target; a target of any universe is reduced to small ones by
`CobordismLurie.AnyUniverse.isEssentiallyConstant_liftedStructuredTheories` and
`CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalFrames`.  The value at a frame and the
framed point, his Remark 2.4.19, is `liftedEvalPoint_liftedEvalFrames_const`. -/
theorem tangential_cobordism_hypothesis_proved (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsEssentiallyConstant
        (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
      IsWeakEquivalence (liftedEvalFrames n E C) ∧
      ∀ (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) (k : SimplexCategoryᵒᵖ)
        (T : (symmMonoidalFun
          (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k),
        (liftedEvalPoint n C).app k
            (((liftedEvalFrames n E C).app k T).1.app k (𝟙 k)
              (ULift.up (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
                (Bundle.orthonormalFrameBundle n E).TotalSpace)))) =
          (symmMonoidalFun.evalObj C (ULift.up (PBordStrGamma.point x b))).app k T :=
  ⟨isEssentiallyConstant_liftedStructuredTheories E hC hd,
    isWeakEquivalence_liftedEvalFrames E hC hd,
    fun x b k T => liftedEvalPoint_liftedEvalFrames_const C (Bundle.TotalSpace.mk x b) k T⟩

end StandardForms.AnySize
