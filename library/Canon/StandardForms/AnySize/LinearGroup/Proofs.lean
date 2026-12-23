import Canon.Lemmas.StandardForms.AnySize.FrameValue
import Canon.StandardForms.AnySize.LinearGroup.Proofs.Comparison
import Canon.StandardForms.AnySize.LinearGroup.Statements

/-!
# The cobordism hypothesis for the general linear group, for targets of any size: proof

The clauses without a target are those of the theorem for small targets. Each equivalence is
decided on small pieces of the target, which are lifts of small targets, where the theorem is
known; the equations between the lifted maps are computed from their definitions.

## Main results

* `StandardForms.AnySize.lurie_formulation_proved`: the theorem.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord CobordismLurie
open CobordismLurie.AnyUniverse

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis for the general linear group, for targets of any size.**

Route: the source derives the statement from its Proposition 4.1.28 (the geometric cobordism
hypothesis with the adjunction of shape and constant presheaves) and three facts: `GL(n)` and
`O(n)` are weakly equivalent (`CobordismGeneral.isWeakEquivalence_orthogonalToGL`), the actions of
`O(n)` agree (`scalarRestriction_liftedLinearAction`), and the shape of the structures is weakly
equivalent to the frames (`CobordismGeneral.isWeakEquivalence_frameShape`). For small targets the
theorem is `exists_isWeakEquivalence_symmMonoidalFun_equivariantHom_leftDerivedShape_proved`,
which gives the clauses without a target.
Departures: Proposition 4.1.28 is not used. The source says nothing of the size of the target; a
target of any universe is reduced to small ones by `AnyUniverse.exists_small_piece`, for the
comparison map in `isWeakEquivalence_liftedEvalShape`, for Lurie's form in
`AnyUniverse.isWeakEquivalence_liftedEvalPoint`,
`AnyUniverse.isEssentiallyConstant_liftedStructuredTheories` and
`AnyUniverse.isWeakEquivalence_liftedEvalFrames`. That the comparison map specialises to the
evaluation is shown strictly, on the span between the frames and the shape
(`liftedEvalShape_comp_frameShapeSpan`); the value at a frame and the point is
`liftedEvalPoint_liftedEvalFrames_const`. -/
theorem lurie_formulation_proved (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    Nonempty ((CartesianSpace.leftDerivedShape n).obj ((CartesianSpace.cechWeakEquivalences
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).Q.obj
            (structurePresheaf n E)) ≅
        (MorphismProperty.inverseImage (fun _ _ f => IsWeakEquivalence f) (Mod.forget
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))).Q.obj
            ((borelHomotopyColimit CartesianSpaceᵒᵖ (ContinuousMap.yonedaPresheaf extSimplexTop
              (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (structurePresheaf n E))) ∧
      IsWeakEquivalence (orthogonalToGL n) ∧
      Mod.scalarRestriction
          (A := liftSSet.{w}
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
          (B := liftSSet.{w}
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))
          (SSet.uliftFunctor.{w, 0}.map (orthogonalToGL n))
          (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core =
        liftedFramedAction n C ∧
      IsWeakEquivalence (liftedEvalPoint n C) ∧
      IsEssentiallyConstant
        (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
      IsWeakEquivalence (liftedEvalFrames n E C) ∧
      (∀ (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) (k : SimplexCategoryᵒᵖ)
          (T : (symmMonoidalFun
            (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k),
          (liftedEvalPoint n C).app k
              (((liftedEvalFrames n E C).app k T).1.app k (𝟙 k)
                (ULift.up (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
                  (Bundle.orthonormalFrameBundle n E).TotalSpace)))) =
            (symmMonoidalFun.evalObj C (ULift.up (PBordStrGamma.point x b))).app k T) ∧
      IsWeakEquivalence (liftedEvalShape n E C) ∧
      IsEquivariantWeakEquivalence (frameShapeSpan n E).2.1 ∧
      IsEquivariantWeakEquivalence (frameShapeSpan n E).2.2 ∧
      liftedEvalShape n E C ≫ SSet.Subcomplex.ι _ ≫
          (MonoidalClosed.pre (SSet.uliftFunctor.{w, 0}.map (frameShapeSpan n E).2.2.hom)).app
            (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core =
        liftedEvalFrames n E C ≫ SSet.Subcomplex.ι _ ≫
          (MonoidalClosed.pre (SSet.uliftFunctor.{w, 0}.map (frameShapeSpan n E).2.1.hom)).app
            (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core := by
  obtain ⟨e, -⟩ := CobordismGeneral.exists_frameShape_orbit (n := n) (E := E)
  obtain ⟨hp, hq⟩ := CobordismGeneral.isEquivariantWeakEquivalence_frameShapeSpan e
    (CobordismGeneral.isWeakEquivalence_frameShape e)
  exact ⟨(CartesianSpace.nonempty_Q_comp_leftDerivedShape_iso n).map fun i =>
      i.app (structurePresheaf n E),
    CobordismGeneral.isWeakEquivalence_orthogonalToGL n, scalarRestriction_liftedLinearAction n C,
    isWeakEquivalence_liftedEvalPoint hC hd, isEssentiallyConstant_liftedStructuredTheories E hC hd,
    isWeakEquivalence_liftedEvalFrames E hC hd,
    fun x b k T => liftedEvalPoint_liftedEvalFrames_const C (Bundle.TotalSpace.mk x b) k T,
    isWeakEquivalence_liftedEvalShape E hC hd, hp, hq, liftedEvalShape_comp_frameShapeSpan E C⟩

end StandardForms.AnySize
