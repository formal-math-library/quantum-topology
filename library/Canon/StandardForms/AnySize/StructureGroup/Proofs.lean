import Canon.StandardForms.AnySize.StructureGroup.Proofs.FixedPoints
import Canon.StandardForms.AnySize.StructureGroup.Statements

/-!
# The cobordism hypothesis for a structure group, for targets of any size: proof

The classifying pair is small and does not meet the target.  The other clauses are decided on
small pieces of the target, which are lifts of small targets, where the theorem is known.

## Main results

* `StandardForms.AnySize.structureGroup_cobordism_hypothesis_proved`: the theorem.
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord CobordismLurie
open CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis for bordisms with a structure group, for targets of any size.**

Route: Lurie proves Theorem 2.4.26 from his 2.4.18 at a classifying pair of `χ` and an evident
equivalence of equivariant maps with homotopy fixed points.  The pair of his Notation 2.4.21 exists
by `CobordismGeneral.StructureGroup.exists_isClassifyingReduction`; 2.4.18 is
`CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalFrames`; the evident equivalence is
`CobordismLurie.isWeakEquivalence_restrictAlong_precomp_liftSSet`, joined to it in
`exists_isWeakEquivalence_liftedHomotopyFixedPoints`.  The framed Theorem 2.4.6, with which 2.4.18
is proved, is `CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalPoint`.  Departures: the
sources say nothing of the size of the target; a target of any universe is reduced by
`CobordismLurie.AnyUniverse.exists_small_piece` to small ones, where these theorems are known.  Any
classifying pair is allowed, and homotopy fixed points are taken of the lifted singular simplicial
group. -/
theorem structureGroup_cobordism_hypothesis_proved (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    IsWeakEquivalence (liftedEvalPoint n C) ∧
      (∃ (X P : Type) (_ : TopologicalSpace X) (_ : T2Space X)
          (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace P) (_ : MulAction G P)
          (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
          (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E))
          (_ : FiberBundle (EuclideanSpace ℝ (Fin n)) E)
          (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E)
          (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E)
          (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace),
          Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) ∧
      ∀ {X P : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
        [TopologicalSpace P] [MulAction G P]
        (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
        [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
        [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
        [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
        (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace),
        Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ →
        letI := liftedCompHom C χ
        IsEssentiallyConstant
            (symmMonoidalFun
              (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
          ∃ f : (symmMonoidalFun
                (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core ⟶
              homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
                (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core,
            IsWeakEquivalence f :=
  ⟨isWeakEquivalence_liftedEvalPoint hC hd,
    CobordismGeneral.StructureGroup.exists_isClassifyingReduction χ, fun E => by
      intro _ _ _ _ _ _ pr φ h
      exact ⟨isEssentiallyConstant_liftedStructuredTheories E hC hd,
        exists_isWeakEquivalence_liftedHomotopyFixedPoints hC hd χ E h⟩⟩

end StandardForms.AnySize
