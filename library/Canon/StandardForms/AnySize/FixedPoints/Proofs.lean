import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Theories
import Canon.StandardForms.AnySize.FixedPoints.Statements

/-!
# Structure groups with the map named, for targets of any size: proof

The classifying pair is small and does not meet the target, so the equivariant maps from the
universal space and the homotopies between them come from it alone.  The other clauses are decided
on small pieces of the target, which are lifts of small targets, where the theorem is known.

## Main results

* `StandardForms.AnySize.structureGroup_fixed_points_proved`: the theorem.
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord CobordismLurie
open CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis for a structure group, with its map, for targets of any size.**

Route: Lurie proves Theorem 2.4.26 from his 2.4.18 and an evident equivalence of equivariant maps
out of the frames with homotopy fixed points.  The former is
`CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalFrames`, with
`CobordismLurie.AnyUniverse.isEssentiallyConstant_liftedStructuredTheories`; the latter is
`CobordismLurie.isWeakEquivalence_restrictAlong_precomp_liftSSet`, joined to it in
`CobordismLurie.isWeakEquivalence_liftedTheoriesToFixedPoints`.
Departures: he names no map from the simplicial model of `EG`; such maps exist by
`CobordismLurie.nonempty_homotopyFixedPoints_liftSSet` and give homotopic composites by
`CobordismLurie.nonempty_homotopy_comp_precomp_liftSSet`.  He says nothing of the size of the
target; a target of any universe is reduced by `CobordismLurie.AnyUniverse.exists_small_piece` to
small ones, where 2.4.18 is `CobordismLow.framed_implies_structured_cobordism_hypothesis_proved`
with the framed theorem `HigherBord.cobordism_hypothesis_framed_proved`. -/
theorem structureGroup_fixed_points_proved (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    {X P : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace)
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := liftedCompHom C χ
    IsEssentiallyConstant
        (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
      Nonempty ((homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) ∧
      (∀ u, IsWeakEquivalence
        (liftedTheoriesToFixedPoints E C χ hφ ≫ pullbackToUniversalSpace u _)) ∧
      ∀ u u', Nonempty (SSet.Homotopy
        (liftedTheoriesToFixedPoints E C χ hφ ≫ pullbackToUniversalSpace u _)
        (liftedTheoriesToFixedPoints E C χ hφ ≫ pullbackToUniversalSpace u' _)) := by
  let := liftedCompHom C χ
  exact ⟨isEssentiallyConstant_liftedStructuredTheories E hC hd,
    nonempty_homotopyFixedPoints_liftSSet hφ.2.1.1 hφ.2.1.2,
    fun u => isWeakEquivalence_liftedTheoriesToFixedPoints E C
      (isWeakEquivalence_liftedEvalFrames E hC hd) χ hφ u,
    fun u u' => nonempty_homotopy_comp_precomp_liftSSet hφ.2.1.1 hφ.2.1.2 _ _ u u'⟩

end StandardForms.AnySize
