import Canon.Bordism.Higher.GeneralLinear.Proofs
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Theories
import Canon.StandardForms.AnySize.LinearGroup

/-!
# The lifted comparison map out of the shape of the structures

For a target of any size the comparison map of the cobordism hypothesis for the general linear
group is a weak equivalence: this is decided on small pieces of the target, which are lifts of
small targets, where it is known. On the lifted span between the frames and the shape it restricts
to the restriction along the frames, as the small one does, and the action of the general linear
group on lifted framed theories restricts to that of the orthogonal group.

## Main results

* `StandardForms.AnySize.scalarRestriction_liftedLinearAction`: the two actions.
* `StandardForms.AnySize.isWeakEquivalence_liftedEvalShape`: the weak equivalence.
* `StandardForms.AnySize.liftedEvalShape_comp_frameShapeSpan`: the square with the restriction
  along the frames.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat HigherBord CobordismLurie CobordismLurie.AnyUniverse

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- The action of the general linear group on lifted framed theories, restricted along the lifted
inclusion of the orthogonal group, is the action of the orthogonal group. -/
theorem scalarRestriction_liftedLinearAction (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    Mod.scalarRestriction
        (A := liftSSet.{w}
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
        (B := liftSSet.{w}
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))
        (SSet.uliftFunctor.{w, 0}.map (orthogonalToGL n))
        (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core =
      liftedFramedAction n C :=
  ModObj.ext _ _ rfl

variable {n : ℕ} {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The small comparison map is the map to equivariant maps given by the pairing of framed bordisms
with the shape of the structures. -/
theorem evalShape_eq_curry (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    PBordStrGamma.evalShape n E Z =
      equivariantHom.curry
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        (symmMonoidalFun.pair (PBordFrGamma.shapePairing n E)
          (fun m _ _ g => PBordFrGamma.shapePairing_map m g)
          (fun _ _ f K => PBordFrGamma.shapePairing_app f K) Z)
        (symmMonoidalFun.pair_smulApp
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
          (PBordFrGamma.shapePairing n E)
          (fun m _ _ g => PBordFrGamma.shapePairing_map m g)
          (fun _ _ f K => PBordFrGamma.shapePairing_app f K)
          (fun m K c g x s => PBordFrGamma.shapePairing_smulApp m K c g x s) Z) := by
  ext k T
  rfl

/-- The lifted comparison map is the map to equivariant maps given by the lifted pairing. -/
theorem liftedEvalShape_eq_curry (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    liftedEvalShape n E C =
      equivariantHom.curry
        (liftSSet.{w}
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))
        (symmMonoidalFun.pair (liftedShapePairing n E) (liftedShapePairing_map n E)
          (liftedShapePairing_app n E) C)
        (symmMonoidalFun.pair_smulApp
          (liftSSet.{w}
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))
          (liftedShapePairing n E) (liftedShapePairing_map n E) (liftedShapePairing_app n E)
          (liftedShapePairing_smulApp n E) C) := by
  ext k T
  rfl

/-- The comparison map with values in a lift is a weak equivalence when the small one is. -/
theorem isWeakEquivalence_liftedEvalShape_liftGamma
    {Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (h : IsWeakEquivalence (PBordStrGamma.evalShape n E Z)) :
    IsWeakEquivalence (liftedEvalShape n E (liftGamma.{w} Z)) := by
  rw [evalShape_eq_curry] at h
  rw [liftedEvalShape_eq_curry]
  exact @isWeakEquivalence_curry_of_lift
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)) _ _ _ _ _
    (liftSSet.grpObj _).toMonObj (liftSSet.modObj _ _) _
    (liftedLinearAction n (liftGamma.{w} Z)) (fun _ _ _ => rfl) _ _ _ _ _ _
    ((symmMonoidalFunLiftIso (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) Z).app
      (op (zeroIndex n))).hom (Iso.isIso_hom _) (framedTheoriesLiftIso n Z).hom (Iso.isIso_hom _)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) h

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- **The comparison map is a weak equivalence**, for targets of any size with duals. -/
theorem isWeakEquivalence_liftedEvalShape [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) : IsWeakEquivalence (liftedEvalShape n E C) := by
  rw [liftedEvalShape_eq_curry]
  refine isWeakEquivalence_curry_pair_of_subDiagrams (isSmallDiagram_liftGamma _)
    (isSmallDiagram_liftGamma _) ?_ ?_ (hasKanLevels_of_complete hC) (liftedShapePairing n E)
    (liftedShapePairing_map n E) (liftedShapePairing_app n E) _ fun T hT => ?_
  · exact fun m => inferInstanceAs (Small.{0} (ULift.{w} _))
  · exact fun c p g g' h => ULift.ext _ _ (smulApp_universalSpace_injective _ (ULift.down p).2
      (congrArg (fun z => (ULift.down z).2) h))
  obtain ⟨Y, Z, e, hle, hKY, hZ, hdZ⟩ := exists_small_piece hC T hT
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ :=
    exists_isWeakEquivalence_symmMonoidalFun_equivariantHom_leftDerivedShape_proved n Z hZ
      (hdZ hd) E
  exact ⟨Y, hle, hKY, isWeakEquivalence_curry_pair_of_iso e.hom (liftedShapePairing n E)
    (liftedShapePairing_map n E) (liftedShapePairing_app n E) _
    (liftedEvalShape_eq_curry E (liftGamma.{w} Z) ▸
      isWeakEquivalence_liftedEvalShape_liftGamma E h)⟩

/-- **The square with the restriction along the frames**: followed by restriction along the lifted
second leg of the span, the comparison map is the restriction along the frames followed by
restriction along the lifted first leg. -/
theorem liftedEvalShape_comp_frameShapeSpan (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    liftedEvalShape n E C ≫ SSet.Subcomplex.ι _ ≫
        (MonoidalClosed.pre (SSet.uliftFunctor.{w, 0}.map (frameShapeSpan n E).2.2.hom)).app
          (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core =
      liftedEvalFrames n E C ≫ SSet.Subcomplex.ι _ ≫
        (MonoidalClosed.pre (SSet.uliftFunctor.{w, 0}.map (frameShapeSpan n E).2.1.hom)).app
          (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core := by
  rw [← CobordismLow.ihomPrecomp_eq_pre, ← CobordismLow.ihomPrecomp_eq_pre]
  ext k T
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext z
  exact symmMonoidalFun.pair_app_eq (liftedShapePairing n E) (liftedShapePairing_map n E)
    (liftedShapePairing_app n E) (liftedFrame n E) (liftedFrame_map n E) (liftedFrame_app n E)
    (SSet.uliftFunctor.{w, 0}.map (frameShapeSpan n E).2.2.hom)
    (SSet.uliftFunctor.{w, 0}.map (frameShapeSpan n E).2.1.hom)
    (fun m K d x r => congrArg ULift.up (StableStrTuple.postcomp_congr
      (CobordismGeneral.shapeTotal_frameShapeSpan d (ULift.down r))
      (isFibrewiseIso_shapeTotal _) (isFibrewiseIso_frameTotal _) (ULift.down x)))
    C _ z

end StandardForms.AnySize
