import Canon.TangleGeneral.Values.Proofs.Pointed.PlaneValue
import Canon.TangleGeneral.Values.Proofs.Pointed.SolidBottom

/-!
# The bottom plane of the based solid, as values of the target

The identification of the bottom plane of the based solid with the based plane of the truncation
keeps the values of the target.

## Main results

* `TangleGeneral.Values.bottomPlaneBasedSolidIso_planeVal`
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismGeneral.Values (consIndex)

noncomputable section

namespace TangleGeneral.Values

/-- The last three directions with a zero behind are the last two with a zero behind. -/
theorem solidIndex_appendZero (j : ℕ) (K : Fin 2 → SimplexCategory) :
    (solidIndex j).obj ((appendZeroFunctor 2 1).obj K) =
      (appendZeroFunctor (j + 2) 1).obj ((planeIndex j).obj K) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (congrArg (consIndex ⦋1⦌ (j + 3)).obj ih).trans
      (Functor.congr_obj (consFunctor_comp_appendZero (j + 2)) (⦋1⦌, (planeIndex j).obj K)).symm

/-- Based planes of isomorphic diagrams have corresponding values. -/
theorem basedPlaneCongr_planeVal (j : ℕ) {A B : Local.Diagram (j + 2)} (e : A ≅ B)
    {a : NUpleSimplicialSpace.Obj A} {b : NUpleSimplicialSpace.Obj B}
    (h : (e.hom.app (op (zeroIndex (j + 2)))).app (op ⦋0⦌) a = b)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (basedPlaneCongr j e h).hom.app K ≫ planeVal j B b K =
      planeVal j A a K ≫ e.hom.app ((planeIndex j).op.obj K) := by
  induction j with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ j ih =>
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (ih (loopFibreCongr e h) (loopFibreCongr_loopPoint e h))).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (planeVal j _ _ K ≫ ·) ?_
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    change (e.hom.app _).app l ((A.map (𝟙 _)).app l z.1) = (e.hom.app _).app l z.1
    exact congrArg ((e.hom.app _).app l)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id _) l) z.1)

/-- **The bottom plane of the based solid keeps the values of the target.** -/
theorem bottomPlaneBasedSolidIso_planeVal (j : ℕ) (X : Local.Diagram (j + 3))
    (x : NUpleSimplicialSpace.Obj X) (K : Fin 2 → SimplexCategory) :
    (bottomPlaneBasedSolidIso j X x).hom.app (op K) ≫
        planeVal j ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X) (truncationBase X x) (op K) =
      solidVal j X x (op ((appendZeroFunctor 2 1).obj K)) ≫
        X.map (eqToHom (congrArg op (solidIndex_appendZero j K))) := by
  induction j with
  | zero =>
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ X.map (𝟙 _)
    exact congrArg (𝟙 _ ≫ ·) (X.map_id _).symm
  | succ j ih =>
    change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (loopSub _ _).ι.app _)
        (basedPlaneCongr_planeVal j (truncationLoopIso X x) (truncationLoopIso_loopPoint X x)
          (op K))))).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (ih (loopFibre X x) (loopPoint X x)))))).trans ?_
    refine ((congrArg (· ≫ _) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)).trans
      (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (solidVal j _ _ _ ≫ ·) ?_
    refine (Category.assoc _ _ _).trans ?_
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    change (X.map _).app l ((X.map ((consIndex ⦋1⦌ (j + 2 + 1)).op.map _)).app l z.1) =
      (X.map _).app l z.1
    rw [← NatTrans.comp_app_apply, ← X.map_comp]
    refine congrArg (fun t ↦ (X.map t).app l z.1) ?_
    refine (congrArg (· ≫ _) (eqToHom_map (consIndex ⦋1⦌ (j + 2 + 1)).op _)).trans ?_
    simp [eqToHom_app, eqToHom_op]
    exact eqToHom_trans _ _

end TangleGeneral.Values
