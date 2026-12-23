/-
Field theories out of extended bordisms in every universe.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.UnitEnds
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.HigherCat.KDualizable
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Theories
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Truncation

/-!
# Field theories out of extended bordisms in every universe

A map to a complete target of dimension one above that of the bordisms, from an object whose
truncation is symmetric monoidal with duals, gives theories out of the extended bordisms with
prescribed value at the point and all values, up to paths, in the image of the map.

## Main results

* `BraidedDualizability.FFTEngine.exists_extended_theory_over`
* `BraidedDualizability.FFTEngine.hasDuals_truncation_of_isKDualizable`
-/

universe v

open CategoryTheory Opposite Simplicial HigherCat HigherBord MonoidalCategory
  CartesianMonoidalCategory

namespace BraidedDualizability.FFTEngine

variable {n : ℕ}

/-- Duals up to one dimension below the top are duals of the truncation. -/
theorem hasDuals_truncation_of_isKDualizable (hn : 1 ≤ n) {A : Diagram.{v} (n + 1)}
    (h : IsKDualizable n A) : HasDuals (A ⋙ NUpleSimplicialSpace.truncation n 1) := by
  refine ⟨?_, fun j hj hjn => ?_⟩
  · have h' := h.1
    unfold AdmitsAdjoints at h' ⊢
    rw [CobordismGeneral.Slices.cells_one_deloopingSpace_truncation hn]
    exact h'
  · have h' := h.2 j hj hjn
    unfold AdmitsAdjoints at h' ⊢
    change ∀ f, _
    rw [show ((A ⋙ NUpleSimplicialSpace.truncation n 1).obj (1 : ℕ)).cells j =
      (A.obj (1 : ℕ)).cells j from CobordismGeneral.Slices.cells_truncation hjn _]
    exact h'

/-- The values of a map carried down from the truncation. -/
theorem valueAt_down {X : Diagram.{v} n} {A : Diagram.{v} (n + 1)}
    (Z : (symmMonoidalFun X (trunc A)).Obj) (d : Index (n + 1))
    (y : ((X.obj d.1).obj ((forgetIndex n).obj d).2) _⦋0⦌) :
    valueAt (F := X ⋙ NUpleSimplicialSpace.extensionFunctor n) d y
        ((down (X := X) (A := A)).app (op ⦋0⦌) Z) =
      ((A.obj d.1).map ((collapseLast n).app d.2.unop).op).app (op ⦋0⦌)
        (valueAt (F := X) (A := trunc A) ((forgetIndex n).obj d) y Z) := by
  have h := reindex_postcomp_evalAt (G := Functor.uncurry.obj (trunc A)) (forgetIndex n)
    (sourceDown X) (Functor.whiskerRight (degeneracy n) (Functor.uncurry.obj A)) d
    ⟨y, ULift.up (Quot.mk _ (toZero d.2.unop))⟩
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) Z
  unfold valueAt coherentHom.evalAt down
  refine h'.trans ?_
  have e : ((sourceDown X).app d).app (op ⦋0⦌) ⟨y, ULift.up (Quot.mk _ (toZero d.2.unop))⟩ =
      ⟨y, ULift.up (Quot.mk _ (toZero ((forgetIndex n).obj d).2.unop))⟩ :=
    Prod.ext rfl ((subsingleton_cellZero n _ _).elim _ _)
  rw [e]
  change (((A.map (𝟙 d.1)).app _ ≫ (A.obj d.1).map _).app (op ⦋0⦌)) _ = _
  rw [A.map_id]
  rfl

/-- **Extended field theories in every universe.** For a map to a symmetric monoidal complete
object of one dimension more, from one whose truncation is symmetric monoidal with duals, and an
object of the source there is a theory out of the extended bordisms with that value at the point
whose values are, up to paths, images of cells of the source. -/
theorem exists_extended_theory_over {A D : Diagram.{v} (n + 2)}
    (hA : IsSymmetricMonoidalComplete A) (hD : IsSymmetricMonoidal (trunc D))
    (hd : HasDuals (trunc D)) (F : D ⟶ A) (x : (D.obj (1 : ℕ)).Obj) :
    ∃ Z : (symmMonoidalFun (liftGamma.{v} (PBordFrGamma (n + 1) (n + 1)) ⋙
        NUpleSimplicialSpace.extensionFunctor (n + 1)) A).Obj,
      SSet.π₀.mk ((symmMonoidalFun.evalObj A (A := liftGamma.{v} (PBordFrGamma (n + 1) (n + 1)) ⋙
          NUpleSimplicialSpace.extensionFunctor (n + 1))
          (ULift.up.{v, 0} (PBordFrGamma.point (n + 1)))).app (op ⦋0⦌) Z) =
        SSet.π₀.mk (NUpleSimplicialSpace.objMap (F.app (1 : ℕ)) x) ∧
      ∀ d y, ∃ b, SSet.π₀.mk (valueAt d y Z) =
        SSet.π₀.mk (((F.app d.1).app d.2).app (op ⦋0⦌) b) := by
  have := isIso_fromTrunc D
  obtain ⟨x₀, hx₀⟩ := ((CategoryTheory.isIso_iff_bijective
    ((fromTrunc D).app (op ⦋0⦌))).1 inferInstance).2 x
  obtain ⟨Z₀, hZ₀, hval⟩ := exists_theory_over
    (isSymmetricMonoidalComplete_comp_truncation hA) hD hd
    (Functor.whiskerRight F (NUpleSimplicialSpace.truncation (n + 1) 1)) x₀
  refine ⟨down.app (op ⦋0⦌) Z₀, ?_, fun d y => ?_⟩
  · refine (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
      (down_evalObj (X := liftGamma.{v} (PBordFrGamma (n + 1) (n + 1))) (A := A)
        (ULift.up.{v, 0} (PBordFrGamma.point (n + 1)))) (op ⦋0⦌)) Z₀)).trans ?_
    refine ((SSet.mapπ₀_mk (fromTrunc A) _).symm.trans ((congrArg (SSet.mapπ₀ (fromTrunc A))
      hZ₀).trans (SSet.mapπ₀_mk _ _))).trans (congrArg SSet.π₀.mk ?_)
    refine Eq.trans ?_ (congrArg (NUpleSimplicialSpace.objMap (F.app (1 : ℕ))) hx₀)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((F.app (1 : ℕ)).naturality
      ((collapseLast (n + 1)).app (zeroIndex (n + 2))).op) (op ⦋0⦌)) x₀).symm
  · obtain ⟨b, hb⟩ := hval ((forgetIndex (n + 1)).obj d) y
    refine ⟨((D.obj d.1).map ((collapseLast (n + 1)).app d.2.unop).op).app (op ⦋0⦌) b, ?_⟩
    refine (congrArg SSet.π₀.mk (valueAt_down Z₀ d y)).trans ?_
    refine ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) hb).trans
      (SSet.mapπ₀_mk _ _))).trans (congrArg SSet.π₀.mk ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((F.app d.1).naturality
      ((collapseLast (n + 1)).app d.2.unop).op) (op ⦋0⦌)) b).symm

end BraidedDualizability.FFTEngine
