import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.CobordismProgram.Noncompact.Sanity
import Canon.StandardForms.AnySize.NoncompactFramed

/-!
# Tests for the evaluation of lifted theories on the noncompact framed surfaces

* In the lowest universe lifted theories are the small ones, and evaluation at the point is the small
  evaluation.
* Restricted along the lifted inclusion of the noncompact part, evaluation at the point is that of
  the theories on all lifted framed bordisms.
* A theory given by a natural transformation takes at the point its value there; the identity takes
  the lifted point, and the theory of the inclusion the lifted framed point.
* In every universe there are theories with different values at the point.
-/

namespace StandardForms.AnySize.NoncompactFramedSanity

open CategoryTheory Simplicial Opposite HigherCat HigherBord
open CobordismLurie (liftGamma liftedEvalPoint)
open CobordismLurie.AnyUniverseSanity (compare compare_evalObj isIso_compare)
open CobordismProgram (PBordFrNcGamma)

universe w

/-- In the lowest universe evaluation of lifted theories is evaluation of small ones, along the
isomorphism of the two spaces of theories. -/
theorem compare_evalPoint (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    IsIso (compare PBordFrNcGamma C) ∧
      compare PBordFrNcGamma C ≫ PBordFrNcGamma.evalPoint C = liftedEvalNcPoint C :=
  ⟨isIso_compare _ _, compare_evalObj C _⟩

/-- The lifted inclusion of the noncompact part into the framed bordisms. -/
noncomputable abbrev inclusion : liftGamma.{w} PBordFrNcGamma ⟶ liftGamma.{w} (PBordFrGamma 2 2) :=
  Functor.whiskerRight PBordFrNcGamma.inclusion
    ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0})

/-- Restricted along the lifted inclusion, the evaluation at the point is that of all lifted framed
bordisms. -/
theorem liftedEvalNcPoint_restrict (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2) :
    (symmMonoidalFun.precomp inclusion C).app (op (zeroIndex 2)) ≫ liftedEvalNcPoint C =
      liftedEvalPoint 2 C := by
  refine Eq.trans ?_ (symmMonoidalFun.evalObj_eq (A := liftGamma.{w} (PBordFrGamma 2 2)) C
    (ULift.up (PBordFrGamma.point 2))).symm
  refine (congrArg ((symmMonoidalFun.precomp inclusion C).app (op (zeroIndex 2)) ≫ ·)
    (symmMonoidalFun.evalObj_eq (A := liftGamma.{w} PBordFrNcGamma) C
      (ULift.up PBordFrNcGamma.point))).trans ?_
  exact coherentNat.precomp_evalAt _ _ _

/-- A theory given by a natural transformation takes at the point its value there. -/
theorem liftedEvalNcPoint_ofNatTrans {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2}
    (Z : liftGamma.{w} PBordFrNcGamma ⟶ C) :
    (liftedEvalNcPoint C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans Z) =
      ((Z.app (1 : ℕ)).app (op (zeroIndex 2))).app (op ⦋0⦌) (ULift.up PBordFrNcGamma.point) :=
  symmMonoidalFun.evalObj_app_ofNatTrans Z _

/-- The identity theory takes at the point the lifted point. -/
theorem liftedEvalNcPoint_id :
    (liftedEvalNcPoint (liftGamma.{w} PBordFrNcGamma)).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans (𝟙 _)) = ULift.up PBordFrNcGamma.point :=
  liftedEvalNcPoint_ofNatTrans (𝟙 _)

/-- The theory given by the lifted inclusion into the framed bordisms takes at the point the lift of
the standard framed point. -/
theorem liftedEvalNcPoint_inclusion :
    (liftedEvalNcPoint (liftGamma.{w} (PBordFrGamma 2 2))).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans inclusion) = ULift.up (PBordFrGamma.point 2) :=
  liftedEvalNcPoint_ofNatTrans inclusion

/-- In every universe there are two lifted theories with different values at the point. -/
theorem liftedEvalNcPoint_ne :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2)
      (Z Z' : (symmMonoidalFun (liftGamma.{w} PBordFrNcGamma) C).Obj),
      (liftedEvalNcPoint C).app (op ⦋0⦌) Z ≠ (liftedEvalNcPoint C).app (op ⦋0⦌) Z' := by
  refine ⟨(Functor.const _).obj ((Functor.const _).obj (discrete.obj (ULift.{w} Bool))),
    symmMonoidalFun.ofNatTrans
    { app := fun _ =>
        { app := fun _ => SSet.const (Y := discrete.obj (ULift.{w} Bool)) (ULift.up true) } },
    symmMonoidalFun.ofNatTrans
    { app := fun _ =>
        { app := fun _ => SSet.const (Y := discrete.obj (ULift.{w} Bool)) (ULift.up false) } },
    fun h => ?_⟩
  rw [liftedEvalNcPoint_ofNatTrans, liftedEvalNcPoint_ofNatTrans] at h
  exact Bool.noConfusion (congrArg ULift.down h)

end StandardForms.AnySize.NoncompactFramedSanity
