import Canon.Topology.Homotopy.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup


universe u

open CategoryTheory

structure PointedTopCat.HomotopyGroupFunctor (n : ℕ) where
  functor : PointedTopCat.{u} ⥤ AddCommGrpCat.{u}
  equiv (X : PointedTopCat.{u}) :
    functor.obj X ≃+ Additive (HomotopyGroup (Fin (n + 2)) X.right X.pt)
  equiv_map {X Y : PointedTopCat.{u}} (f : X ⟶ Y) (γ : GenLoop (Fin (n + 2)) X.right X.pt) :
    equiv Y (functor.map f ((equiv X).symm (Additive.ofMul (Quotient.mk _ γ)))) =
      Additive.ofMul (Quotient.mk _ ⟨f.right.hom.comp γ.1, fun y hy => by
        rw [ContinuousMap.comp_apply, γ.2 y hy]
        exact congrArg (fun g : TopCat.of PUnit.{u + 1} ⟶ Y.right => g.hom PUnit.unit)
          (Under.w f)⟩)
