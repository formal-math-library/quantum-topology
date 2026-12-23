import Canon.Lemmas.StandardForms.AnySize.Proofs.InvertiblePieces
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Extension.LiftTarget

/-!
# Invertible theories with values in lifted targets

Objects, morphisms and theories are invertible exactly when their lifts to a larger universe are.
So the invertible theories on a lifted source with values in a lifted target are the lifted
invertible theories, naturally in the small target.

## Main definitions

* `StandardForms.AnySize.invertibleTheoriesLift A`: the lift of the invertible theories.

## Main results

* `StandardForms.AnySize.mem_picardLevel_liftGamma_iff`
* `StandardForms.AnySize.isIso_invertibleTheoriesLift_app`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram CobordismLurie
open CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- An object of a small complete target is invertible exactly when its lift is. -/
theorem isInvertibleObj_liftGamma_iff (hB : IsCompleteNFoldSegal (B.obj (1 : ℕ)))
    {x : (B.obj (1 : ℕ)).Obj} :
    IsInvertibleObj (liftGamma.{w} B) (ULift.up x) ↔ IsInvertibleObj B x :=
  ⟨fun ⟨y, p, e, h₀, h₁, h₂⟩ => ⟨y.down, p.down, e.down,
      (isEquivalentObj_liftGamma_iff hB _ _).1 h₀, (isEquivalentObj_liftGamma_iff hB _ _).1 h₁,
      (isEquivalentObj_liftGamma_iff hB _ _).1 h₂⟩,
    isInvertibleObj_liftGamma hB⟩

/-- The maximal Picard subgroupoid of a lifted target is the lifted one. -/
theorem mem_picardLevel_liftGamma_iff (hB : IsCompleteNFoldSegal (B.obj (1 : ℕ))) {k : SegalGamma}
    {m : (Fin n → SimplexCategory)ᵒᵖ} {q : SimplexCategoryᵒᵖ} {s : ((B.obj k).obj m).obj q} :
    (ULift.up s : (((liftGamma.{w} B).obj k).obj m).obj q) ∈
        (picardSubgroupoid.level (liftGamma.{w} B) k m).obj q ↔
      s ∈ (picardSubgroupoid.level B k m).obj q :=
  forall₂_congr fun _ _ => and_congr
    (forall_congr' fun _ => isInvertibleObj_liftGamma_iff hB)
    (forall₄_congr fun j _ _ _ => isInvertible_ulift_iff (X := (B.obj (1 : ℕ)).cellLine j) _)

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- A theory with values in a small target is invertible exactly when its lift is. -/
theorem isInvertibleTheory_lift_iff (hB : IsCompleteNFoldSegal (B.obj (1 : ℕ)))
    {Z : (symmMonoidalFun A B).Obj} :
    symmMonoidalFun.IsInvertibleTheory (((symmMonoidalFunLiftIso.{w} A B).hom.app
      (op (zeroIndex n))).app (op ⦋0⦌) (ULift.up Z)) ↔ symmMonoidalFun.IsInvertibleTheory Z :=
  and_congr
    ⟨fun h x => (isInvertibleObj_liftGamma_iff hB).1 (h (ULift.up x)),
      fun h x => (isInvertibleObj_liftGamma_iff hB).2 (h x.down)⟩
    (forall₃_congr fun j _ _ =>
      ⟨fun h f => (isInvertible_ulift_iff (X := (B.obj (1 : ℕ)).cellLine j) _).1 (h (ULift.up f)),
        fun h f => (isInvertible_ulift_iff (X := (B.obj (1 : ℕ)).cellLine j) _).2 (h f.down)⟩)

/-- The vertices of the lift of a simplex are invertible exactly when those of the simplex are. -/
theorem isInvertibleTheory_map_lift_iff (hB : IsCompleteNFoldSegal (B.obj (1 : ℕ)))
    {q : SimplexCategoryᵒᵖ} {Z : (symmMonoidalFun A B).core.obj q} (v : ⦋0⦌ ⟶ q.unop) :
    symmMonoidalFun.IsInvertibleTheory
        ((symmMonoidalFun (liftGamma.{w} A) (liftGamma.{w} B)).core.map v.op
          (((symmMonoidalFunLiftIso.{w} A B).hom.app (op (zeroIndex n))).app q (ULift.up Z))) ↔
      symmMonoidalFun.IsInvertibleTheory ((symmMonoidalFun A B).core.map v.op Z) := by
  have h : (symmMonoidalFun (liftGamma.{w} A) (liftGamma.{w} B)).core.map v.op
      (((symmMonoidalFunLiftIso.{w} A B).hom.app (op (zeroIndex n))).app q (ULift.up Z)) =
        ((symmMonoidalFunLiftIso.{w} A B).hom.app (op (zeroIndex n))).app (op ⦋0⦌)
          (ULift.up ((symmMonoidalFun A B).core.map v.op Z)) := rfl
  exact (iff_of_eq (congrArg symmMonoidalFun.IsInvertibleTheory h)).trans
    (isInvertibleTheory_lift_iff A hB)

/-- **Invertible theories with values in a small target, lifted**, as invertible theories of the
lifts, naturally in the target. -/
def invertibleTheoriesLift :
    invertibleTheoriesFunctor A ⋙ SSet.uliftFunctor.{w, 0} ⟶
      liftTarget.{w} n ⋙ invertibleTheoriesFunctor (liftGamma.{w} A) where
  app B := SSet.Subcomplex.lift (SSet.uliftFunctor.{w, 0}.map (invertibleTheories A B.obj).ι ≫
      (symmMonoidalFunLiftIso.{w} A B.obj).hom.app (op (zeroIndex n))) (by
    rintro q _ ⟨Z, rfl⟩ v
    exact (isInvertibleTheory_map_lift_iff A (B.property.2 _) v).2 (Z.down.2 v))
  naturality B B' G := SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun Z =>
    Subtype.ext rfl

/-- It is an isomorphism at every small target. -/
theorem isIso_invertibleTheoriesLift_app (B : Target.{0} n) :
    IsIso ((invertibleTheoriesLift.{w} A).app B) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun q => (isIso_iff_bijective _).2
    ⟨fun Z Z' h => ?_, fun Z => ?_⟩
  · have h' := congrArg (((symmMonoidalFunLiftIso.{w} A B.obj).inv.app (op (zeroIndex n))).app q)
      (congrArg Subtype.val h)
    exact ULift.ext _ _ (Subtype.ext (congrArg ULift.down h'))
  · exact ⟨ULift.up
      ⟨(((symmMonoidalFunLiftIso.{w} A B.obj).inv.app (op (zeroIndex n))).app q Z.1).down,
        fun v => (isInvertibleTheory_map_lift_iff.{w} A (B.property.2 _) v).1 (Z.2 v)⟩, rfl⟩

end StandardForms.AnySize
