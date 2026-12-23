import Canon.Published.HigherCategory.LoopingMap
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.LoopingPath
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the map induced on loopings

* The image of an arrow has the expected underlying arrow, identity arrows go to identity arrows,
  and composition witnesses go to composition witnesses.
* The identity map induces the identity map, and a composite induces the composite.
* On the nerve of a category the induced map of a functor is the functor on endomorphisms. For
  the homomorphism from `ℤˣ` to the units of `ℤ/5` it is injective, for the trivial homomorphism
  from `ℤˣ` to itself it is not.
* An isomorphism induces an isomorphism, and a levelwise weak homotopy equivalence of spaces with
  Kan levels a levelwise weak homotopy equivalence.
* The map is the first step of the map induced on iterated loopings, and the map of loopings of a
  map of `Γ`-objects is made of such maps.
-/

namespace Published.HigherCategory.LoopingMapSanity

universe v u

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace

/-! ### The action on arrows -/

section Arrows

variable {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} (n + 1)}

/-- The arrow under the image of a point of the looping is the image under `f` of the arrow under
the point. -/
theorem loopingMap_app_comp_fst (f : X ⟶ Y) (x : X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (loopingMap f x).app k ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ ((curryMap f).app (op ⦋1⦌)).app k :=
  homSpaceMap_app_comp_fst f x x k

/-- The identity arrow of `x` goes to the identity arrow of the image of `x`. -/
theorem objMap_loopingMap_idHom (f : X ⟶ Y) (x : X.Obj) :
    objMap (loopingMap f x) (X.idHom x) = Y.idHom (objMap f x) :=
  objMap_homSpaceMap_idHom f x

/-- The induced map respects composition: every composition witness of three arrows from `x` to
itself goes to a composition witness of the images of these three arrows. -/
theorem exists_compSpace_loopingMap (f : X ⟶ Y) (x : X.Obj) (t : (X.compSpace x x x).Obj) :
    ∃ s : (Y.compSpace (objMap f x) (objMap f x) (objMap f x)).Obj,
      objMap (Y.compFirst _ _ _) s = objMap (loopingMap f x) (objMap (X.compFirst x x x) t) ∧
      objMap (Y.compSecond _ _ _) s = objMap (loopingMap f x) (objMap (X.compSecond x x x) t) ∧
      objMap (Y.compComposite _ _ _) s =
        objMap (loopingMap f x) (objMap (X.compComposite x x x) t) :=
  ⟨objMap (compSpaceMap f x x x) t,
    congrArg (fun g => objMap g t) (compSpaceMap_comp_compFirst f x x x),
    congrArg (fun g => objMap g t) (compSpaceMap_comp_compSecond f x x x),
    congrArg (fun g => objMap g t) (compSpaceMap_comp_compComposite f x x x)⟩

/-- The identity map induces the identity map of the looping. -/
theorem loopingMap_id (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) :
    loopingMap (𝟙 X) x = 𝟙 (X.looping x) :=
  homSpaceMap_id X x x

/-- The map induced on loopings by a composite is the composite of the induced maps. -/
theorem loopingMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.Obj) :
    loopingMap (f ≫ g) x = loopingMap f x ≫ loopingMap g (objMap f x) :=
  homSpaceMap_comp f g x x

end Arrows

/-! ### Nerves of categories -/

section Nerve

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

/-- The map that a functor `F` induces on the loopings of nerves at an object `x` acts on the
endomorphisms of `x` as `F`. -/
theorem homEquiv_objMap_loopingMap (F : C ⥤ D) (x : C)
    (u : ((discreteSpace.obj (nerve C)).looping (n := 0) (nerveEquiv.symm x)).Obj) :
    nerve.homEquiv (discreteSpace.homObjEquiv (nerve D) _ _
        (objMap (loopingMap (discreteSpace.map (nerveMap F)) (nerveEquiv.symm x)) u)) =
      F.map (discreteSpace.nerveHomEquiv x x u) :=
  (congrArg nerve.homEquiv (discreteSpace.homObjEquiv_homSpaceMap _ _ (nerveMap F) u)).trans
    (homEquiv_map_nerveMap F _)

/-- The map that a functor induces on the loopings of nerves at `x` is injective on objects
exactly when the functor is injective on the endomorphisms of `x`. -/
theorem injective_objMap_loopingMap_iff (F : C ⥤ D) (x : C) :
    Function.Injective (objMap (loopingMap (n := 0) (discreteSpace.map (nerveMap F))
        (nerveEquiv.symm x))) ↔
      Function.Injective (F.map : (x ⟶ x) → (F.obj x ⟶ F.obj x)) := by
  have h := homEquiv_objMap_loopingMap F x
  let e := discreteSpace.nerveHomEquiv x x
  refine ⟨fun hi a b hab => e.symm.injective (hi ?_), fun hi a b hab => e.injective (hi ?_)⟩
  · refine (discreteSpace.homObjEquiv (nerve D) _ _).injective (nerve.homEquiv.injective ?_)
    exact (h _).trans ((congrArg F.map (e.apply_symm_apply a)).trans
      (hab.trans ((congrArg F.map (e.apply_symm_apply b)).symm.trans (h _).symm)))
  · exact (h a).symm.trans
      ((congrArg (fun c => nerve.homEquiv (discreteSpace.homObjEquiv (nerve D) _ _ c)) hab).trans
        (h b))

/-- The homomorphism from the group `ℤˣ` to the group of units of `ℤ/5` induces an injective map
on the objects of the loopings: `-1` does not go to the identity arrow. -/
theorem injective_objMap_loopingMap_units :
    Function.Injective (objMap (loopingMap (n := 0) (discreteSpace.map (nerveMap
      (Units.map (Int.castRingHom (ZMod 5)).toMonoidHom).toFunctor))
        (nerveEquiv.symm (SingleObj.star ℤˣ)))) :=
  (injective_objMap_loopingMap_iff _ _).2
    (show Function.Injective (Units.map (Int.castRingHom (ZMod 5)).toMonoidHom) by decide)

/-- The trivial homomorphism from the group `ℤˣ` to itself induces a map that is not injective on
the objects of the loopings. -/
theorem not_injective_objMap_loopingMap_units :
    ¬ Function.Injective (objMap (loopingMap (n := 0) (discreteSpace.map (nerveMap
      (1 : ℤˣ →* ℤˣ).toFunctor)) (nerveEquiv.symm (SingleObj.star ℤˣ)))) := fun h =>
  absurd ((injective_objMap_loopingMap_iff _ _).1 h)
    (show ¬ Function.Injective (1 : ℤˣ →* ℤˣ) by decide)

end Nerve

/-! ### Equivalences -/

section Equivalence

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- An isomorphism induces an isomorphism of loopings. -/
theorem isIso_loopingMap (f : X ⟶ Y) [IsIso f] (x : X.Obj) : IsIso (loopingMap f x) :=
  isIso_homSpaceMap f x x

/-- A levelwise weak homotopy equivalence between (n+1)-uple simplicial spaces with Kan levels
induces a levelwise weak homotopy equivalence of loopings. -/
theorem isWeakEquivalence_loopingMap_app (f : X ⟶ Y) (x : X.Obj)
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (kY : ∀ M, SSet.KanComplex (Y.obj M))
    (h : ∀ M, IsWeakEquivalence (f.app M)) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((loopingMap f x).app k) :=
  isWeakEquivalence_homSpaceMapOfEq_app f rfl rfl kX kY h k

end Equivalence

/-! ### Iterated loopings and `Γ`-objects -/

section Iterated

variable {n : ℕ}

/-- The induced map is the map induced on one-fold iterated loopings. -/
theorem loopingMap_eq_iteratedLoopingMap {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    (x : X.Obj) : loopingMap f x = iteratedLoopingMap 1 f rfl :=
  rfl

/-- The map of loopings induced by a map `Z` of constant `Γ`-objects is, at every `⟨m⟩`, the map
induced on loopings by the value of `Z` there. -/
theorem loopGammaMap_const_app {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) (x : X.Obj)
    (m : SegalGamma) :
    (loopGammaMap 1 ((Functor.const SegalGamma).map f) (e := x) rfl).app m = loopingMap f x :=
  rfl

end Iterated

end Published.HigherCategory.LoopingMapSanity
