import Canon.Lemmas.StandardForms.AnySize.OnObjectsMap

/-!
# The full sub-(∞,2)-categories on all families of objects together

The disjoint union, over all families of objects with a given set of indices, of the full
sub-(∞,2)-categories on them depends functorially on the 2-fold Segal space, and each of them is a
retract of it.

## Main definitions

* `StandardForms.AnySize.onFamilies ι`: the disjoint union.
* `StandardForms.AnySize.toFamilies X x`, `StandardForms.AnySize.ofFamilies X x i`: the inclusion of
  one of them and a retraction.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace (objMap)

noncomputable section

namespace StandardForms.AnySize

section Maps

variable {X X' X'' : NUpleSimplicialSpace.{w} 2} {ι κ μ : Type w}

/-- The identity induces the identity of the full sub-(∞,2)-category on a family. -/
theorem onObjects.map_eq_id {x : ι → X.Obj} {f : X ⟶ X} {φ : ι → ι}
    (h : ∀ i, objMap f (x i) = x (φ i)) (hf : f = 𝟙 X) (hφ : φ = id) :
    onObjects.map f φ h = 𝟙 (onObjects X x) := by
  subst hf hφ
  exact NatTrans.ext (funext fun i => NatTrans.ext (funext fun j => hoPullback.map_id
    ((((vertexMaps 1).app ((splitFirst 1).obj X)).app i).app (op fun _ : Fin 1 => j.unop))
    ((((vertexPowers 1).map (labelPoints X x)).app i).app (op fun _ : Fin 1 => j.unop))))

/-- The maps of full sub-(∞,2)-categories on families compose. -/
theorem onObjects.map_comp {x : ι → X.Obj} {x' : κ → X'.Obj} {x'' : μ → X''.Obj} {f : X ⟶ X'}
    {φ : ι → κ} {f' : X' ⟶ X''} {φ' : κ → μ} {g : X ⟶ X''} {ψ : ι → μ}
    (h : ∀ i, objMap f (x i) = x' (φ i)) (h' : ∀ i, objMap f' (x' i) = x'' (φ' i))
    (h'' : ∀ i, objMap g (x i) = x'' (ψ i)) (hg : f ≫ f' = g) (hψ : φ' ∘ φ = ψ) :
    onObjects.map f φ h ≫ onObjects.map f' φ' h' = onObjects.map g ψ h'' := by
  subst hg hψ
  refine (Functor.whiskerRight_comp _ _ _).symm.trans (congrArg (Functor.whiskerRight · _) ?_)
  refine (Functor.map_comp _ _ _).symm.trans (congrArg Functor.curry.map ?_)
  exact (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullbackFunctor.map_congr _ _ rfl rfl rfl)

end Maps

/-- The disjoint copies of a simplicial set, one for each element of a set. -/
def copies : Type w ⥤ SSet.{w} ⥤ SSet.{w} where
  obj S :=
    { obj := fun A =>
        { obj := fun m => A.obj m × S
          map := fun g => ↾fun p => (A.map g p.1, p.2)
          map_id := fun m => by
            refine ConcreteCategory.hom_ext _ _ fun p => ?_
            exact Prod.ext (Functor.map_id_apply A m p.1) rfl
          map_comp := fun g g' => by
            refine ConcreteCategory.hom_ext _ _ fun p => ?_
            exact Prod.ext (Functor.map_comp_apply A g g' p.1) rfl }
      map := fun {A _} f =>
        { app := fun m => ↾fun p => (f.app m p.1, p.2)
          naturality := fun m _ g => by
            refine ConcreteCategory.hom_ext _ _ fun (p : A.obj m × S) => ?_
            have h := NatTrans.naturality_apply f g p.1
            exact Prod.ext h rfl } }
  map φ := { app := fun A => { app := fun m => ↾fun p => (p.1, φ p.2) } }

/-- A copy of a 2-uple simplicial space for each family of its objects. -/
def familyCopies (ι : Type w) : NUpleSimplicialSpace.{w} 2 ⥤ NUpleSimplicialSpace.{w} 2 where
  obj X := X ⋙ copies.obj (ι → X.Obj)
  map {X X'} f := Functor.whiskerRight f (copies.obj (ι → X.Obj)) ≫
    Functor.whiskerLeft X' (copies.map (↾fun x i => objMap f (x i)))

/-- The objects of the copies: in the copy of a family, the members of the family. -/
def allFamilies {ι : Type w} (X : NUpleSimplicialSpace.{w} 2) (p : ι × (ι → X.Obj)) :
    ((familyCopies ι).obj X).Obj :=
  (p.2 p.1, p.2)

/-- The image of a family of objects with one of its indices. -/
def imageFamily {ι : Type w} {X X' : NUpleSimplicialSpace.{w} 2} (f : X ⟶ X')
    (p : ι × (ι → X.Obj)) : ι × (ι → X'.Obj) :=
  (p.1, fun i => objMap f (p.2 i))

/-- The copies of a map send the members of a family to those of its image. -/
theorem objMap_familyCopies {ι : Type w} {X X' : NUpleSimplicialSpace.{w} 2} (f : X ⟶ X')
    (p : ι × (ι → X.Obj)) :
    objMap ((familyCopies ι).map f) (allFamilies X p) = allFamilies X' (imageFamily f p) :=
  rfl

variable (ι : Type w)

/-- The full sub-(∞,2)-categories on all families of objects, together. -/
def onFamilies : NUpleSimplicialSpace.{w} 2 ⥤ SimplicialObject (SimplicialObject SSet.{w}) where
  obj X := onObjects ((familyCopies ι).obj X) (allFamilies X)
  map f := onObjects.map ((familyCopies ι).map f) (imageFamily f) (objMap_familyCopies f)
  map_id X := onObjects.map_eq_id _ ((familyCopies ι).map_id X) rfl
  map_comp f g := (onObjects.map_comp (objMap_familyCopies f) (objMap_familyCopies g)
    (objMap_familyCopies (f ≫ g)) ((familyCopies ι).map_comp f g).symm rfl).symm

variable {ι} {X X' : NUpleSimplicialSpace.{w} 2}

/-- The copy for one family. -/
def copyAt (x : ι → X.Obj) : X ⟶ (familyCopies ι).obj X where
  app K := { app := fun m => ↾fun s => (s, x) }

/-- The constant map at an object. -/
def constAt (c : X'.Obj) : X ⟶ X' where
  app K := SSet.const ((X'.map (toZero K.unop).op).app (op ⦋0⦌) c)
  naturality K L θ := by
    rw [SSet.comp_const, SSet.const_comp, ← NatTrans.comp_app_apply, ← X'.map_comp]
    exact congrArg (fun g => SSet.const ((X'.map g).app (op ⦋0⦌) c))
      (congrArg Quiver.Hom.op (hom_zeroIndex_ext _ _))

/-- A map out of the copies, given on each. -/
def ofCopies (F : (ι → X.Obj) → (X ⟶ X')) : (familyCopies ι).obj X ⟶ X' where
  app K :=
    { app := fun m => ↾fun p => ((F p.2).app K).app m p.1
      naturality := fun m m' g => by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        exact NatTrans.naturality_apply ((F p.2).app K) g p.1 }
  naturality K L θ := by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact congrArg (fun h => (ConcreteCategory.hom (h.app m)) p.1) ((F p.2).naturality θ)

/-- The constant map at an object sends every object to it. -/
theorem objMap_constAt (c : X'.Obj) (a : X.Obj) : objMap (constAt c : X ⟶ X') a = c := by
  show X'.core.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    ((X'.map (toZero (zeroIndex 2)).op).app (op ⦋0⦌) c) = c
  rw [show toZero (zeroIndex 2) = 𝟙 _ from hom_zeroIndex_ext _ _,
    show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id, op_id,
    X'.map_id]
  exact Functor.map_id_apply X'.core (op ⦋0⦌) c

/-- The copy for a family sends its members to themselves. -/
theorem objMap_copyAt (x : ι → X.Obj) (i : ι) : objMap (copyAt x) (x i) = allFamilies X (i, x) :=
  rfl

/-- The full sub-(∞,2)-category on one family among those on all. -/
def toFamilies (X : NUpleSimplicialSpace.{w} 2) (x : ι → X.Obj) :
    onObjects X x ⟶ (onFamilies ι).obj X :=
  onObjects.map (copyAt x) (fun i => (i, x)) (objMap_copyAt x)

open Classical in
/-- The retraction to the copy for one family, which sends the others to one of its objects. -/
def ofCopyAt (x : ι → X.Obj) (i₀ : ι) : (familyCopies ι).obj X ⟶ X :=
  ofCopies fun y => if y = x then 𝟙 X else constAt (x i₀)

/-- The copy for one family is a retract. -/
theorem copyAt_ofCopyAt (x : ι → X.Obj) (i₀ : ι) : copyAt x ≫ ofCopyAt x i₀ = 𝟙 X := by
  classical
  exact Eq.trans (b := if x = x then 𝟙 X else constAt (x i₀)) rfl (if_pos rfl)

open Classical in
/-- The retraction to the copy for one family sends the members of all families to its members. -/
theorem objMap_ofCopyAt (x : ι → X.Obj) (i₀ : ι) (p : ι × (ι → X.Obj)) :
    objMap (ofCopyAt x i₀) (allFamilies X p) = x (if p.2 = x then p.1 else i₀) := by
  show objMap (if p.2 = x then 𝟙 X else constAt (x i₀)) (p.2 p.1) = _
  split_ifs with h
  · exact congrFun h p.1
  · exact objMap_constAt _ _

open Classical in
/-- The retraction to the full sub-(∞,2)-category on one family, which sends the others to one of
its objects. -/
def ofFamilies (X : NUpleSimplicialSpace.{w} 2) (x : ι → X.Obj) (i₀ : ι) :
    (onFamilies ι).obj X ⟶ onObjects X x :=
  onObjects.map (ofCopyAt x i₀) (fun p => if p.2 = x then p.1 else i₀) (objMap_ofCopyAt x i₀)

/-- The full sub-(∞,2)-category on one family is a retract. -/
theorem toFamilies_ofFamilies (x : ι → X.Obj) (i₀ : ι) :
    toFamilies X x ≫ ofFamilies X x i₀ = 𝟙 (onObjects X x) := by
  have h' : ∀ i, objMap (𝟙 X) (x i) = x (id i) := fun _ => rfl
  refine Eq.trans ?_ (onObjects.map_eq_id h' rfl rfl)
  exact onObjects.map_comp _ _ h' (copyAt_ofCopyAt x i₀) (funext fun i => if_pos rfl)

/-- The inclusions are natural. -/
theorem onObjects_map_toFamilies (f : X ⟶ X') {x : ι → X.Obj} {x' : ι → X'.Obj}
    (h : ∀ i, objMap f (x i) = x' (id i)) :
    onObjects.map f id h ≫ toFamilies X' x' = toFamilies X x ≫ (onFamilies ι).map f := by
  have e : (fun i => objMap f (x i)) = x' := funext h
  have h' : ∀ i, objMap (f ≫ copyAt x') (x i) = allFamilies X' (i, x') := fun i =>
    Prod.ext (h i) rfl
  have e₁ : copyAt x ≫ (familyCopies ι).map f = f ≫ copyAt x' := by subst e; rfl
  have e₂ : imageFamily f ∘ (fun i => (i, x)) = fun i => (i, x') := by subst e; rfl
  exact (onObjects.map_comp h (objMap_copyAt x') h' rfl rfl).trans
    (onObjects.map_comp (objMap_copyAt x) (objMap_familyCopies f) h' e₁ e₂).symm

end StandardForms.AnySize
