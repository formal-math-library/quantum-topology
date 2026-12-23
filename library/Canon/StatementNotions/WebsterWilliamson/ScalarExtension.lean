import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Extension of scalars for linear categories

A category that is linear over a ring `R` becomes linear over an `R`-algebra `A`, if the linear
combinations of its maps with coefficients in `A` are added.

## Main definitions

* `WebsterWilliamson.ScalarExtension R A C`: the extension of scalars of `C` to `A`.
* `WebsterWilliamson.ScalarExtension.of R A C`: the functor from `C`.
* `WebsterWilliamson.ScalarExtension.lift F`: the extension of a functor `F` to an `A`-linear
  category.
-/

open CategoryTheory TensorProduct

noncomputable section

universe u₁ u₂ v u v' u'

namespace WebsterWilliamson

/-- The extension of scalars of an `R`-linear category `C` to an `R`-algebra `A`. It has the objects
of `C`. -/
@[nolint unusedArguments]
def ScalarExtension (_ : Type u₁) (_ : Type u₂) (C : Type u) : Type u := C

namespace ScalarExtension

variable {R : Type u₁} {A : Type u₂} {C : Type u}

/-- The object of `C`. -/
@[implicit_reducible]
def obj (X : ScalarExtension R A C) : C := X

variable [CommRing R] [CommRing A] [Algebra R A] [Category.{v} C] [Preadditive C] [Linear R C]

theorem map₂_id_comp {X Y : C} (f : A ⊗[R] (X ⟶ Y)) :
    map₂ (LinearMap.mul R A) (Linear.comp X X Y) (1 ⊗ₜ 𝟙 X) f = f := by
  induction f using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul a f => simp
  | add f g hf hg => rw [map_add, hf, hg]

theorem map₂_comp_id {X Y : C} (f : A ⊗[R] (X ⟶ Y)) :
    map₂ (LinearMap.mul R A) (Linear.comp X Y Y) f (1 ⊗ₜ 𝟙 Y) = f := by
  induction f using TensorProduct.induction_on with
  | zero => exact LinearMap.map_zero₂ _ _
  | tmul a f => simp
  | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg]

theorem map₂_assoc {W X Y Z : C} (f : A ⊗[R] (W ⟶ X)) (g : A ⊗[R] (X ⟶ Y)) (h : A ⊗[R] (Y ⟶ Z)) :
    map₂ (LinearMap.mul R A) (Linear.comp W Y Z)
        (map₂ (LinearMap.mul R A) (Linear.comp W X Y) f g) h =
      map₂ (LinearMap.mul R A) (Linear.comp W X Z) f
        (map₂ (LinearMap.mul R A) (Linear.comp X Y Z) g h) := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | tmul a f =>
    induction g using TensorProduct.induction_on with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
    | tmul b g =>
      induction h using TensorProduct.induction_on with
      | zero => simp
      | add h h' hh hh' => simp only [map_add, hh, hh']
      | tmul c h => simp [mul_assoc]

/-- The maps of the extension of scalars are the elements of `A ⊗ Hom(X, Y)`, with the composition
`(a ⊗ f) ≫ (b ⊗ g) = ab ⊗ (f ≫ g)`. -/
instance : Category.{max u₂ v} (ScalarExtension R A C) where
  Hom X Y := A ⊗[R] (X.obj ⟶ Y.obj)
  id X := 1 ⊗ₜ 𝟙 X.obj
  comp f g := map₂ (.mul R A) (Linear.comp _ _ _) f g
  id_comp := map₂_id_comp
  comp_id := map₂_comp_id
  assoc := map₂_assoc

instance : Preadditive (ScalarExtension R A C) where
  homGroup _ _ := TensorProduct.addCommGroup
  add_comp _ _ _ := (map₂ (.mul R A) (Linear.comp _ _ _)).map_add₂
  comp_add _ _ _ f := map_add (map₂ (.mul R A) (Linear.comp _ _ _) f)

/-- The map `a ⊗ f` of the extension of scalars. -/
def homMk {X Y : ScalarExtension R A C} (a : A) (f : X.obj ⟶ Y.obj) : X ⟶ Y := a ⊗ₜ f

@[simp]
theorem homMk_comp_homMk {X Y Z : ScalarExtension R A C} (a b : A) (f : X.obj ⟶ Y.obj)
    (g : Y.obj ⟶ Z.obj) : homMk a f ≫ homMk b g = homMk (a * b) (f ≫ g) := rfl

theorem hom_induction {X Y : ScalarExtension R A C} {P : (X ⟶ Y) → Prop} (f : X ⟶ Y)
    (homMk : ∀ a f, P (homMk a f)) (add : ∀ f g, P f → P g → P (f + g)) : P f :=
  TensorProduct.induction_on f
    ((TensorProduct.zero_tmul (R := R) A (0 : X.obj ⟶ Y.obj)) ▸ homMk 0 0) homMk add

instance (X Y : ScalarExtension R A C) : Module A (X ⟶ Y) := TensorProduct.leftModule

instance : Linear A (ScalarExtension R A C) where
  smul_comp _ _ _ r f g := by
    induction f using hom_induction with
    | add f f' hf hf' =>
      rw [smul_add, Preadditive.add_comp, hf, hf', Preadditive.add_comp, smul_add]
    | homMk a f =>
      induction g using hom_induction with
      | add g g' hg hg' => rw [Preadditive.comp_add, hg, hg', Preadditive.comp_add, smul_add]
      | homMk b g => exact congrArg (homMk · (f ≫ g)) (mul_assoc r a b)
  comp_smul _ _ _ f r g := by
    induction f using hom_induction with
    | add f f' hf hf' => rw [Preadditive.add_comp, hf, hf', Preadditive.add_comp, smul_add]
    | homMk a f =>
      induction g using hom_induction with
      | add g g' hg hg' =>
        rw [smul_add, Preadditive.comp_add, hg, hg', Preadditive.comp_add, smul_add]
      | homMk b g => exact congrArg (homMk · (f ≫ g)) (mul_left_comm a r b)

theorem smul_homMk {X Y : ScalarExtension R A C} (a b : A) (f : X.obj ⟶ Y.obj) :
    a • homMk b f = homMk (a * b) f := rfl

variable (R A C) in
/-- The functor from a linear category to its extension of scalars, `f ↦ 1 ⊗ f`. -/
@[implicit_reducible]
def of : C ⥤ ScalarExtension R A C where
  obj X := X
  map f := (1 : A) ⊗ₜ f
  map_comp f g := congrArg (homMk · (f ≫ g)) (mul_one (1 : A)).symm

instance : (of R A C).Additive where
  map_add := TensorProduct.tmul_add _ _ _

theorem of_map_smul {X Y : C} (r : R) (f : X ⟶ Y) :
    (of R A C).map (r • f) = algebraMap R A r • (of R A C).map f :=
  (TensorProduct.smul_tmul r (1 : A) f).symm.trans
    (congrArg (homMk · f) ((Algebra.smul_def r 1).trans rfl))

section

variable {D : Type u'} [Category.{v'} D] [Preadditive D]

section

variable [Linear A D] (F : C ⥤ D)
  (hF : ∀ ⦃X Y : C⦄ (r : R) (f : X ⟶ Y), F.map (r • f) = algebraMap R A r • F.map f)

include hF in
theorem smul_smul_map {X Y : C} (r : R) (a : A) (f : X ⟶ Y) :
    (r • a) • F.map f = a • F.map (r • f) := by
  rw [hF, smul_smul, Algebra.smul_def, mul_comm]

variable [F.Additive]

/-- The extension of an `R`-linear functor `F` to an `A`-linear category, `a ⊗ f ↦ a • F.map f`. -/
@[implicit_reducible]
def lift : ScalarExtension R A C ⥤ D where
  obj X := F.obj X.obj
  map {X Y} := TensorProduct.liftAddHom
    ((smulAddHom A (F.obj X.obj ⟶ F.obj Y.obj)).compl₂ F.mapAddHom) (smul_smul_map F hF)
  map_id X := (one_smul A (F.map (𝟙 X.obj))).trans (F.map_id X.obj)
  map_comp f g := by
    induction f using hom_induction with
    | add f f' hf hf' => rw [Preadditive.add_comp, map_add, map_add, hf, hf', Preadditive.add_comp]
    | homMk a f =>
      induction g using hom_induction with
      | add g g' hg hg' =>
        rw [Preadditive.comp_add, map_add, map_add, hg, hg', Preadditive.comp_add]
      | homMk b g =>
        change (a * b) • F.map (f ≫ g) = (a • F.map f) ≫ (b • F.map g)
        rw [F.map_comp, Linear.smul_comp, Linear.comp_smul, mul_smul]

end

variable [Linear R D] (F : C ⥤ D) [F.Additive] [F.Linear R]

theorem lTensor_map₂_comp {X Y Z : C} (f : A ⊗[R] (X ⟶ Y)) (g : A ⊗[R] (Y ⟶ Z)) :
    (F.mapLinearMap R).lTensor A (map₂ (.mul R A) (Linear.comp X Y Z) f g) =
      map₂ (.mul R A) (Linear.comp _ _ _) ((F.mapLinearMap R).lTensor A f)
        ((F.mapLinearMap R).lTensor A g) := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | tmul a f =>
    induction g using TensorProduct.induction_on with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, hg, hg']
    | tmul b g => exact congrArg ((a * b) ⊗ₜ ·) (F.map_comp f g)

variable (R A) in
/-- The extension of an `R`-linear functor, `a ⊗ f ↦ a ⊗ F.map f`. -/
@[implicit_reducible]
def map : ScalarExtension R A C ⥤ ScalarExtension R A D where
  obj X := (of R A D).obj (F.obj X.obj)
  map f := (F.mapLinearMap R).lTensor A f
  map_id X := congrArg ((1 : A) ⊗ₜ ·) (F.map_id X.obj)
  map_comp := lTensor_map₂_comp F

end

end ScalarExtension

end WebsterWilliamson
