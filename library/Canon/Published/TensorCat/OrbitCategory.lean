/-
The orbit category of a category with a group action.
-/
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Orbit categories

Let a group `A` act on a preadditive category `C` by additive functors `X ↦ X⟦a⟧`, that is, let `C`
have a shift by `A`. The orbit category has the objects of `C`, and a morphism from `X` to `Y` in it
is a finite sum of morphisms `X ⟶ Y⟦a⟧` of `C`, for `a : A`. The objects `X` and `X⟦a⟧` become
isomorphic in it.

An object `Z` of a tensor category with `Z ⊗ Z ≅ 𝟙` gives an action of the group with two elements
by `X ↦ X ⊗ Z`; then a morphism from `X` to `Y` is a pair of morphisms `X ⟶ Y` and `X ⟶ Y ⊗ Z`.

## Main definitions

* `Published.TensorCat.OrbitHom A X Y`: the morphisms from `X` to `Y` in the orbit category.
* `Published.TensorCat.OrbitCategory C A`: the orbit category, with its category structure
  `Published.TensorCat.OrbitCategory.category`.
* `Published.TensorCat.OrbitCategory.functor C A`: the canonical functor from `C`.
* `Published.TensorCat.OrbitCategory.shiftIso X a`: the isomorphism of `X⟦a⟧` and `X`.
-/

noncomputable section

namespace Published.TensorCat

open CategoryTheory DirectSum

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {A : Type w} [AddGroup A] [HasShift C A]

variable (A) in
/-- The morphisms from `X` to `Y` in the orbit category of `C` by the group `A`: the families,
indexed by `a : A`, of morphisms `X ⟶ Y⟦a⟧` of `C` of which only finitely many are not zero.

See more: standard textbooks -/
abbrev OrbitHom (X Y : C) : Type (max w v) :=
  ⨁ a : A, ShiftedHom X Y a

namespace OrbitHom

open scoped Classical in
/-- The morphism of the orbit category given by a single morphism `X ⟶ Y⟦a⟧` of `C`. -/
def of {X Y : C} (a : A) : ShiftedHom X Y a →+ OrbitHom A X Y :=
  DirectSum.of (fun a : A => ShiftedHom X Y a) a

variable [∀ a : A, (shiftFunctor C a).Additive] {W X Y Z : C}

open scoped Classical in
/-- The composition of the orbit category as a biadditive map: the composite of `f : X ⟶ Y⟦a⟧` and
`g : Y ⟶ Z⟦b⟧` is `X ⟶ Y⟦a⟧ ⟶ Z⟦b⟧⟦a⟧ ≅ Z⟦b + a⟧`. -/
def comp : OrbitHom A X Y →+ OrbitHom A Y Z →+ OrbitHom A X Z :=
  DirectSum.toAddMonoid fun a => AddMonoidHom.flip <| DirectSum.toAddMonoid fun b =>
    AddMonoidHom.mk' (fun g => AddMonoidHom.mk' (fun f => of (b + a) (f.comp g rfl))
      fun f f' => by rw [ShiftedHom.add_comp, map_add])
      fun g g' => by ext f; simp [ShiftedHom.comp_add]

theorem comp_of_of {a b c : A} (f : ShiftedHom X Y a) (g : ShiftedHom Y Z b) (h : b + a = c) :
    comp (of a f) (of b g) = of c (f.comp g h) := by
  subst h
  simp [comp, of]

theorem id_comp (f : OrbitHom A X Y) : comp (of 0 (ShiftedHom.mk₀ 0 rfl (𝟙 X))) f = f := by
  classical
  induction f using DirectSum.induction_on with
  | zero => exact map_zero _
  | add f g hf hg => rw [map_add, hf, hg]
  | of a f => exact (comp_of_of _ f (add_zero a)).trans (by simp [of])

theorem comp_id (f : OrbitHom A X Y) : comp f (of 0 (ShiftedHom.mk₀ 0 rfl (𝟙 Y))) = f := by
  classical
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f g hf hg => rw [map_add, AddMonoidHom.add_apply, hf, hg]
  | of a f => exact (comp_of_of f _ (zero_add a)).trans (by simp [of])

theorem assoc (f : OrbitHom A W X) (g : OrbitHom A X Y) (h : OrbitHom A Y Z) :
    comp (comp f g) h = comp f (comp g h) := by
  classical
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, AddMonoidHom.add_apply, hf, hf']
  | of a f =>
    induction g using DirectSum.induction_on with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, AddMonoidHom.add_apply, hg, hg']
    | of b g =>
      induction h using DirectSum.induction_on with
      | zero => simp
      | add h h' hh hh' => simp only [map_add, hh, hh']
      | of c h =>
        change comp (comp (of a f) (of b g)) (of c h) = comp (of a f) (comp (of b g) (of c h))
        rw [comp_of_of f g rfl, comp_of_of g h rfl, comp_of_of f _ rfl,
          comp_of_of _ h (add_assoc c b a).symm, ShiftedHom.comp_assoc f g h rfl rfl rfl]

end OrbitHom

/-- The objects of the orbit category of `C` by the group `A`: they are the objects of `C`. -/
def OrbitCategory (C : Type u) (_A : Type w) : Type u := C

namespace OrbitCategory

variable [∀ a : A, (shiftFunctor C a).Additive]

/-- The orbit category of a preadditive category `C` by a group `A` that acts on it by additive
functors `X ↦ X⟦a⟧`. Its objects are those of `C`, and the group of morphisms from `X` to `Y` is the
direct sum over `a : A` of the groups of morphisms `X ⟶ Y⟦a⟧` of `C`. The composite of
`f : X ⟶ Y⟦a⟧` and `g : Y ⟶ Z⟦b⟧` is the morphism `X ⟶ Y⟦a⟧ ⟶ Z⟦b⟧⟦a⟧ ≅ Z⟦b + a⟧`, and the identity
of `X` is the isomorphism `X ≅ X⟦0⟧`.

See more: standard textbooks -/
instance category : Category.{max w v} (OrbitCategory C A) where
  Hom (X Y : C) := OrbitHom A X Y
  id (X : C) := OrbitHom.of 0 (ShiftedHom.mk₀ 0 rfl (𝟙 X))
  comp f g := OrbitHom.comp f g
  id_comp := OrbitHom.id_comp
  comp_id := OrbitHom.comp_id
  assoc := OrbitHom.assoc

/-- The orbit category is preadditive: families of morphisms are added termwise. -/
instance preadditive : Preadditive (OrbitCategory C A) where
  homGroup (X Y : C) := inferInstanceAs (AddCommGroup (OrbitHom A X Y))
  add_comp (X Y Z : C) f f' g :=
    DFunLike.congr_fun ((OrbitHom.comp (A := A) (X := X) (Y := Y) (Z := Z)).map_add f f') g
  comp_add (X Y Z : C) f g g' :=
    (OrbitHom.comp (A := A) (X := X) (Y := Y) (Z := Z) f).map_add g g'

variable (C A) in
/-- The canonical functor from `C` to its orbit category. It does not change the objects, and it
sends a morphism `X ⟶ Y` to the family of morphisms `X ⟶ Y⟦a⟧` that is `X ⟶ Y ≅ Y⟦0⟧` for `a = 0`
and zero for all other `a`.

See more: standard textbooks -/
def functor : C ⥤ OrbitCategory C A where
  obj X := X
  map f := OrbitHom.of 0 (ShiftedHom.mk₀ 0 rfl f)
  map_id _ := rfl
  map_comp f g := ((OrbitHom.comp_of_of _ _ (add_zero 0)).trans
    (congrArg (OrbitHom.of 0) (ShiftedHom.mk₀_comp_mk₀ f g (add_zero 0) rfl rfl))).symm

/-- In the orbit category an object is isomorphic to its shifts: the isomorphism from `X⟦a⟧` to `X`
is given by the identity of `X⟦a⟧`.

See more: standard notion (B. Keller, On triangulated orbit categories) -/
def shiftIso (X : C) (a : A) : (functor C A).obj (X⟦a⟧) ≅ (functor C A).obj X where
  hom := OrbitHom.of (X := X⟦a⟧) (Y := X) a (𝟙 (X⟦a⟧))
  inv := OrbitHom.of (X := X) (Y := X⟦a⟧) (-a)
    ((shiftFunctorCompIsoId C a (-a) (add_neg_cancel a)).inv.app X)
  hom_inv_id := by
    refine (OrbitHom.comp_of_of (X := X⟦a⟧) (Y := X) (Z := X⟦a⟧) _ _ (neg_add_cancel a)).trans
      (congrArg (OrbitHom.of 0) ?_)
    rw [ShiftedHom.comp, shift_shiftFunctorCompIsoId_add_neg_cancel_inv_app]
    simp [shiftFunctorCompIsoId, ShiftedHom.mk₀, shiftFunctorZero']
    exact (Category.id_comp _).symm
  inv_hom_id := by
    refine (OrbitHom.comp_of_of (X := X) (Y := X⟦a⟧) (Z := X) _ _ (add_neg_cancel a)).trans
      (congrArg (OrbitHom.of 0) ?_)
    simp [ShiftedHom.comp, shiftFunctorCompIsoId, ShiftedHom.mk₀, shiftFunctorZero']
    exact (Category.id_comp _).symm

end OrbitCategory

end Published.TensorCat
