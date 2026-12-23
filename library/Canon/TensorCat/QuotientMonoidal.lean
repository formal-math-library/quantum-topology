import Canon.Lemmas.TensorCat.TensorIdeal
import Canon.TensorCat.LinearMonoidalCat
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# The quotient of a linear monoidal category by a tensor ideal

Let `I` be a tensor ideal of a linear monoidal category `C` over a field `k`. The quotient of
`C` by `I` is a linear monoidal category again. Its objects are the objects of `C`. Its
morphisms from `X` to `Y` are the morphisms of `C` modulo the members of the ideal: two
parallel morphisms are identified when their difference is a member. Composites, sums, scalar
multiples and tensor products of morphisms are computed on representatives, which is possible
because the ideal is stable under composition and under tensor products with arbitrary
morphisms; the tensor product of objects, the unit object, the associator and the unitors are
those of `C`. The quotient functor is the identity on objects and sends a morphism to its
class; it is additive, linear and monoidal, with identities as structure isomorphisms.

* `TensorIdeal.Quotient`: the quotient, a linear monoidal category
  (`CategoryTheory.LinearMonoidalCat`).
* `TensorIdeal.quotientMonoidalFunctor`: the quotient monoidal functor, the pair of the quotient
  functor `TensorIdeal.quotientFunctor` and its monoidal structure.

The duals and the pivotal structure of the quotient are in `Canon.TensorCat.QuotientPivotal`.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace TensorIdeal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C)

/-! ### Congruence modulo a tensor ideal -/

/-- Two parallel morphisms are congruent modulo a tensor ideal when their difference is a member
of the ideal. -/
def homRel : HomRel C :=
  fun X Y f g => f - g ∈ I.hom X Y

theorem homRel_iff {X Y : C} (f g : X ⟶ Y) : I.homRel f g ↔ f - g ∈ I.hom X Y :=
  Iff.rfl

instance congruence_homRel : Congruence I.homRel where
  equivalence :=
    { refl := fun f => by simp [homRel]
      symm := fun {f g} h => by
        have := (I.hom _ _).neg_mem h
        simpa [homRel] using this
      trans := fun {f g h} h₁ h₂ => by
        have := (I.hom _ _).add_mem h₁ h₂
        simpa [homRel] using this }
  comp_left := fun f g g' h => by
    have := I.comp_mem_left f h
    simpa [homRel, Preadditive.comp_sub] using this
  comp_right := fun g h => by
    have := I.comp_mem_right h g
    simpa [homRel, Preadditive.sub_comp] using this

theorem homRel_add ⦃X Y : C⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y) (hf : I.homRel f₁ f₂)
    (hg : I.homRel g₁ g₂) : I.homRel (f₁ + g₁) (f₂ + g₂) := by
  have := (I.hom _ _).add_mem hf hg
  have e : f₁ + g₁ - (f₂ + g₂) = f₁ - f₂ + (g₁ - g₂) := by abel
  simpa [homRel, e] using this

theorem homRel_smul (a : k) ⦃X Y : C⦄ (f₁ f₂ : X ⟶ Y) (hf : I.homRel f₁ f₂) :
    I.homRel (a • f₁) (a • f₂) := by
  have := (I.hom _ _).smul_mem a hf
  simpa [homRel, smul_sub] using this

theorem homRel_whiskerLeft (Z : C) {X Y : C} (f₁ f₂ : X ⟶ Y) (hf : I.homRel f₁ f₂) :
    I.homRel (Z ◁ f₁) (Z ◁ f₂) := by
  have := I.whiskerLeft_mem Z hf
  have e : Z ◁ (f₁ - f₂) = Z ◁ f₁ - Z ◁ f₂ := (tensorLeft Z).map_sub
  simpa [homRel, e] using this

theorem homRel_whiskerRight {X Y : C} (f₁ f₂ : X ⟶ Y) (hf : I.homRel f₁ f₂) (Z : C) :
    I.homRel (f₁ ▷ Z) (f₂ ▷ Z) := by
  have := I.whiskerRight_mem hf Z
  have e : (f₁ - f₂) ▷ Z = f₁ ▷ Z - f₂ ▷ Z := (tensorRight Z).map_sub
  simpa [homRel, e] using this

/-! ### The structure of Mathlib's quotient category -/

/-- The functor from a linear monoidal category to Mathlib's quotient category for the
congruence modulo a tensor ideal: the identity on objects, and on morphisms the passage to
classes modulo the ideal. -/
abbrev proj : C ⥤ CategoryTheory.Quotient I.homRel :=
  CategoryTheory.Quotient.functor I.homRel

/-- Sums of classes of morphisms modulo a tensor ideal, computed on representatives. -/
instance quotientPreadditive : Preadditive (CategoryTheory.Quotient I.homRel) :=
  CategoryTheory.Quotient.preadditive I.homRel I.homRel_add

instance proj_additive : I.proj.Additive :=
  CategoryTheory.Quotient.functor_additive I.homRel I.homRel_add

/-- Scalar multiples of classes of morphisms modulo a tensor ideal, computed on
representatives. -/
instance quotientLinear : Linear k (CategoryTheory.Quotient I.homRel) :=
  CategoryTheory.Quotient.linear k I.homRel I.homRel_smul

instance proj_linear : I.proj.Linear k :=
  CategoryTheory.Quotient.linear_functor k I.homRel I.homRel_smul

theorem proj_whiskerLeft_eq (Z : C) {X Y : C} {f g : X ⟶ Y}
    (h : HomRel.CompClosure I.homRel f g) : I.proj.map (Z ◁ f) = I.proj.map (Z ◁ g) := by
  rw [HomRel.compClosure_iff_self] at h
  exact (CategoryTheory.Quotient.functor_map_eq_iff I.homRel _ _).2 (I.homRel_whiskerLeft Z _ _ h)

theorem proj_whiskerRight_eq {X Y : C} {f g : X ⟶ Y}
    (h : HomRel.CompClosure I.homRel f g) (Z : C) : I.proj.map (f ▷ Z) = I.proj.map (g ▷ Z) := by
  rw [HomRel.compClosure_iff_self] at h
  exact (CategoryTheory.Quotient.functor_map_eq_iff I.homRel _ _).2 (I.homRel_whiskerRight _ _ h Z)

/-- The monoidal structure of Mathlib's quotient category for the congruence modulo a tensor
ideal: the tensor product of objects, the unit object, the associator and the unitors are those
of the original category, and morphisms are tensored through their representatives. -/
instance quotientMonoidal : MonoidalCategory (CategoryTheory.Quotient I.homRel) where
  tensorObj X Y := I.proj.obj (X.as ⊗ Y.as)
  whiskerLeft X _ _ f :=
    Quot.liftOn f (fun f' => I.proj.map (X.as ◁ f'))
      (fun _ _ h => I.proj_whiskerLeft_eq X.as h)
  whiskerRight f Y :=
    Quot.liftOn f (fun f' => I.proj.map (f' ▷ Y.as))
      (fun _ _ h => I.proj_whiskerRight_eq h Y.as)
  tensorUnit := I.proj.obj (𝟙_ C)
  associator X Y Z := I.proj.mapIso (α_ X.as Y.as Z.as)
  leftUnitor X := I.proj.mapIso (λ_ X.as)
  rightUnitor X := I.proj.mapIso (ρ_ X.as)
  tensorHom_def := fun _ _ => rfl
  id_tensorHom_id := fun X Y => by
    change I.proj.map (𝟙 X.as ▷ Y.as) ≫ I.proj.map (X.as ◁ 𝟙 Y.as) = _
    simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Functor.map_id, Category.comp_id]
  tensorHom_comp_tensorHom := by
    rintro ⟨X₁⟩ ⟨Y₁⟩ ⟨Z₁⟩ ⟨X₂⟩ ⟨Y₂⟩ ⟨Z₂⟩ ⟨f₁⟩ ⟨f₂⟩ ⟨g₁⟩ ⟨g₂⟩
    change (I.proj.map (f₁ ▷ X₂) ≫ I.proj.map (Y₁ ◁ f₂)) ≫
      (I.proj.map (g₁ ▷ Y₂) ≫ I.proj.map (Z₁ ◁ g₂)) =
      I.proj.map ((f₁ ≫ g₁) ▷ X₂) ≫ I.proj.map (Z₁ ◁ (f₂ ≫ g₂))
    simp only [← Functor.map_comp]
    exact congrArg I.proj.map (by
      simp only [← tensorHom_def, tensorHom_comp_tensorHom])
  whiskerLeft_id := fun X Y => by
    change I.proj.map (X.as ◁ 𝟙 Y.as) = _
    simp only [MonoidalCategory.whiskerLeft_id, Functor.map_id]
  id_whiskerRight := fun X Y => by
    change I.proj.map (𝟙 X.as ▷ Y.as) = _
    simp only [id_whiskerRight, Functor.map_id]
  associator_naturality := by
    rintro ⟨X₁⟩ ⟨X₂⟩ ⟨X₃⟩ ⟨Y₁⟩ ⟨Y₂⟩ ⟨Y₃⟩ ⟨f₁⟩ ⟨f₂⟩ ⟨f₃⟩
    change (I.proj.map ((f₁ ▷ X₂ ≫ Y₁ ◁ f₂) ▷ X₃) ≫
      I.proj.map ((Y₁ ⊗ Y₂) ◁ f₃)) ≫ I.proj.map (α_ Y₁ Y₂ Y₃).hom =
      I.proj.map (α_ X₁ X₂ X₃).hom ≫ (I.proj.map (f₁ ▷ (X₂ ⊗ X₃)) ≫
        I.proj.map (Y₁ ◁ (f₂ ▷ X₃ ≫ Y₂ ◁ f₃)))
    simp only [← Functor.map_comp]
    exact congrArg I.proj.map (by
      simp only [← tensorHom_def]; exact associator_naturality f₁ f₂ f₃)
  leftUnitor_naturality := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩
    change I.proj.map (𝟙_ C ◁ f) ≫ I.proj.map (λ_ Y).hom =
      I.proj.map (λ_ X).hom ≫ I.proj.map f
    simp only [← Functor.map_comp]
    exact congrArg I.proj.map (leftUnitor_naturality f)
  rightUnitor_naturality := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩
    change I.proj.map (f ▷ 𝟙_ C) ≫ I.proj.map (ρ_ Y).hom =
      I.proj.map (ρ_ X).hom ≫ I.proj.map f
    simp only [← Functor.map_comp]
    exact congrArg I.proj.map (rightUnitor_naturality f)
  pentagon := by
    rintro ⟨W⟩ ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    change I.proj.map ((α_ W X Y).hom ▷ Z) ≫
      I.proj.map (α_ W (X ⊗ Y) Z).hom ≫ I.proj.map (W ◁ (α_ X Y Z).hom) =
      I.proj.map (α_ (W ⊗ X) Y Z).hom ≫ I.proj.map (α_ W X (Y ⊗ Z)).hom
    simp only [← Functor.map_comp]
    exact congrArg I.proj.map (pentagon W X Y Z)
  triangle := by
    rintro ⟨X⟩ ⟨Y⟩
    change I.proj.map (α_ X (𝟙_ C) Y).hom ≫ I.proj.map (X ◁ (λ_ Y).hom) =
      I.proj.map ((ρ_ X).hom ▷ Y)
    simp only [← Functor.map_comp]
    exact congrArg I.proj.map (triangle X Y)

/-- The monoidal structure of the functor to the quotient category: its structure isomorphisms
are identities. -/
instance projMonoidal : I.proj.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X' =>
        (Category.comp_id (I.proj.map (f ▷ X'))).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun X' f =>
        (Category.comp_id (I.proj.map (X' ◁ f))).trans (Category.id_comp _).symm
      associativity := fun X Y Z => by
        change I.proj.map (𝟙 (X ⊗ Y) ▷ Z) ≫ I.proj.map (𝟙 ((X ⊗ Y) ⊗ Z)) ≫
          I.proj.map (α_ X Y Z).hom = I.proj.map (α_ X Y Z).hom ≫
          I.proj.map (X ◁ 𝟙 (Y ⊗ Z)) ≫ I.proj.map (𝟙 (X ⊗ (Y ⊗ Z)))
        simp
      left_unitality := fun X => by
        change I.proj.map (λ_ X).hom = I.proj.map (𝟙 (𝟙_ C) ▷ X) ≫
          I.proj.map (𝟙 (𝟙_ C ⊗ X)) ≫ I.proj.map (λ_ X).hom
        simp
      right_unitality := fun X => by
        change I.proj.map (ρ_ X).hom = I.proj.map (X ◁ 𝟙 (𝟙_ C)) ≫
          I.proj.map (𝟙 (X ⊗ 𝟙_ C)) ≫ I.proj.map (ρ_ X).hom
        simp }

theorem quotient_whiskerLeft_zero (X Y Z : C) :
    I.proj.obj X ◁ (0 : I.proj.obj Y ⟶ I.proj.obj Z) = 0 := by
  change I.proj.map (X ◁ (0 : Y ⟶ Z)) = I.proj.map 0
  rw [MonoidalPreadditive.whiskerLeft_zero]

theorem quotient_zero_whiskerRight (X Y Z : C) :
    (0 : I.proj.obj Y ⟶ I.proj.obj Z) ▷ I.proj.obj X = 0 := by
  change I.proj.map ((0 : Y ⟶ Z) ▷ X) = I.proj.map 0
  rw [MonoidalPreadditive.zero_whiskerRight]

theorem quotient_whiskerLeft_add (X : C) {Y Z : C} (f g : Y ⟶ Z) :
    I.proj.obj X ◁ (I.proj.map f + I.proj.map g) =
      I.proj.obj X ◁ I.proj.map f + I.proj.obj X ◁ I.proj.map g := by
  change I.proj.map (X ◁ (f + g)) = I.proj.map (X ◁ f + X ◁ g)
  rw [MonoidalPreadditive.whiskerLeft_add]

theorem quotient_add_whiskerRight {Y Z : C} (f g : Y ⟶ Z) (X : C) :
    (I.proj.map f + I.proj.map g) ▷ I.proj.obj X =
      I.proj.map f ▷ I.proj.obj X + I.proj.map g ▷ I.proj.obj X := by
  change I.proj.map ((f + g) ▷ X) = I.proj.map (f ▷ X + g ▷ X)
  rw [MonoidalPreadditive.add_whiskerRight]

theorem quotient_whiskerLeft_smul (X : C) {Y Z : C} (a : k) (f : Y ⟶ Z) :
    I.proj.obj X ◁ (a • I.proj.map f) = a • (I.proj.obj X ◁ I.proj.map f) := by
  change I.proj.map (X ◁ (a • f)) = I.proj.map (a • (X ◁ f))
  rw [MonoidalLinear.whiskerLeft_smul]

theorem quotient_smul_whiskerRight {Y Z : C} (a : k) (f : Y ⟶ Z) (X : C) :
    (a • I.proj.map f) ▷ I.proj.obj X = a • (I.proj.map f ▷ I.proj.obj X) := by
  change I.proj.map ((a • f) ▷ X) = I.proj.map (a • (f ▷ X))
  rw [MonoidalLinear.smul_whiskerRight]

instance quotientMonoidalPreadditive :
    MonoidalPreadditive (CategoryTheory.Quotient I.homRel) where
  whiskerLeft_zero := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    exact I.quotient_whiskerLeft_zero X Y Z
  zero_whiskerRight := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    exact I.quotient_zero_whiskerRight X Y Z
  whiskerLeft_add := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩ ⟨f⟩ ⟨g⟩
    exact I.quotient_whiskerLeft_add X f g
  add_whiskerRight := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩ ⟨f⟩ ⟨g⟩
    exact I.quotient_add_whiskerRight f g X

instance quotientMonoidalLinear : MonoidalLinear k (CategoryTheory.Quotient I.homRel) where
  whiskerLeft_smul := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩ a ⟨f⟩
    exact I.quotient_whiskerLeft_smul X a f
  smul_whiskerRight := by
    rintro a ⟨Y⟩ ⟨Z⟩ ⟨f⟩ ⟨X⟩
    exact I.quotient_smul_whiskerRight a f X

/-! ### The quotient -/

/-- The quotient of a linear monoidal category `C` over a field `k` by a tensor ideal `I`, a
linear monoidal category over `k` again. Its objects are the objects of `C`. Its morphisms from
`X` to `Y` are the morphisms of `C` from `X` to `Y` modulo the members of the ideal: two
parallel morphisms are identified when their difference is a member. Composites, sums, scalar
multiples and tensor products of morphisms are computed on representatives; the tensor product
of objects, the unit object, the associator and the unitors are those of `C`.

See more: etingof-ostrik-semisimplification p.3 -/
def Quotient : LinearMonoidalCat.{w, v, u} k where
  carrier := CategoryTheory.Quotient I.homRel
  category := CategoryTheory.Quotient.category I.homRel
  preadditive := I.quotientPreadditive
  linear := I.quotientLinear
  monoidalCategory := I.quotientMonoidal
  monoidalPreadditiveB := I.quotientMonoidalPreadditive
  monoidalLinear := I.quotientMonoidalLinear

/-- The category structure of the quotient by a tensor ideal. -/
abbrev Quotient.category : Category.{v} I.Quotient :=
  inferInstance

/-- The additive structure of the quotient by a tensor ideal. -/
abbrev Quotient.preadditive : Preadditive I.Quotient :=
  inferInstance

/-- The linear structure of the quotient by a tensor ideal. -/
abbrev Quotient.linear : Linear k I.Quotient :=
  inferInstance

/-- The monoidal structure of the quotient by a tensor ideal. -/
abbrev Quotient.monoidalCategory : MonoidalCategory I.Quotient :=
  inferInstance

theorem Quotient.monoidalPreadditiveB : MonoidalPreadditive I.Quotient :=
  inferInstance

theorem Quotient.monoidalLinear : MonoidalLinear k I.Quotient :=
  inferInstance

/-- The quotient monoidal functor from a linear monoidal category to its quotient by a tensor
ideal: the functor that is the identity on objects and on morphisms the passage to classes
modulo the ideal, together with its monoidal structure, which sends tensor products, the unit
object, associators and unitors to those of the quotient and whose structure isomorphisms are
identities.

See more: etingof-ostrik-semisimplification p.3 -/
@[reducible]
def quotientMonoidalFunctor : (F : C ⥤ I.Quotient) × F.Monoidal :=
  ⟨I.proj, I.projMonoidal⟩

/-- The quotient functor, the functor of the quotient monoidal functor: the identity on
objects, and on morphisms the passage to classes modulo the ideal. -/
abbrev quotientFunctor : C ⥤ I.Quotient :=
  I.proj

instance quotientFunctor_monoidal : I.quotientFunctor.Monoidal :=
  I.projMonoidal

instance quotientFunctor_additive : I.quotientFunctor.Additive :=
  I.proj_additive

instance quotientFunctor_linear : I.quotientFunctor.Linear k :=
  I.proj_linear

theorem quotientFunctor_obj_as (X : C) : (I.quotientFunctor.obj X).as = X :=
  rfl

theorem quotientFunctor_obj_surjective : Function.Surjective I.quotientFunctor.obj :=
  fun X => ⟨X.as, rfl⟩

theorem quotientFunctor_map_surjective (X Y : C) :
    Function.Surjective (I.quotientFunctor.map : (X ⟶ Y) → _) :=
  I.proj.map_surjective

/-- The quotient functor identifies two morphisms exactly when their difference is a member of
the ideal. -/
theorem quotientFunctor_map_eq_iff {X Y : C} (f g : X ⟶ Y) :
    I.quotientFunctor.map f = I.quotientFunctor.map g ↔ f - g ∈ I.hom X Y :=
  CategoryTheory.Quotient.functor_map_eq_iff I.homRel f g

theorem quotientFunctor_map_eq_zero_iff {X Y : C} (f : X ⟶ Y) :
    I.quotientFunctor.map f = 0 ↔ f ∈ I.hom X Y := by
  rw [← I.quotientFunctor.map_zero, quotientFunctor_map_eq_iff, sub_zero]

theorem quotientFunctor_obj_tensor (X Y : C) :
    I.quotientFunctor.obj (X ⊗ Y) = I.quotientFunctor.obj X ⊗ I.quotientFunctor.obj Y := rfl

theorem quotientFunctor_map_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) :
    I.quotientFunctor.map (X ◁ f) = I.quotientFunctor.obj X ◁ I.quotientFunctor.map f := rfl

theorem quotientFunctor_map_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) :
    I.quotientFunctor.map (f ▷ Z) = I.quotientFunctor.map f ▷ I.quotientFunctor.obj Z := rfl

theorem quotientFunctor_map_tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    I.quotientFunctor.map (f ⊗ₘ g) = I.quotientFunctor.map f ⊗ₘ I.quotientFunctor.map g := by
  rw [tensorHom_def, Functor.map_comp, tensorHom_def]
  rfl

theorem quotientFunctor_map_associator_hom (X Y Z : C) :
    I.quotientFunctor.map (α_ X Y Z).hom =
      (α_ (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y) (I.quotientFunctor.obj Z)).hom := rfl

theorem quotientFunctor_map_associator_inv (X Y Z : C) :
    I.quotientFunctor.map (α_ X Y Z).inv =
      (α_ (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y) (I.quotientFunctor.obj Z)).inv := rfl

theorem quotientFunctor_map_leftUnitor_hom (X : C) :
    I.quotientFunctor.map (λ_ X).hom = (λ_ (I.quotientFunctor.obj X)).hom := rfl

theorem quotientFunctor_map_leftUnitor_inv (X : C) :
    I.quotientFunctor.map (λ_ X).inv = (λ_ (I.quotientFunctor.obj X)).inv := rfl

theorem quotientFunctor_map_rightUnitor_hom (X : C) :
    I.quotientFunctor.map (ρ_ X).hom = (ρ_ (I.quotientFunctor.obj X)).hom := rfl

theorem quotientFunctor_map_rightUnitor_inv (X : C) :
    I.quotientFunctor.map (ρ_ X).inv = (ρ_ (I.quotientFunctor.obj X)).inv := rfl

end TensorIdeal

end CategoryTheory
