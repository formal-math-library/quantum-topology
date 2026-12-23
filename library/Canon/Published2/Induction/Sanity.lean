/-
Tests for the induction functor to the equivariant objects.
-/
import Canon.Lemmas.TensorCat.EquivariantObject
import Canon.Published2.Induction
import Canon.TensorCat.CategoryGroupAction.Examples
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for `Published2.Induction`

* Induction is left adjoint and right adjoint to the forgetful functor.
* For an equivariant object, the composite of the two adjunctions through its induced object is the
  multiplication by the order of the group.
* For the trivial action the group permutes the copies of an object by left translations, and not
  by the identity.
-/

namespace Published2.InductionSanity

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v u

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [Preadditive C]
  [HasFiniteBiproducts C] (T : CategoryGroupAction G C)

section Left

/-- The morphism from the induced object that extends a morphism to an equivariant object. -/
theorem structureIso_desc {X : C} (Y : EquivariantObject T) (f : X ⟶ Y.obj) (h : G) :
    (Induction.structureIso T X h).hom ≫ biproduct.desc (fun g => (T.F g).map f ≫ (Y.u g).hom) =
      (T.F h).map (biproduct.desc fun g => (T.F g).map f ≫ (Y.u g).hom) ≫ (Y.u h).hom := by
  refine Induction.hom_ext_map fun g => ?_
  have h₁ := (T.γ h g).hom.naturality f
  simp only [Functor.comp_map] at h₁
  rw [reassoc_of% Induction.map_ι_structureIso, biproduct.ι_desc, ← Functor.map_comp_assoc,
    biproduct.ι_desc, ← reassoc_of% h₁, Y.comm, Functor.map_comp_assoc]

/-- This extension restricts to the given morphism. -/
theorem unitIso_inv_ι_desc {X : C} (Y : EquivariantObject T) (f : X ⟶ Y.obj) :
    T.unitIso.inv.app X ≫ biproduct.ι (fun g => (T.F g).obj X) 1 ≫
      biproduct.desc (fun g => (T.F g).map f ≫ (Y.u g).hom) = f := by
  have h := T.unitIso.hom.naturality f
  simp only [Functor.id_map, Functor.id_obj] at h
  rw [biproduct.ι_desc, Y.u_one, h, Iso.inv_hom_id_app_assoc]

/-- A morphism from the induced object is determined by its restriction. -/
theorem map_unitIso_inv_ι {X : C} (Y : EquivariantObject T)
    (f : (⨁ fun g => (T.F g).obj X) ⟶ Y.obj)
    (hf : ∀ h, (Induction.structureIso T X h).hom ≫ f = (T.F h).map f ≫ (Y.u h).hom) (g : G) :
    (T.F g).map (T.unitIso.inv.app X ≫ biproduct.ι (fun g => (T.F g).obj X) 1 ≫ f) ≫ (Y.u g).hom =
      biproduct.ι (fun g => (T.F g).obj X) g ≫ f := by
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← hf,
    reassoc_of% Induction.map_ι_structureIso, T.γ_app_one, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc,
    biproduct.eqToHom_comp_ι (fun g => (T.F g).obj X) (mul_one g).symm]

/-- The extensions are natural in the object. -/
theorem map_comp_desc {X X' : C} (Y : EquivariantObject T) (f : X ⟶ X') (f' : X' ⟶ Y.obj) :
    biproduct.map (fun g => (T.F g).map f) ≫
      biproduct.desc (fun g => (T.F g).map f' ≫ (Y.u g).hom) =
        biproduct.desc fun g => (T.F g).map (f ≫ f') ≫ (Y.u g).hom := by
  ext
  simp

/-- Induction is left adjoint to the forgetful functor. -/
noncomputable def adjunctionLeft : Induction.functor T ⊣ EquivariantObject.forget T :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun f => T.unitIso.inv.app X ≫ biproduct.ι (fun g => (T.F g).obj X) 1 ≫ f.hom
          invFun := fun f => ⟨biproduct.desc fun g => (T.F g).map f ≫ (Y.u g).hom,
            structureIso_desc T Y f⟩
          left_inv := fun f => EquivariantObject.hom_ext (biproduct.hom_ext' _ _ fun g =>
            (biproduct.ι_desc _ _).trans (map_unitIso_inv_ι T Y f.hom f.comm g))
          right_inv := unitIso_inv_ι_desc T Y }
      homEquiv_naturality_left_symm := fun f f' =>
        EquivariantObject.hom_ext (map_comp_desc T _ f f').symm
      homEquiv_naturality_right := fun _ _ =>
        ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm }

end Left

section Right

/-- The isomorphism of the induced object for `h`, followed by the projection to a summand. -/
theorem structureIso_hom_π (X : C) (h g : G) :
    (Induction.structureIso T X h).hom ≫ biproduct.π (fun g => (T.F g).obj X) (h * g) =
      (T.F h).map (biproduct.π (fun g => (T.F g).obj X) g) ≫ (T.γ h g).hom.app X := by
  refine Induction.hom_ext_map fun k => ?_
  rw [reassoc_of% Induction.map_ι_structureIso, ← Functor.map_comp_assoc]
  by_cases hk : k = g
  · subst hk
    simp
  · rw [biproduct.ι_π_ne _ hk, biproduct.ι_π_ne _ fun e => hk (mul_left_cancel e)]
    simp

/-- The morphism to the induced object that lifts a morphism from an equivariant object. -/
theorem u_hom_lift {X : C} (Y : EquivariantObject T) (f : Y.obj ⟶ X) (h : G) :
    (Y.u h).hom ≫ biproduct.lift (fun g => (Y.u g).inv ≫ (T.F g).map f) =
      (T.F h).map (biproduct.lift fun g => (Y.u g).inv ≫ (T.F g).map f) ≫
        (Induction.structureIso T X h).hom := by
  refine biproduct.hom_ext _ _ fun j => ?_
  obtain ⟨g, rfl⟩ : ∃ g, h * g = j := ⟨h⁻¹ * j, mul_inv_cancel_left h j⟩
  have h₁ := (T.γ h g).hom.naturality f
  have h₂ : (Y.u h).hom ≫ (Y.u (h * g)).inv =
      (T.F h).map (Y.u g).inv ≫ (T.γ h g).hom.app Y.obj := by
    rw [← cancel_mono (Y.u (h * g)).hom, Category.assoc, Iso.inv_hom_id, Category.assoc, Y.comm,
      ← Functor.map_comp_assoc, Iso.inv_hom_id]
    simp
  simp only [Functor.comp_map] at h₁
  rw [Category.assoc, Category.assoc, structureIso_hom_π, biproduct.lift_π,
    ← Functor.map_comp_assoc, biproduct.lift_π, Functor.map_comp_assoc, h₁, reassoc_of% h₂]

/-- A morphism to the induced object is determined by its projection. -/
theorem u_inv_map_π {X : C} (Y : EquivariantObject T) (f : Y.obj ⟶ ⨁ fun g => (T.F g).obj X)
    (hf : ∀ h, (Y.u h).hom ≫ f = (T.F h).map f ≫ (Induction.structureIso T X h).hom) (g : G) :
    (Y.u g).inv ≫ (T.F g).map
      (f ≫ biproduct.π (fun g => (T.F g).obj X) 1 ≫ T.unitIso.hom.app X) =
        f ≫ biproduct.π (fun g => (T.F g).obj X) g := by
  have h₁ := structureIso_hom_π T X g 1
  rw [T.γ_app_one, ← Category.assoc, ← Functor.map_comp] at h₁
  have h₂ : (T.F g).map (biproduct.π (fun g => (T.F g).obj X) 1 ≫ T.unitIso.hom.app X) =
      (Induction.structureIso T X g).hom ≫ biproduct.π (fun g => (T.F g).obj X) g := by
    rw [← biproduct.π_comp_eqToHom (fun g => (T.F g).obj X) (mul_one g), ← Category.assoc, h₁]
    simp
  rw [Functor.map_comp, h₂, ← reassoc_of% hf, Iso.inv_hom_id_assoc]

/-- The lift projects to the given morphism. -/
theorem lift_π_unitIso_hom {X : C} (Y : EquivariantObject T) (f : Y.obj ⟶ X) :
    biproduct.lift (fun g => (Y.u g).inv ≫ (T.F g).map f) ≫
      biproduct.π (fun g => (T.F g).obj X) 1 ≫ T.unitIso.hom.app X = f := by
  have h := T.unitIso.hom.naturality f
  simp only [Functor.id_map, Functor.id_obj] at h
  rw [biproduct.lift_π_assoc, Category.assoc, h, ← Y.u_one, Iso.inv_hom_id_assoc]

/-- The lifts are natural in the object. -/
theorem lift_comp_map {X X' : C} (Y : EquivariantObject T) (f : Y.obj ⟶ X) (f' : X ⟶ X') :
    biproduct.lift (fun g => (Y.u g).inv ≫ (T.F g).map (f ≫ f')) =
      biproduct.lift (fun g => (Y.u g).inv ≫ (T.F g).map f) ≫
        biproduct.map fun g => (T.F g).map f' := by
  ext
  simp

/-- Induction is right adjoint to the forgetful functor. -/
noncomputable def adjunctionRight : EquivariantObject.forget T ⊣ Induction.functor T :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y X =>
        { toFun := fun f => ⟨biproduct.lift fun g => (Y.u g).inv ≫ (T.F g).map f, u_hom_lift T Y f⟩
          invFun := fun f => f.hom ≫ biproduct.π (fun g => (T.F g).obj X) 1 ≫ T.unitIso.hom.app X
          left_inv := lift_π_unitIso_hom T Y
          right_inv := fun f => EquivariantObject.hom_ext (biproduct.hom_ext _ _ fun g =>
            (biproduct.lift_π _ _).trans (u_inv_map_π T Y f.hom f.comm g)) }
      homEquiv_naturality_left_symm := fun _ _ => Category.assoc _ _ _
      homEquiv_naturality_right := fun f f' =>
        EquivariantObject.hom_ext (lift_comp_map T _ f f') }

end Right

/-- For an equivariant object, the composite of the unit of one adjunction and the counit of the
other is the multiplication by the order of the group. -/
theorem unit_comp_counit {G : Type} [Group G] [Finite G] {T : CategoryGroupAction G C}
    (Y : EquivariantObject T) :
    ((adjunctionRight T).unit.app Y ≫ (adjunctionLeft T).counit.app Y).hom =
      Nat.card G • 𝟙 Y.obj := by
  have h₁ : biproduct.lift (fun g => (Y.u g).inv ≫ (T.F g).map (𝟙 Y.obj)) ≫
      biproduct.desc (fun g => (T.F g).map (𝟙 Y.obj) ≫ (Y.u g).hom) = Nat.card G • 𝟙 Y.obj := by
    let := Fintype.ofFinite G
    rw [biproduct.lift_desc]
    simp
  exact h₁

/-- For the trivial action, the element `h` sends the copy of an object for `g` to the copy for
`h * g`. -/
theorem trivial_ι_u_hom (X : C) (h g : G) :
    biproduct.ι (fun _ : G => X) g ≫
      (((Induction.functor (CategoryGroupAction.trivial G C)).obj X).u h).hom =
        biproduct.ι (fun _ : G => X) (h * g) :=
  (Induction.map_ι_structureIso (CategoryGroupAction.trivial G C) X h g).trans (Category.id_comp _)

/-- For the trivial action, an element other than one acts on the sum of the copies of an object
other than zero by a morphism other than the identity. -/
theorem trivial_u_hom_ne_id {X : C} (hX : ¬ IsZero X) {h : G} (hh : h ≠ 1) :
    ((Induction.obj (CategoryGroupAction.trivial G C) X).u h).hom ≠ 𝟙 (⨁ fun _ : G => X) := by
  intro e
  have h₁ : 𝟙 (⨁ fun _ : G => X) =
      (((Induction.functor (CategoryGroupAction.trivial G C)).obj X).u h).hom := e.symm
  have h₂ := trivial_ι_u_hom X h 1
  rw [← h₁, mul_one] at h₂
  have h₃ := congrArg (· ≫ biproduct.π (fun _ : G => X) 1) h₂
  exact hX ((IsZero.iff_id_eq_zero X).2 (((biproduct.ι_π_self (fun _ : G => X) 1).symm.trans
    ((congrArg (· ≫ biproduct.π (fun _ : G => X) 1) (Category.comp_id _)).symm.trans h₃)).trans
      (biproduct.ι_π_ne (fun _ : G => X) hh)))

end Published2.InductionSanity
