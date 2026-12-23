/-
Tests for the braiding of the pivotal cover.
-/
import Canon.Lemmas.TensorCat.FourthDualExistence
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Published.TensorCat.BraidedCover

/-!
# Tests for the braided pivotal cover

* The forgetful functor from the cover to the category is a braided functor.
* Every object of the category lifts to the cover, so the cover is symmetric exactly when the
  category is.
* The objects over the unit object are transparent: they braid trivially with every object.
* In the cover of the semion category, the braiding of a lift of the semion with itself is the
  imaginary unit.
-/

namespace Published.TensorCat

namespace BraidedCoverSanity

universe w v u

open CategoryTheory MonoidalCategory _root_.TensorCat

section

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- Every object of a fusion category has a lift to the pivotal cover. -/
theorem exists_lift (V : C) : ∃ X : (PivotalCover k C).1, X.obj = V := by
  obtain ⟨ψ, hψ⟩ := exists_iso_comp_doubleMate_eq k (canonicalFourthDual.family k C).naturality
    (canonicalFourthDual.family k C).simple V
  exact ⟨PivotalCover.Obj.mk V ψ hψ, rfl⟩

/-- The forgetful functor from the pivotal cover to the category. -/
noncomputable def forget : (PivotalCover k C).1 ⥤ C where
  obj X := X.obj
  map f := f.1

/-- The forgetful functor is monoidal, with identities as comparisons. -/
noncomputable instance : (forget k (C := C)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ C)
      μIso := fun X Y => Iso.refl (X.obj ⊗ Y.obj)
      μIso_hom_natural_left := fun f Y => by
        change f.1 ▷ Y.obj ≫ 𝟙 _ = 𝟙 _ ≫ f.1 ▷ Y.obj
        simp
      μIso_hom_natural_right := fun X f => by
        change X.obj ◁ f.1 ≫ 𝟙 _ = 𝟙 _ ≫ X.obj ◁ f.1
        simp
      associativity := fun X Y Z => by
        change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
          (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        change (λ_ X.obj).hom = 𝟙 (𝟙_ C) ▷ X.obj ≫ 𝟙 _ ≫ (λ_ X.obj).hom
        simp
      right_unitality := fun X => by
        change (ρ_ X.obj).hom = X.obj ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X.obj).hom
        simp }

variable [BraidedCategory C]

attribute [local instance] braidedPivotalCover

/-- Property. The forgetful functor from the pivotal cover to the category is a braided functor. -/
@[reducible]
noncomputable def forgetBraided : (forget k (C := C)).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
    simp

/-- Property. The objects over the unit object of the category are transparent: their double
braiding with every object is the identity. -/
theorem doubleBraiding_eq_id_of_obj_eq_unit (X Y : (PivotalCover k C).1) (hX : X.obj = 𝟙_ C) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  obtain ⟨V, ψ⟩ := X
  obtain rfl : V = 𝟙_ C := hX
  apply Subtype.ext
  change (β_ (𝟙_ C) Y.obj).hom ≫ (β_ Y.obj (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ Y.obj)
  rw [braiding_tensorUnit_left, braiding_tensorUnit_right]
  simp

/-- Property. The double braidings of the cover are trivial exactly when those of the category
are: the cover is symmetric exactly when the category is. -/
theorem forall_doubleBraiding_eq_id_iff :
    (∀ X Y : (PivotalCover k C).1, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) ↔
      ∀ V W : C, (β_ V W).hom ≫ (β_ W V).hom = 𝟙 (V ⊗ W) := by
  refine ⟨fun h V W => ?_, fun h X Y => Subtype.ext (h X.obj Y.obj)⟩
  obtain ⟨X, rfl⟩ := exists_lift k V
  obtain ⟨Y, rfl⟩ := exists_lift k W
  exact congrArg Subtype.val (h X Y)

end

section Semion

open VecG groupCohomology groupCohomology.mulAbelianCocycles₃

attribute [local instance] braidedPivotalCover

/-- Value. In the pivotal cover of the semion category the braiding of a lift of the semion with
itself is the imaginary unit times the identity. -/
theorem braiding_self_of_obj_eq_single
    (X : (PivotalCover ℂ (VecG ℂ (toCocycle semion))).1)
    (hX : X.obj = VecG.single ℂ (toCocycle semion) genTwo) :
    (β_ X X).hom = Complex.I • 𝟙 (X ⊗ X) := by
  obtain ⟨V, ψ⟩ := X
  obtain rfl : V = VecG.single ℂ (toCocycle semion) genTwo := hX
  apply Subtype.ext
  apply VecG.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  refine (VecG.mat_mono_apply _ (degPreserving_prodComm _ _) _ _ _).trans ((if_pos rfl).trans ?_)
  change (semion.1.2 genTwo genTwo : ℂ) = Complex.I * 1
  rw [semion_braid, if_pos ⟨rfl, rfl⟩, mul_one]
  rfl

/-- Example. The semion lifts to the pivotal cover of the semion category, and the double braiding
of a lift with itself is minus the identity: the cover is not symmetric. -/
theorem exists_doubleBraiding_self_eq_neg_id :
    ∃ X : (PivotalCover ℂ (VecG ℂ (toCocycle semion))).1,
      X.obj = VecG.single ℂ (toCocycle semion) genTwo ∧
        (β_ X X).hom ≫ (β_ X X).hom = -𝟙 (X ⊗ X) := by
  obtain ⟨X, hX⟩ := exists_lift ℂ (VecG.single ℂ (toCocycle semion) genTwo)
  refine ⟨X, hX, ?_⟩
  rw [braiding_self_of_obj_eq_single X hX, Linear.smul_comp, Category.id_comp, smul_smul,
    Complex.I_mul_I, neg_one_smul]

end Semion

end BraidedCoverSanity

end Published.TensorCat
