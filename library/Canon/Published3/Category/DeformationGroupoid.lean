/-
The groupoid of formal deformations of a tensor category.
-/
import Mathlib.CategoryTheory.Groupoid
import Canon.Lemmas.TensorCat.FormalExt
import Canon.TensorCat.Deformation

/-!
# The groupoid of formal deformations

A formal deformation of a tensor category `C` replaces its associativity and unit isomorphisms by
power series that begin with them.  An equivalence between two of them is a monoidal functor between
the deformed tensor categories that does nothing to objects and morphisms and whose structure maps
begin with identities.  The formal deformations and their equivalences are a groupoid.

## Main definitions

* `Published3.FormalExtension.DeformationEquiv`: an equivalence of formal deformations.
* `Published3.FormalExtension.deformationGroupoid`: the groupoid.
-/

namespace Published3.FormalExtension

open CategoryTheory TensorCat FormalExt
open scoped MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- An equivalence from the formal deformation `D` to the formal deformation `D'` of a tensor
category `C`: a monoidal functor from the deformed tensor category of `D` to that of `D'` whose
underlying functor is the identity and whose structure maps, power series `X ⊗ Y ≅ X ⊗ Y` and
`𝟙 ≅ 𝟙` of morphisms of `C`, have identities as constant terms.

See more: crane-yetter-deformations-tensor-categories p.2
Convention: naturality is asked against constant series only (this gives it for all series). -/
@[ext]
structure DeformationEquiv (D D' : FormalDeformation C) where
  /-- The structure map on a tensor product. -/
  tensorIso (X Y : C) : of (X ⊗ Y) ≅ of (X ⊗ Y)
  /-- The structure map on the unit object. -/
  unitIso : of (𝟙_ C) ≅ of (𝟙_ C)
  /-- The constant terms are identities. -/
  constantTerm : unitIso.hom 0 = 𝟙 (𝟙_ C) ∧ ∀ X Y : C, (tensorIso X Y).hom 0 = 𝟙 (X ⊗ Y)
  naturality {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    const (f ⊗ₘ g) ≫ (tensorIso Y₁ Y₂).hom = (tensorIso X₁ X₂).hom ≫ const (f ⊗ₘ g)
  associativity (X Y Z : C) :
    whiskerRight (tensorIso X Y).hom Z ≫ (tensorIso (X ⊗ Y) Z).hom ≫ (D.assoc X Y Z).hom =
      (D'.assoc X Y Z).hom ≫ whiskerLeft X (tensorIso Y Z).hom ≫ (tensorIso X (Y ⊗ Z)).hom
  left_unitality (X : C) : (D'.leftUnitor X).hom =
    whiskerRight unitIso.hom X ≫ (tensorIso (𝟙_ C) X).hom ≫ (D.leftUnitor X).hom
  right_unitality (X : C) : (D'.rightUnitor X).hom =
    whiskerLeft X unitIso.hom ≫ (tensorIso X (𝟙_ C)).hom ≫ (D.rightUnitor X).hom

namespace DeformationEquiv

variable {D D' D'' : FormalDeformation C}

omit [MonoidalPreadditive C] in
/-- An identity begins with an identity. -/
theorem constantTerm_refl : (Iso.refl (of (𝟙_ C))).hom 0 = 𝟙 (𝟙_ C) ∧
    ∀ X Y : C, (Iso.refl (of (X ⊗ Y))).hom 0 = 𝟙 (X ⊗ Y) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- The structure maps of the identity functor. -/
def refl (D : FormalDeformation C) : DeformationEquiv D D where
  tensorIso _ _ := Iso.refl _
  unitIso := Iso.refl _
  constantTerm := constantTerm_refl
  naturality _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity _ _ _ := by
    simp only [Iso.refl_hom, whiskerRight_id, whiskerLeft_id, Category.id_comp, Category.comp_id]
  left_unitality _ := by simp only [Iso.refl_hom, whiskerRight_id, Category.id_comp]
  right_unitality _ := by simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]

/-- Composites of structure maps begin with identities. -/
theorem constantTerm_trans (e : DeformationEquiv D D') (f : DeformationEquiv D' D'') :
    (f.unitIso ≪≫ e.unitIso).hom 0 = 𝟙 (𝟙_ C) ∧
      ∀ X Y : C, (f.tensorIso X Y ≪≫ e.tensorIso X Y).hom 0 = 𝟙 (X ⊗ Y) := by
  refine ⟨?_, fun X Y => ?_⟩
  · rw [Iso.trans_hom, comp_apply_zero, e.constantTerm.1, f.constantTerm.1]
    exact Category.comp_id _
  · rw [Iso.trans_hom, comp_apply_zero, e.constantTerm.2, f.constantTerm.2]
    exact Category.comp_id _

/-- The structure maps of a composite of monoidal functors. -/
def trans (e : DeformationEquiv D D') (f : DeformationEquiv D' D'') : DeformationEquiv D D'' where
  tensorIso X Y := f.tensorIso X Y ≪≫ e.tensorIso X Y
  unitIso := f.unitIso ≪≫ e.unitIso
  constantTerm := constantTerm_trans e f
  naturality g h := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, f.naturality, Category.assoc, e.naturality,
      Category.assoc]
  associativity X Y Z := by
    have h₁ := natural_whiskerRight (fun X Y => (f.tensorIso X Y).hom) f.naturality
      (e.tensorIso X Y).hom Z
    have h₂ := natural_whiskerLeft (fun X Y => (f.tensorIso X Y).hom) f.naturality X
      (e.tensorIso Y Z).hom
    simp only [Iso.trans_hom, whiskerRight_comp, whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% h₁, e.associativity, reassoc_of% (f.associativity X Y Z), reassoc_of% h₂]
  left_unitality X := by
    have h := natural_whiskerRight (fun X Y => (f.tensorIso X Y).hom) f.naturality e.unitIso.hom X
    simp only [Iso.trans_hom, whiskerRight_comp, Category.assoc]
    rw [f.left_unitality, e.left_unitality, reassoc_of% h]
  right_unitality X := by
    have h := natural_whiskerLeft (fun X Y => (f.tensorIso X Y).hom) f.naturality X e.unitIso.hom
    simp only [Iso.trans_hom, whiskerLeft_comp, Category.assoc]
    rw [f.right_unitality, e.right_unitality, reassoc_of% h]

/-- The inverses of the structure maps are natural. -/
theorem naturality_inv (e : DeformationEquiv D D') {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    const (f ⊗ₘ g) ≫ (e.tensorIso Y₁ Y₂).inv = (e.tensorIso X₁ X₂).inv ≫ const (f ⊗ₘ g) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← e.naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Inverses of structure maps begin with identities. -/
theorem constantTerm_symm (e : DeformationEquiv D D') : e.unitIso.symm.hom 0 = 𝟙 (𝟙_ C) ∧
    ∀ X Y : C, (e.tensorIso X Y).symm.hom 0 = 𝟙 (X ⊗ Y) :=
  ⟨iso_inv_zero_of_hom_zero _ e.constantTerm.1,
    fun X Y => iso_inv_zero_of_hom_zero _ (e.constantTerm.2 X Y)⟩

/-- The structure maps of the inverse of a monoidal functor. -/
def symm (e : DeformationEquiv D D') : DeformationEquiv D' D where
  tensorIso X Y := (e.tensorIso X Y).symm
  unitIso := e.unitIso.symm
  constantTerm := constantTerm_symm e
  naturality := e.naturality_inv
  associativity X Y Z := by
    have h₁ := natural_whiskerRight (fun X Y => (e.tensorIso X Y).inv) e.naturality_inv
      (e.tensorIso X Y).inv Z
    have h₂ := natural_whiskerLeft (fun X Y => (e.tensorIso X Y).inv) e.naturality_inv X
      (e.tensorIso Y Z).inv
    change whiskerRight (e.tensorIso X Y).inv Z ≫ (e.tensorIso (X ⊗ Y) Z).inv ≫ _ =
      _ ≫ whiskerLeft X (e.tensorIso Y Z).inv ≫ (e.tensorIso X (Y ⊗ Z)).inv
    rw [reassoc_of% h₁, h₂, Iso.inv_comp_eq]
    change (whiskerRightIso (e.tensorIso X Y) Z).inv ≫ _ =
      _ ≫ _ ≫ _ ≫ (whiskerLeftIso X (e.tensorIso Y Z)).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv,
      Iso.eq_comp_inv]
    simpa [whiskerRightIso, whiskerLeftIso] using (e.associativity X Y Z).symm
  left_unitality X := by
    have h := natural_whiskerRight (fun X Y => (e.tensorIso X Y).inv) e.naturality_inv
      e.unitIso.inv X
    rw [Iso.symm_hom, Iso.symm_hom, reassoc_of% h, e.left_unitality, Iso.eq_inv_comp,
      ← Category.assoc (whiskerRight _ X), ← whiskerRight_comp, Iso.inv_hom_id, whiskerRight_id,
      Category.id_comp]
  right_unitality X := by
    have h := natural_whiskerLeft (fun X Y => (e.tensorIso X Y).inv) e.naturality_inv X
      e.unitIso.inv
    rw [Iso.symm_hom, Iso.symm_hom, reassoc_of% h, e.right_unitality, Iso.eq_inv_comp,
      ← Category.assoc (whiskerLeft X _), ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
      Category.id_comp]

end DeformationEquiv

/-- The groupoid of formal deformations of a tensor category `C`, with the equivalences of formal
deformations as morphisms.  Identities, composites and inverses are those of monoidal functors: the
structure maps of the composite of `e` from `D` to `D'` and `f` from `D'` to `D''` are those of `f`
followed by those of `e`.

See more: standard textbooks -/
@[reducible]
def deformationGroupoid (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] : Groupoid (FormalDeformation C) where
  Hom := DeformationEquiv
  id := DeformationEquiv.refl
  comp := DeformationEquiv.trans
  inv := DeformationEquiv.symm
  id_comp _ := DeformationEquiv.ext (funext₂ fun _ _ => Iso.trans_refl _) (Iso.trans_refl _)
  comp_id _ := DeformationEquiv.ext (funext₂ fun _ _ => Iso.refl_trans _) (Iso.refl_trans _)
  assoc _ _ _ := DeformationEquiv.ext (funext₂ fun _ _ => (Iso.trans_assoc _ _ _).symm)
    (Iso.trans_assoc _ _ _).symm
  inv_comp e := DeformationEquiv.ext (funext₂ fun X Y => (e.tensorIso X Y).self_symm_id)
    e.unitIso.self_symm_id
  comp_inv e := DeformationEquiv.ext (funext₂ fun X Y => (e.tensorIso X Y).symm_self_id)
    e.unitIso.symm_self_id

end Published3.FormalExtension
