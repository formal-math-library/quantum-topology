/-
Tests for the inclusion of local modules into right modules.
-/
import Canon.Lemmas.TensorCat.ToricRep
import Canon.Published.LocalModule.Inclusion
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic

/-!
# Tests for the inclusion of local modules into right modules

* The inclusion commutes with the functors to the ambient category, and it is full and faithful.
* Its essential image consists of the right modules that are local. Through it the category of local
  modules is the full subcategory of the right modules on the local ones.
* In a symmetric monoidal category it is an equivalence. In the toric code, over the algebra
  `𝟙 ⊕ e`, it is not: the module `m ⊗ (𝟙 ⊕ e)` is not in its image.
* Over the monoid `{1, -1}` in the category of types, the one-point module is sent to a one-point
  module.
-/

namespace Published.LocalModule

namespace InclusionSanity

open CategoryTheory MonoidalCategory MonObj TensorCat

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable (A : C) [MonObj A]

/-- Property. The inclusion commutes with the functors to the ambient category. -/
theorem inclusion_comp_forget : inclusion A ⋙ RightMod.forget A = LocalMod.forget A :=
  rfl

/-- Property. The inclusion is full: a morphism of right modules between local modules is a
morphism of local modules. -/
theorem inclusion_full : (inclusion A).Full where
  map_surjective f := ⟨⟨f.1, f.2⟩, rfl⟩

/-- Property. The inclusion is faithful. -/
theorem inclusion_faithful : (inclusion A).Faithful where
  map_injective h := Subtype.ext (congrArg Subtype.val h)

variable {A} in
/-- A right module that is isomorphic to a local one is local. -/
theorem isLocal_of_iso {M N : RightMod A} (e : M ≅ N) (h : RightMod.isLocal A M) :
    RightMod.isLocal A N := by
  have h0 : e.inv.1 ≫ e.hom.1 = 𝟙 N.X := congrArg Subtype.val e.inv_hom_id
  have h2 : N.act = e.inv.1 ▷ A ≫ M.act ≫ e.hom.1 := by
    rw [e.hom.2, ← comp_whiskerRight_assoc, h0, id_whiskerRight, Category.id_comp]
  have h' : (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act = M.act := h
  change (β_ N.X A).hom ≫ (β_ A N.X).hom ≫ N.act = N.act
  rw [h2, ← BraidedCategory.braiding_naturality_right_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc, reassoc_of% h']

/-- Property. The essential image of the inclusion consists of the local right modules. -/
theorem essImage_inclusion : (inclusion A).essImage = RightMod.isLocal A := by
  ext M
  constructor
  · rintro ⟨L, ⟨e⟩⟩
    exact isLocal_of_iso e L.act_local
  · intro h
    exact ⟨⟨M.X, M.act, M.act_one, M.act_mul, h⟩, ⟨Iso.refl _⟩⟩

/-- Property. Through the inclusion the category of local modules is the full subcategory of the
right modules on those that are local. -/
theorem exists_equivalence_fullSubcategory :
    ∃ e : LocalMod A ≌ (RightMod.isLocal A).FullSubcategory,
      e.functor ⋙ (RightMod.isLocal A).ι = inclusion A := by
  have := inclusion_full A
  have := inclusion_faithful A
  have hF (M : LocalMod A) : RightMod.isLocal A ((inclusion A).obj M) := M.act_local
  have : ((RightMod.isLocal A).lift (inclusion A) hF).EssSurj :=
    ⟨fun M => ⟨⟨M.1.X, M.1.act, M.1.act_one, M.1.act_mul, M.2⟩, ⟨Iso.refl _⟩⟩⟩
  have : ((RightMod.isLocal A).lift (inclusion A) hF).IsEquivalence := { }
  exact ⟨((RightMod.isLocal A).lift (inclusion A) hF).asEquivalence, rfl⟩

end General

/-- Example. In a symmetric monoidal category the inclusion is an equivalence: every right module is
local. -/
theorem inclusion_isEquivalence_of_symmetric {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (A : C) [MonObj A] : (inclusion A).IsEquivalence := by
  have := inclusion_full A
  have := inclusion_faithful A
  have : (inclusion A).EssSurj := ⟨fun M => by
    refine ⟨⟨M.X, M.act, M.act_one, M.act_mul, ?_⟩, ⟨Iso.refl _⟩⟩
    rw [SymmetricCategory.symmetry_assoc]⟩
  exact { }

section Toric

open ToricRep

/-- Non-example. In the toric code the right module `m ⊗ (𝟙 ⊕ e)` over the algebra `𝟙 ⊕ e` is not
isomorphic to the image of a local module. -/
theorem fluxMod_notMem_essImage :
    ¬ (inclusion chargeAlg).essImage ⟨fluxMod, fluxAct, fluxAct_one, fluxAct_mul⟩ := by
  rw [essImage_inclusion]
  exact fluxAct_not_local

end Toric

section Point

/-- The group `{1, -1}` as an algebra in the category of types. -/
noncomputable local instance : MonObj (ℤˣ : Type) :=
  (monTypeEquivalenceMon.inverse.obj (MonCat.of ℤˣ)).mon

/-- The one-point module over the group `{1, -1}` in the category of types. -/
noncomputable def point : LocalMod (ℤˣ : Type) where
  X := PUnit
  act := ↾fun _ => PUnit.unit
  act_one := rfl
  act_mul := rfl
  act_local := rfl

/-- Value. The image of the one-point module has one point. -/
theorem subsingleton_inclusion_point : Subsingleton ((inclusion (ℤˣ : Type)).obj point).X :=
  inferInstanceAs (Subsingleton PUnit)

end Point

end InclusionSanity

end Published.LocalModule
