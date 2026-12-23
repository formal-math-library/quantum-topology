/-
The setting of a full ribbon inclusion of a premodular category in a modular category.
-/
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Lemmas.TensorCat.BraidedDrinfeldMorphism
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Other.Proofs.Category.Ribbon.Functor
import Canon.QuantumInvariant.Dichromatic.Proofs.Identity

/-!
# The setting of a full inclusion

A braided functor that carries one ribbon structure to another is a ribbon functor between the
two ribbon categories and is pivotal for their pivotal structures.  For a full inclusion of a
premodular category in a modular category the twist is the identity on the transparent objects,
the transparent part of the image of the Kirby colour is the unit, and the dimension of the Kirby
colour is that of the premodular category.

## Main results

* `HandleCalculus.Inclusion.isRibbonFunctor_toOther`,
  `HandleCalculus.Inclusion.isPivotalFunctor_of_isRibbonFunctor`: the functor.
* `HandleCalculus.Inclusion.transparentDim_eq_one`: the transparent part has dimension `1`.
* `HandleCalculus.Inclusion.kirbyDim_eq_premodularDim`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v v' u u'

namespace HandleCalculus.Inclusion

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
  {θ : 𝟭 C ≅ 𝟭 C} {θD : 𝟭 D ≅ 𝟭 D} {F : C ⥤ D}

/-- A functor that preserves ribbon structures is a ribbon functor between their ribbon
categories. -/
theorem isRibbonFunctor_toOther [F.Braided] (h : TensorCat.IsRibbonFunctor F θ θD) :
    letI := toOtherRibbonCategory θ h.1
    letI := toOtherRibbonCategory θD h.2.1
    Canon.IsRibbonFunctor F :=
  letI := toOtherRibbonCategory θ h.1
  letI := toOtherRibbonCategory θD h.2.1
  ⟨fun X Y => Functor.LaxBraided.braided X Y, h.2.2⟩

/-- A functor that preserves ribbon structures is pivotal for their pivotal structures. -/
theorem isPivotalFunctor_of_isRibbonFunctor [F.Braided]
    (h : TensorCat.IsRibbonFunctor F θ θD) :
    letI : PivotalCategoryB C := twistPivotal θ h.1.1
    letI : PivotalCategoryB D := twistPivotal θD h.2.1.1
    IsPivotalFunctor F :=
  isPivotalFunctor_twistPivotal F h.1.1 h.2.1.1 h.2.2

variable [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

/-- The dimension of the Kirby colour, for the pivotal structure of the twist, is the dimension
of the premodular category. -/
theorem kirbyDim_eq_premodularDim (hC : IsPremodular k θ) :
    letI : PivotalCategoryB C := twistPivotal θ hC.2.1
    Dichromatic.kirbyDim k C = premodularDim k θ := by
  let : PivotalCategoryB C := twistPivotal θ hC.2.1
  rw [hC.premodularDim_eq, Dichromatic.kirbyDim, premodularDimAux]
  exact finsum_congr fun a => by rw [hC.2.scalarDim_twistPivotal k]

/-- The dimension of the Kirby colour, for the pivotal structure of the twist, is the dimension
of the ribbon category of the twist. -/
theorem kirbyDim_eq_sphericalDim (hC : IsPremodular k θ) [Canon.HasScalarEnd_o k (𝟙_ C)]
    [Finite (Canon.SimpleClass C)] :
    letI : PivotalCategoryB C := twistPivotal θ hC.2.1
    letI := toOtherRibbonCategory θ hC.2
    Dichromatic.kirbyDim k C = Canon.sphericalDim k C := by
  rw [kirbyDim_eq_premodularDim hC, otherSphericalDim_eq k hC.2 hC]

variable [IsAlgClosed k]

/-- A modular category has trivial Müger centre. -/
theorem hasTrivialMugerCenter_of_isModular (hD : IsModular k θD) : HasTrivialMugerCenter D :=
  haveI := hD.1.1
  ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θD hD.1
    fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).1 hD).2

/-- In a modular category the twist is the identity on the transparent objects. -/
theorem twist_app_eq_id_of_isModular (hD : IsModular k θD) {Y : D} (hY : mugerCenter D Y) :
    θD.hom.app Y = 𝟙 Y :=
  Dichromatic.twist_app_eq_id_of_mugerCenter hD.1.2.1 (hasTrivialMugerCenter_of_isModular hD) hY

/-- For a full inclusion in a modular category the transparent part of the image of the Kirby
colour has dimension `1`: its only class is that of the unit, the image of the unit alone. -/
theorem transparentDim_eq_one [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (hC : IsPremodular k θ) (hD : IsModular k θD) :
    letI : PivotalCategoryB C := twistPivotal θ hC.2.1
    Dichromatic.transparentDim k θD F = 1 := by
  classical
  let : PivotalCategoryB C := twistPivotal θ hC.2.1
  have := hC.1
  have := hD.1.1
  have := IsFusion.simple_unit k C
  have := IsFusion.simple_unit k D
  obtain ⟨uC⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  obtain ⟨uD⟩ := SimpleClass.nonempty_unit_out_iso k (C := D)
  have hZ := hasTrivialMugerCenter_of_isModular hD
  have hu : mugerCenter D (SimpleClass.unit k D).out := fun Y _ => by
    have := doubleBraiding_naturality_left uD.hom Y
    rw [centralize_unit_left Y, Category.comp_id] at this
    exact (cancel_mono (uD.hom ▷ Y)).1 (by rw [Category.id_comp, Category.assoc, ← this])
  have hnT : ∀ a : SimpleClass D, a ≠ SimpleClass.unit k D → ¬ mugerCenter D a.out :=
    fun a ha hT => by
      obtain ⟨f⟩ := (hasTrivialMugerCenter_iff_forall_simple k).1 hZ a.out inferInstance hT
      exact ha (SimpleClass.eq_of_nonempty_out_iso ⟨f ≪≫ uD.symm⟩)
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f =>
    (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X) f).imp fun _ h => h.symm
  have hrank : ∀ b : SimpleClass C,
      Module.finrank k ((SimpleClass.unit k D).out ⟶ F.obj b.out) =
        if SimpleClass.unit k C = b then 1 else 0 := fun b => by
    rw [← SimpleClass.finrank_hom_out k hsplit]
    exact ((LinearEquiv.ofBijective (F.mapLinearMap k)
        ⟨F.map_injective, F.map_surjective⟩).trans
      (Linear.homCongr k (F.mapIso uC ≪≫ (Functor.Monoidal.εIso F).symm ≪≫ uD.symm)
        (Iso.refl (F.obj b.out)))).finrank_eq.symm
  rw [Dichromatic.transparentDim, finsum_eq_single _ (SimpleClass.unit k D) fun a ha => by
      rw [Dichromatic.transparentPart, if_neg (hnT a ha), zero_mul],
    Dichromatic.transparentPart, if_pos hu, Dichromatic.imageKirbyColour,
    ribbonScalarDim_unit_out k θD hD.1.2.1, mul_one,
    finsum_eq_single _ (SimpleClass.unit k C) fun b hb => by
      rw [hrank b, if_neg (Ne.symm hb), Nat.cast_zero, mul_zero],
    hrank, if_pos rfl, Nat.cast_one, mul_one, hC.2.scalarDim_twistPivotal k,
    ribbonScalarDim_unit_out k θ hC.2.1]

end HandleCalculus.Inclusion
