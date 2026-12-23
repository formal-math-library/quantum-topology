import Canon.CategoryTheory.Monoidal.Braided.Centered.ModuleCategory
import Canon.CategoryTheory.Monoidal.Braided.Centered.BraidedLift
import Canon.RingTheory.Bialgebra.RepresentationCategory
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Representations of a bialgebra as a presentable category

The category of representations of a bialgebra over a field is equivalent to the category of
modules over the algebra; it is locally presentable, restriction along a homomorphism preserves
colimits, and so does tensoring with a representation.
-/

noncomputable section
open CategoryTheory TensorProduct
universe u

namespace BialgebraRep

universe v

section ModuleCatEquiv

variable {k : Type u} {U : Type v} [Field k] [Ring U] [Algebra k U]

variable (k U) in
noncomputable def toModuleCat : BialgebraRep k U ⥤ ModuleCat.{u} U where
  obj X := letI : Module U X := Module.compHom X X.ρ.toRingHom
    ModuleCat.of U X
  map {X Y} f := letI : Module U X := Module.compHom X X.ρ.toRingHom
    letI : Module U Y := Module.compHom Y Y.ρ.toRingHom
    ModuleCat.ofHom
      { toFun := f.toLinearMap
        map_add' := map_add f.toLinearMap
        map_smul' := fun a x => LinearMap.congr_fun (f.comm a) x }

noncomputable def ofModule (M : Type u) [AddCommGroup M] [Module U M] :
    letI : Module k M := Module.compHom M (algebraMap k U)
    BialgebraRep k U :=
  letI : Module k M := Module.compHom M (algebraMap k U)
  { carrier := M
    ρ :=
      { toFun := fun a =>
          { toFun := fun m => a • m
            map_add' := smul_add a
            map_smul' := fun c m => by
              change a • (algebraMap k U c • m) = algebraMap k U c • (a • m)
              rw [← mul_smul, ← mul_smul, Algebra.commutes] }
        map_one' := LinearMap.ext fun m => one_smul U m
        map_mul' := fun a b => LinearMap.ext fun m => mul_smul a b m
        map_zero' := LinearMap.ext fun m => zero_smul U m
        map_add' := fun a b => LinearMap.ext fun m => add_smul a b m
        commutes' := fun c => LinearMap.ext fun m => rfl } }

variable (k U) in
noncomputable def ofModuleCat : ModuleCat.{u} U ⥤ BialgebraRep k U where
  obj M := ofModule (k := k) M
  map {M N} f := ⟨
    letI : Module k M := Module.compHom M (algebraMap k U)
    letI : Module k N := Module.compHom N (algebraMap k U)
    { toFun := f.hom
      map_add' := map_add f.hom
      map_smul' := fun c (m : M) => map_smul f.hom (algebraMap k U c) m },
    fun a => LinearMap.ext fun (m : M) => map_smul f.hom a m⟩

variable (k U) in
noncomputable def equivModuleCat : BialgebraRep k U ≌ ModuleCat.{u} U :=
  CategoryTheory.Equivalence.mk (toModuleCat k U) (ofModuleCat k U)
    (NatIso.ofComponents (fun X => isoMk
      (letI : Module U X := Module.compHom X X.ρ.toRingHom
       letI : Module k X.carrier := X.instModule
       { toFun := id
         invFun := id
         map_add' := fun _ _ => rfl
         map_smul' := fun c x => by
           change c • x = X.ρ (algebraMap k U c) x
           rw [AlgHom.commutes, Module.algebraMap_end_apply]
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl })
      (fun a => rfl)) (fun f => Hom.ext rfl))
    (NatIso.ofComponents (fun M => Iso.refl _) (fun f => rfl))

variable (k U) in
noncomputable def toModuleCatCompRestrictScalarsIso :
    toModuleCat k U ⋙ ModuleCat.restrictScalars (algebraMap k U) ≅ forget k U :=
  NatIso.ofComponents (fun (X : BialgebraRep k U) => LinearEquiv.toModuleIso
      (show ((ModuleCat.restrictScalars (algebraMap k U)).obj ((toModuleCat k U).obj X) :
        ModuleCat.{u} k) ≃ₗ[k] X.carrier from
      { toFun := id
        invFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun c (x : X.carrier) => by
          change X.ρ (algebraMap k U c) x = c • x
          rw [AlgHom.commutes, Module.algebraMap_end_apply]
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }))
    (fun f => rfl)

end ModuleCatEquiv

section Presentable

open Limits Opposite

variable (U : Type u) [Ring U]

attribute [local instance] Cardinal.fact_isRegular_aleph0

noncomputable def coyonedaRegularIso :
    coyoneda.obj (op (ModuleCat.of U U)) ≅ CategoryTheory.forget (ModuleCat.{u} U) :=
  NatIso.ofComponents
    (fun M => (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf U ℕ M).toEquiv).toIso)
    (by intros; rfl)

theorem isFinitelyPresentable_regular : IsFinitelyPresentable.{u} (ModuleCat.of U U) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (coyonedaRegularIso U).symm⟩

theorem isStrongGenerator_regular :
    (ObjectProperty.singleton (ModuleCat.of U U)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g hfg => ?_, fun X Y i _ hi => ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h1 := congrArg (fun h : ModuleCat.of U U ⟶ Y => h.hom 1)
      (hfg _ ((ObjectProperty.singleton_iff _ _).2 rfl)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton U X x)))
    simpa using h1
  · rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨(ModuleCat.mono_iff_injective i).1 inferInstance, fun y => ?_⟩
    obtain ⟨f, hf⟩ := hi _ ((ObjectProperty.singleton_iff _ _).2 rfl)
      (ModuleCat.ofHom (LinearMap.toSpanSingleton U Y y))
    refine ⟨f.hom 1, ?_⟩
    have h2 := congrArg (fun g : ModuleCat.of U U ⟶ Y => g.hom 1) hf
    simpa using h2

theorem moduleCat_isCardinalLocallyPresentable :
    IsCardinalLocallyPresentable (ModuleCat.{u} U) Cardinal.aleph0.{u} :=
  (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (ModuleCat.{u} U)
    Cardinal.aleph0.{u}).2
    ⟨ObjectProperty.singleton (ModuleCat.of U U), inferInstance,
      isStrongGenerator_regular U,
      ObjectProperty.singleton_le_iff.2 (isFinitelyPresentable_regular U)⟩

theorem moduleCat_isLocallyPresentable : IsLocallyPresentable.{u} (ModuleCat.{u} U) where
  exists_cardinal :=
    ⟨_, Cardinal.fact_isRegular_aleph0, moduleCat_isCardinalLocallyPresentable U⟩

variable (k : Type u) [Field k] [Algebra k U]

theorem isLocallyPresentable : IsLocallyPresentable.{u} (BialgebraRep k U) :=
  haveI := moduleCat_isLocallyPresentable U
  (equivModuleCat k U).symm.isLocallyPresentable

abbrev toPr : Pr.{u, u, u + 1} k :=
  haveI := isLocallyPresentable U k
  ⟨BialgebraRep k U⟩

theorem forget_preservesColimits : PreservesColimitsOfSize.{u, u} (forget k U) := by
  have : PreservesColimitsOfSize.{u, u} (toModuleCat k U) :=
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (equivModuleCat k U).functor)
  exact preservesColimits_of_natIso (toModuleCatCompRestrictScalarsIso k U)

end Presentable

section PrMorphisms

open Limits

variable {k : Type u} {U : Type u} [Field k] [Ring U] [Algebra k U]

instance forget_additive : (forget k U).Additive where
  map_add := rfl

instance forget_linear : (forget k U).Linear k where
  map_smul _ _ := rfl

instance forget_reflectsIsomorphisms : (forget k U).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have : IsIso (isoMk (asIso ((forget k U).map f)).toLinearEquiv f.comm).hom := inferInstance
    exact this

end PrMorphisms

section PrRestrict

open Limits

variable {k : Type u} {U U' : Type u} [Field k] [Ring U] [Bialgebra k U] [Ring U']
  [Bialgebra k U']

instance restrict_additive (f : U →ₐ[k] U') : (restrict f).Additive where
  map_add := rfl

instance restrict_linear (f : U →ₐ[k] U') : (restrict f).Linear k where
  map_smul _ _ := rfl

theorem restrict_preservesColimits (f : U →ₐ[k] U') :
    PreservesColimitsOfSize.{u, u} (restrict f) := by
  obtain ⟨κ, _, h⟩ := (isLocallyPresentable U k).exists_cardinal
  have := forget_preservesColimits U k
  have := forget_preservesColimits U' k
  have : ReflectsColimitsOfSize.{u, u} (forget k U) := reflectsColimits_of_reflectsIsomorphisms
  have : PreservesColimitsOfSize.{u, u} (restrict f ⋙ forget k U) := by
    rw [restrict_comp_forget]
    infer_instance
  exact preservesColimits_of_reflects_of_preserves (restrict f) (forget k U)

def restrictPr (f : U →ₐ[k] U') : Pr.Hom (toPr U' k) (toPr U k) :=
  haveI := restrict_preservesColimits f
  ⟨restrict f⟩

end PrRestrict

section PrTensor

open Limits MonoidalCategory

variable {k : Type u} {U : Type u} [Field k] [Ring U] [Bialgebra k U]

theorem tensorLeft_preservesColimits (X : BialgebraRep k U) :
    PreservesColimitsOfSize.{u, u} (tensorLeft X) := by
  obtain ⟨κ, _, h⟩ := (isLocallyPresentable U k).exists_cardinal
  have := forget_preservesColimits U k
  have : ReflectsColimitsOfSize.{u, u} (forget k U) := reflectsColimits_of_reflectsIsomorphisms
  have : PreservesColimitsOfSize.{u, u} (tensorLeft ((forget k U).obj X)) := inferInstance
  have : PreservesColimitsOfSize.{u, u} (tensorLeft X ⋙ forget k U) :=
    preservesColimits_of_natIso (Functor.Monoidal.commTensorLeft (forget k U) X)
  exact preservesColimits_of_reflects_of_preserves (tensorLeft X) (forget k U)

theorem tensorRight_preservesColimits (Y : BialgebraRep k U) :
    PreservesColimitsOfSize.{u, u} (tensorRight Y) := by
  obtain ⟨κ, _, h⟩ := (isLocallyPresentable U k).exists_cardinal
  have := forget_preservesColimits U k
  have : ReflectsColimitsOfSize.{u, u} (forget k U) := reflectsColimits_of_reflectsIsomorphisms
  have : PreservesColimitsOfSize.{u, u} (tensorRight ((forget k U).obj Y)) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight ((forget k U).obj Y))
  have : PreservesColimitsOfSize.{u, u} (tensorRight Y ⋙ forget k U) :=
    preservesColimits_of_natIso (Functor.Monoidal.commTensorRight (forget k U) Y)
  exact preservesColimits_of_reflects_of_preserves (tensorRight Y) (forget k U)

instance toPr_isTensorCategory : Pr.IsTensorCategory k (toPr U k) where
  isBilinearCocontinuous_tensor :=
    ⟨fun X => ⟨inferInstance, inferInstance, tensorLeft_preservesColimits X⟩,
      fun Y => ⟨inferInstance, inferInstance, tensorRight_preservesColimits Y⟩⟩

end PrTensor

end BialgebraRep
