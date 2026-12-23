import Canon.RepresentationTheory.QuantumGroup.FusionCategory
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import Mathlib.CategoryTheory.GradedObject.Braiding
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.RingTheory.RootsOfUnity.Complex


open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

namespace QT.Witnesses.RepresentationTheory.QuantumGroup.FusionCategory

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory


noncomputable def discMap (c : ℝ) (z : Metric.closedBall (0 : ℂ) 1) : EuclideanHalfSpace 2 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![(z : ℂ).re + 2, (z : ℂ).im + c], by
    have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
    have h2 := Complex.abs_re_le_norm (z : ℂ)
    have h3 := neg_abs_le (z : ℂ).re
    simp
    linarith⟩

theorem discMap_zero (c : ℝ) (z : Metric.closedBall (0 : ℂ) 1) :
    (discMap c z).1 0 = (z : ℂ).re + 2 := rfl

theorem discMap_one (c : ℝ) (z : Metric.closedBall (0 : ℂ) 1) :
    (discMap c z).1 1 = (z : ℂ).im + c := rfl

theorem abs_im_le (z : Metric.closedBall (0 : ℂ) 1) : |(z : ℂ).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.mp z.2)

theorem continuous_discMap (c : ℝ) : Continuous (discMap c) := by
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (Complex.continuous_re.comp continuous_subtype_val).add continuous_const
  · exact (Complex.continuous_im.comp continuous_subtype_val).add continuous_const

theorem injective_discMap (c : ℝ) : Function.Injective (discMap c) := by
  intro z w h
  have h0 := congrArg (fun p : EuclideanHalfSpace 2 => p.1 0) h
  have h1 := congrArg (fun p : EuclideanHalfSpace 2 => p.1 1) h
  simp only [discMap_zero, discMap_one, add_left_inj] at h0 h1
  exact Subtype.ext (Complex.ext h0 h1)

instance : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)

instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

open scoped Manifold in
theorem mem_boundary_iff (p : EuclideanHalfSpace 2) :
    p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ p.1 0 = 0 := by
  change extChartAt (𝓡∂ 2) p p ∈ frontier (Set.range (𝓡∂ 2)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [eq_comm, chartAt_self_eq]

noncomputable def halfPlaneDiscs (n : ℕ) : DiscConfiguration (EuclideanHalfSpace 2) n where
  disc i := discMap (3 * (i : ℕ))
  isEmbedding i :=
    ((continuous_discMap _).isClosedEmbedding (injective_discMap _)).isEmbedding
  disjoint i j hij := by
    dsimp only
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have h := congrArg (fun p : EuclideanHalfSpace 2 => p.1 1) hw
    simp only [discMap_one] at h
    have hz := abs_le.mp (abs_im_le z)
    have hw' := abs_le.mp (abs_im_le w)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
      linarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
      linarith
  disjoint_boundary i := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ hb
    rw [mem_boundary_iff, discMap_zero] at hb
    have := (abs_le.mp ((Complex.abs_re_le_norm (z : ℂ)).trans (mem_closedBall_zero_iff.mp z.2))).1
    linarith

noncomputable def halfPlaneTwoDiscs : DiscConfiguration (EuclideanHalfSpace 2) 2 :=
  halfPlaneDiscs 2


universe w w'

section VecModel

variable {D : Type w} [Category.{w'} D] (e : FGModuleCat.{0} ℂ ≌ D)

abbrev VecModel : Type w := Monoidal.Transported e

abbrev dn : VecModel e ⥤ FGModuleCat.{0} ℂ := (Monoidal.equivalenceTransported e).inverse

noncomputable instance : Preadditive (VecModel e) :=
  .ofFullyFaithful (Monoidal.equivalenceTransported e).fullyFaithfulInverse

instance : (dn e).Additive :=
  (Monoidal.equivalenceTransported e).symm.fullyFaithfulFunctor.additive_ofFullyFaithful

instance : (dn e).IsEquivalence := (Monoidal.equivalenceTransported e).isEquivalence_inverse

instance : HasFiniteLimits (VecModel e) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (dn e)⟩

noncomputable instance : Abelian (VecModel e) := abelianOfEquivalence (dn e)

noncomputable instance homModule (X Y : VecModel e) : Module ℂ (X ⟶ Y) :=
  ((Monoidal.equivalenceTransported e).fullyFaithfulInverse.homEquiv (X := X) (Y := Y)).module ℂ

variable {e}

theorem dn_map_smul {X Y : VecModel e} (c : ℂ) (f : X ⟶ Y) :
    (dn e).map (c • f) = c • (dn e).map f :=
  (Monoidal.equivalenceTransported e).fullyFaithfulInverse.map_preimage _

theorem dn_map_injective {X Y : VecModel e} {f g : X ⟶ Y} (h : (dn e).map f = (dn e).map g) :
    f = g :=
  (Monoidal.equivalenceTransported e).fullyFaithfulInverse.map_injective h

variable (e)

noncomputable instance : Linear ℂ (VecModel e) where
  smul_comp _ _ _ _ _ _ := dn_map_injective (by
    rw [(dn e).map_comp, dn_map_smul, dn_map_smul, (dn e).map_comp, Linear.smul_comp])
  comp_smul _ _ _ _ _ _ := dn_map_injective (by
    rw [(dn e).map_comp, dn_map_smul, dn_map_smul, (dn e).map_comp, Linear.comp_smul])

open Functor.LaxMonoidal Functor.OplaxMonoidal in
instance : MonoidalPreadditive (VecModel e) where
  whiskerLeft_zero := dn_map_injective (by
    simp [Functor.Monoidal.map_whiskerLeft])
  zero_whiskerRight := dn_map_injective (by
    simp [Functor.Monoidal.map_whiskerRight])
  whiskerLeft_add _ _ := dn_map_injective (by
    simp [Functor.Monoidal.map_whiskerLeft, MonoidalPreadditive.whiskerLeft_add])
  add_whiskerRight _ _ := dn_map_injective (by
    simp [Functor.Monoidal.map_whiskerRight, MonoidalPreadditive.add_whiskerRight])

open Functor.LaxMonoidal Functor.OplaxMonoidal in
instance : MonoidalLinear ℂ (VecModel e) where
  whiskerLeft_smul _ _ _ _ _ := dn_map_injective (by
    simp [Functor.Monoidal.map_whiskerLeft, dn_map_smul, MonoidalLinear.whiskerLeft_smul])
  smul_whiskerRight _ _ _ _ _ := dn_map_injective (by
    simp [Functor.Monoidal.map_whiskerRight, dn_map_smul, MonoidalLinear.smul_whiskerRight])

noncomputable instance (X : VecModel e) : HasRightDual X where
  rightDual := e.functor.obj ((dn e).obj X)ᘁ
  exact :=
    letI : ExactPairing ((dn e).obj X) ((dn e).obj (e.functor.obj ((dn e).obj X)ᘁ)) :=
      exactPairingCongrRight (Y' := ((dn e).obj X)ᘁ) (e.unitIso.app ((dn e).obj X)ᘁ).symm
    ExactPairing.ofFullyFaithful (dn e) X (e.functor.obj ((dn e).obj X)ᘁ)

noncomputable instance : RightRigidCategory (VecModel e) where

noncomputable instance : RigidCategory (VecModel e) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

noncomputable instance : RibbonCategory (VecModel e) where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp
  twist_rightDual X := by simp

attribute [local instance] Abelian.hasFiniteBiproducts

section Vec

def homUnitEquiv (W : FGModuleCat.{0} ℂ) : (𝟙_ (FGModuleCat.{0} ℂ) ⟶ W) ≃ₗ[ℂ] W where
  toFun f := f.hom.hom (1 : ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ W w)
  left_inv _ := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul ℂ _))
  right_inv w := one_smul ℂ w

noncomputable def homBiproductEquiv {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [HasFiniteBiproducts C] {n : ℕ} (X : C) (S : Fin n → C) :
    (X ⟶ ⨁ S) ≃ₗ[ℂ] ((i : Fin n) → (X ⟶ S i)) where
  toFun g i := g ≫ biproduct.π S i
  map_add' f g := by funext i; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c f := by funext i; exact Linear.smul_comp _ _ _ _ _ _
  invFun h := biproduct.lift h
  left_inv g := biproduct.hom_ext _ _ fun i => by simp only [biproduct.lift_π]
  right_inv h := by funext i; simp only [biproduct.lift_π]

theorem injective_of_mono {X Y : FGModuleCat.{0} ℂ} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  let ι : FGModuleCat.of ℂ (LinearMap.ker f.hom.hom) ⟶ Y :=
    FGModuleCat.ofHom (LinearMap.ker f.hom.hom).subtype
  have h : ι ≫ f = 0 ≫ f := by
    ext z
    simp only [ι, Limits.zero_comp]
    exact z.2
  exact congrArg (fun g => g.hom.hom ⟨y, hy⟩) ((cancel_mono f).1 h)

theorem simple_unit : Simple (𝟙_ (FGModuleCat.{0} ℂ)) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h
      subst h
      have h1 := IsIso.inv_hom_id (0 : Y ⟶ 𝟙_ (FGModuleCat.{0} ℂ))
      rw [Limits.comp_zero] at h1
      exact one_ne_zero (α := ℂ) (congrArg (fun g => g.hom.hom (1 : ℂ)) h1.symm)
    · intro hf
      have hs : Function.Surjective f.hom.hom := by
        obtain ⟨y, hy⟩ : ∃ y, f.hom.hom y ≠ 0 := by
          by_contra! h
          exact hf (by ext y; exact h y)
        intro c
        let a : ℂ := f.hom.hom y
        have ha : a ≠ 0 := hy
        refine ⟨a⁻¹ • (show ℂ from c) • y, ?_⟩
        rw [map_smul, map_smul]
        change a⁻¹ * ((show ℂ from c) * a) = (show ℂ from c)
        rw [mul_comm (show ℂ from c), ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      let e := LinearEquiv.ofBijective f.hom.hom ⟨injective_of_mono f, hs⟩
      exact (e.toFGModuleCatIso).isIso_hom

theorem nonempty_iso_unit_of_simple (X : FGModuleCat.{0} ℂ) [Simple X] :
    Nonempty (X ≅ 𝟙_ (FGModuleCat.{0} ℂ)) := by
  have := simple_unit
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (by ext x; exact h x)
  let f : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ X x)
  have : Mono f := ⟨fun g h hgh => by
    ext y
    exact smul_left_injective ℂ hx (congrArg (fun u => u.hom.hom y) hgh)⟩
  have hf : f ≠ 0 := fun h =>
    hx ((one_smul ℂ x).symm.trans (congrArg (fun u => u.hom.hom (1 : ℂ)) h))
  have := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

theorem finrank_biproduct_unit (n : ℕ) :
    Module.finrank ℂ (⨁ fun _ : Fin n => 𝟙_ (FGModuleCat.{0} ℂ) : FGModuleCat.{0} ℂ) = n := by
  rw [← (homUnitEquiv _).finrank_eq, (homBiproductEquiv _ _).finrank_eq,
    (LinearEquiv.piCongrRight fun _ => homUnitEquiv (𝟙_ (FGModuleCat.{0} ℂ))).finrank_eq]
  exact Module.finrank_fin_fun ℂ

end Vec

section Fusion

noncomputable def dnEquiv (X Y : VecModel e) : (X ⟶ Y) ≃ₗ[ℂ] ((dn e).obj X ⟶ (dn e).obj Y) where
  toFun := (dn e).map
  map_add' _ _ := (dn e).map_add
  map_smul' := dn_map_smul
  invFun := (dn e).preimage
  left_inv _ := (dn e).preimage_map _
  right_inv _ := (dn e).map_preimage _


instance simple_unit_small : Simple (𝟙_ (VecModel e)) :=
  haveI := simple_unit
  (simple_obj_iff (dn e) (𝟙_ (VecModel e))).1
    (Simple.of_iso (Functor.Monoidal.εIso (dn e)).symm)

instance : IsFusionCategory ℂ (VecModel e) where
  finiteDimensional_hom X Y := Module.Finite.equiv (dnEquiv e X Y).symm
  exists_iso_biproduct_simple X := by
    refine ⟨Module.finrank ℂ ((dn e).obj X), fun _ => 𝟙_ _, fun _ => inferInstance, ⟨?_⟩⟩
    refine (dn e).preimageIso (?_ ≪≫ ((dn e).mapBiproduct _).symm)
    exact (LinearEquiv.ofFinrankEq ((dn e).obj X) _
      (finrank_biproduct_unit (Module.finrank ℂ ((dn e).obj X))).symm).toFGModuleCatIso ≪≫
      biproduct.mapIso fun _ => Functor.Monoidal.εIso (dn e)
  exists_simple_representatives :=
    ⟨1, fun _ => 𝟙_ _, fun X _ =>
      haveI := simple_obj (dn e) X
      ⟨0, ⟨(dn e).preimageIso ((nonempty_iso_unit_of_simple ((dn e).obj X)).some ≪≫
        Functor.Monoidal.εIso (dn e))⟩⟩⟩
  finrank_end_tensorUnit :=
    (((dnEquiv e (𝟙_ (VecModel e)) (𝟙_ (VecModel e))).trans
      (Linear.homCongr ℂ (Functor.Monoidal.εIso (dn e)) (Functor.Monoidal.εIso (dn e))).symm).trans
      (homUnitEquiv _)).finrank_eq.trans (Module.finrank_self ℂ)

end Fusion

end VecModel

noncomputable abbrev smallEquiv : FGModuleCat.{0} ℂ ≌ SmallModel.{0} (FGModuleCat.{0} ℂ) :=
  equivSmallModel _

abbrev SmallVec : Type := VecModel smallEquiv

abbrev bigEquiv : FGModuleCat.{0} ℂ ≌ AsSmall.{0} (FGModuleCat.{0} ℂ) := AsSmall.equiv

abbrev BigVec : Type 1 := VecModel bigEquiv

abbrev dnB : BigVec ⥤ FGModuleCat.{0} ℂ := dn bigEquiv

theorem dn_whiskerLeft (X : BigVec) {Y Z : BigVec} (f : Y ⟶ Z) :
    dnB.map (X ◁ f) = dnB.obj X ◁ dnB.map f := rfl

theorem dn_whiskerRight {Y Z : BigVec} (f : Y ⟶ Z) (X : BigVec) :
    dnB.map (f ▷ X) = dnB.map f ▷ dnB.obj X := rfl

attribute [local instance] Abelian.hasFiniteBiproducts

instance : IsAbsolutelySimple ℂ (𝟙_ BigVec) where
  surjective_algebraMap f := ⟨(homUnitEquiv _ (dnB.map f) : ℂ), dn_map_injective (by
    erw [Algebra.algebraMap_eq_smul_one, dn_map_smul]
    ext
    change (show ℂ from homUnitEquiv _ (dnB.map f)) • (1 : ℂ) = (dnB.map f).hom.hom (1 : ℂ)
    rw [smul_eq_mul, mul_one]; rfl)⟩

open Functor.LaxMonoidal Functor.OplaxMonoidal


theorem dn_coevaluation (X : BigVec) :
    dnB.map (η_ X Xᘁ) = ε dnB ≫ η_ (dnB.obj X) (dnB.obj X)ᘁ ≫ μ dnB _ _ := by
  refine (dnB.map_preimage _).trans ?_
  change ε dnB ≫ (η_ (dnB.obj X) (dnB.obj X)ᘁ ≫ dnB.obj X ◁ 𝟙 _) ≫ μ dnB _ _ = _
  rw [MonoidalCategory.whiskerLeft_id]
  rfl

theorem dn_evaluation (X : BigVec) :
    dnB.map (ε_ X Xᘁ) = δ dnB _ _ ≫ ε_ (dnB.obj X) (dnB.obj X)ᘁ ≫ η dnB := by
  refine (dnB.map_preimage _).trans ?_
  change δ dnB _ _ ≫ (𝟙 _ ▷ dnB.obj X ≫ ε_ (dnB.obj X) (dnB.obj X)ᘁ) ≫ η dnB = _
  rw [MonoidalCategory.id_whiskerRight]
  rfl

noncomputable def dimFG (V : FGModuleCat.{0} ℂ) : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ _ :=
  η_ V Vᘁ ≫ ((ρ_ V).inv ≫ V ◁ η_ Vᘁ (Vᘁ)ᘁ ≫ (α_ V Vᘁ (Vᘁ)ᘁ).inv ≫ (β_ V Vᘁ).hom ▷ (Vᘁ)ᘁ ≫
    ε_ V Vᘁ ▷ (Vᘁ)ᘁ ≫ (λ_ (Vᘁ)ᘁ).hom) ▷ Vᘁ ≫ ε_ Vᘁ (Vᘁ)ᘁ

theorem dn_μ (X Y : BigVec) : μ dnB X Y = 𝟙 _ := rfl
theorem dn_δ (X Y : BigVec) : δ dnB X Y = 𝟙 _ := rfl
theorem dn_ε : ε dnB = 𝟙 _ := rfl
theorem dn_η : η dnB = 𝟙 _ := rfl
theorem dn_braiding (X Y : BigVec) : dnB.map (β_ X Y).hom = (β_ (dnB.obj X) (dnB.obj Y)).hom :=
  rfl
theorem dn_associator_inv (X Y Z : BigVec) :
    dnB.map (α_ X Y Z).inv = (α_ (dnB.obj X) (dnB.obj Y) (dnB.obj Z)).inv := by
  rw [Functor.Monoidal.map_associator_inv, dn_μ, dn_δ, dn_δ]
  erw [Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
theorem dn_leftUnitor (X : BigVec) : dnB.map (λ_ X).hom = (λ_ (dnB.obj X)).hom := by
  rw [Functor.Monoidal.map_leftUnitor, dn_η, dn_δ]
  erw [Category.id_comp, MonoidalCategory.id_whiskerRight, Category.id_comp]
theorem dn_rightUnitor_inv (X : BigVec) : dnB.map (ρ_ X).inv = (ρ_ (dnB.obj X)).inv := by
  rw [Functor.Monoidal.map_rightUnitor_inv, dn_ε, dn_μ]
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

theorem dn_dim (X : BigVec) : dnB.map (RibbonCategory.dim X) = dimFG (dnB.obj X) := by
  simp only [RibbonCategory.dim, RibbonCategory.canonicalPivotal, Functor.map_comp,
    dn_whiskerLeft, dn_whiskerRight, dn_coevaluation, dn_evaluation, dn_associator_inv,
    dn_leftUnitor, dn_rightUnitor_inv, dn_braiding, dn_ε, dn_η, dimFG]
  rfl

noncomputable def pivFG (V : FGModuleCat.{0} ℂ) : V ⟶ (Vᘁ)ᘁ :=
  (ρ_ V).inv ≫ V ◁ η_ Vᘁ (Vᘁ)ᘁ ≫ (α_ V Vᘁ (Vᘁ)ᘁ).inv ≫ (β_ V Vᘁ).hom ▷ (Vᘁ)ᘁ ≫
    ε_ V Vᘁ ▷ (Vᘁ)ᘁ ≫ (λ_ (Vᘁ)ᘁ).hom

theorem pivFG_apply (V : FGModuleCat.{0} ℂ) (v : V) :
    (pivFG V).hom.hom v =
      ∑ j, (Module.Basis.ofVectorSpace ℂ (Module.Dual ℂ V) j) v •
        (Module.Basis.ofVectorSpace ℂ (Module.Dual ℂ V)).coord j := by
  show TensorProduct.lid ℂ _ (LinearMap.rTensor _ (contractLeft ℂ V)
    (LinearMap.rTensor _ (TensorProduct.comm ℂ V (Module.Dual ℂ V)).toLinearMap
      ((TensorProduct.assoc ℂ V (Module.Dual ℂ V) (Module.Dual ℂ (Module.Dual ℂ V))).symm
        (v ⊗ₜ[ℂ] coevaluation ℂ (Module.Dual ℂ V) (1 : ℂ))))) = _
  rw [coevaluation_apply_one, TensorProduct.tmul_sum]
  simp only [map_sum, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, contractLeft_apply, TensorProduct.lid_tmul]

noncomputable def pivLin (V : FGModuleCat.{0} ℂ) : V →ₗ[ℂ] Module.Dual ℂ (Module.Dual ℂ V) :=
  (pivFG V).hom.hom

theorem dimFG_apply (V : FGModuleCat.{0} ℂ) :
    (show ℂ from (dimFG V).hom.hom (1 : ℂ)) = Module.finrank ℂ V := by
  show contractLeft ℂ (Module.Dual ℂ V) (LinearMap.rTensor (Module.Dual ℂ V) (pivLin V)
    (coevaluation ℂ V (1 : ℂ))) = _
  have hp : ∀ v, pivLin V v = _ := pivFG_apply V
  rw [coevaluation_apply_one]
  simp only [map_sum, LinearMap.rTensor_tmul, contractLeft_apply, hp, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  have key : ∀ i, ∑ j, (Module.Basis.ofVectorSpace ℂ (Module.Dual ℂ V) j)
      (Module.Basis.ofVectorSpace ℂ V i) *
      (Module.Basis.ofVectorSpace ℂ (Module.Dual ℂ V)).coord j
        ((Module.Basis.ofVectorSpace ℂ V).coord i) = 1 := by
    intro i
    set b := Module.Basis.ofVectorSpace ℂ V
    set f := Module.Basis.ofVectorSpace ℂ (Module.Dual ℂ V)
    have h := congrArg (fun φ : Module.Dual ℂ V => φ (b i)) (f.sum_repr (b.coord i))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by rw [Module.Basis.coord_apply, mul_comm]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace ℂ V)]

theorem homUnitEquiv_algebraMap (c : ℂ) :
    homUnitEquiv _ (dnB.map (algebraMap ℂ (End (𝟙_ BigVec)) c)) = c := by
  change homUnitEquiv _ (dnB.map (c • 𝟙 (𝟙_ BigVec))) = c
  refine (congrArg (homUnitEquiv _) (dn_map_smul c (𝟙 (𝟙_ BigVec)))).trans ?_
  change c * 1 = c
  rw [mul_one]

theorem scalar_eq (f : 𝟙_ BigVec ⟶ 𝟙_ BigVec) :
    IsAbsolutelySimple.scalar ℂ f = homUnitEquiv _ (dnB.map f) := by
  have h := Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ BigVec) f)
  rw [IsAbsolutelySimple.scalar]
  conv_rhs => rw [← h]
  rw [homUnitEquiv_algebraMap]

theorem qdim_unit : RibbonCategory.qdim ℂ (𝟙_ BigVec) = 1 := by
  rw [RibbonCategory.qdim, scalar_eq]
  erw [dn_dim]
  refine (dimFG_apply _).trans ?_
  exact_mod_cast Module.finrank_self ℂ

theorem nonempty_iso_unit {D : Type w} [Category.{w'} D] (e : FGModuleCat.{0} ℂ ≌ D)
    (X : VecModel e) [Simple X] : Nonempty (X ≅ 𝟙_ (VecModel e)) :=
  haveI := simple_obj (dn e) X
  ⟨(dn e).preimageIso ((nonempty_iso_unit_of_simple ((dn e).obj X)).some ≪≫
    Functor.Monoidal.εIso (dn e))⟩


noncomputable def zeta8 : ℂˣ :=
  ((Complex.isPrimitiveRoot_exp 8 (by norm_num)).isUnit (by norm_num)).unit

theorem isPrimitiveRoot_zeta8_pow_four : IsPrimitiveRoot (zeta8 ^ 4) (0 + 2) := by
  rw [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val]
  have h := (Complex.isPrimitiveRoot_exp 8 (by norm_num)).pow_of_dvd (p := 4) (by norm_num)
    (by norm_num)
  exact h

section GradedVec

open GradedObject.Monoidal

variable (G : Type) [CommGroup G] [Finite G]

noncomputable instance gradedSymmetric : SymmetricCategory (GrFGModuleCat ℂ G) := by
  classical exact GradedObject.symmetricCategory

variable {G}

open Classical in
noncomputable def sing (a : Additive G) : GrFGModuleCat ℂ G :=
  (GradedObject.single a).obj (𝟙_ (FGModuleCat.{0} ℂ))

theorem finrank_eq_zero_of_isZero {V : FGModuleCat.{0} ℂ} (h : IsZero V) :
    Module.finrank ℂ V = 0 := by
  have hV (x : V) : x = 0 := by
    simpa using congrArg (fun f : V ⟶ V => f.hom.hom x) (h.eq_of_src (𝟙 V) 0)
  haveI : Subsingleton V := ⟨fun x y => (hV x).trans (hV y).symm⟩
  exact Module.finrank_zero_of_subsingleton

theorem finrank_unit : Module.finrank ℂ (𝟙_ (FGModuleCat.{0} ℂ)) = 1 :=
  Module.finrank_self ℂ

theorem finrank_tensor (V W : FGModuleCat.{0} ℂ) :
    Module.finrank ℂ (V ⊗ W : FGModuleCat.{0} ℂ) = Module.finrank ℂ V * Module.finrank ℂ W :=
  Module.finrank_tensorProduct

open Classical in
theorem finrank_sing (a i : Additive G) :
    Module.finrank ℂ (sing a i) = if i = a then 1 else 0 := by
  unfold sing
  split_ifs with h
  · subst h
    rw [(FGModuleCat.isoToLinearEquiv (GradedObject.singleObjApplyIso i _)).finrank_eq]
    exact finrank_unit
  · exact finrank_eq_zero_of_isZero (GradedObject.isInitialSingleObjApply _ _ _ h).isZero

theorem nonempty_iso_of_finrank {X Y : GrFGModuleCat ℂ G}
    (h : ∀ i, Module.finrank ℂ (X i) = Module.finrank ℂ (Y i)) : Nonempty (X ≅ Y) :=
  ⟨GradedObject.isoMk _ _ fun i => (LinearEquiv.ofFinrankEq _ _ (h i)).toFGModuleCatIso⟩

instance (i : Additive G) :
    (GradedObject.eval i : GrFGModuleCat ℂ G ⥤ FGModuleCat.{0} ℂ).Additive where
  map_add := rfl

noncomputable def homBiproductEquiv' {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [HasFiniteBiproducts C] {J : Type} [Fintype J] (X : C) (S : J → C) :
    (X ⟶ ⨁ S) ≃ₗ[ℂ] ((j : J) → (X ⟶ S j)) where
  toFun g j := g ≫ biproduct.π S j
  map_add' f g := by funext j; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c f := by funext j; exact Linear.smul_comp _ _ _ _ _ _
  invFun h := biproduct.lift h
  left_inv g := biproduct.hom_ext _ _ fun j => by simp only [biproduct.lift_π]
  right_inv h := by funext j; simp only [biproduct.lift_π]

theorem finrank_biproduct {J : Type} [Fintype J] (T : J → FGModuleCat.{0} ℂ) :
    Module.finrank ℂ (⨁ T : FGModuleCat.{0} ℂ) = ∑ j, Module.finrank ℂ (T j) := by
  rw [← (homUnitEquiv _).finrank_eq, (homBiproductEquiv' _ _).finrank_eq,
    Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun j _ => (homUnitEquiv _).finrank_eq

theorem finrank_coproduct {J : Type} [Fintype J] (T : J → FGModuleCat.{0} ℂ) [HasCoproduct T] :
    Module.finrank ℂ (∐ T : FGModuleCat.{0} ℂ) = ∑ j, Module.finrank ℂ (T j) := by
  rw [← finrank_biproduct, (FGModuleCat.isoToLinearEquiv (biproduct.isoCoproduct T)).finrank_eq]

theorem finrank_biproduct_apply {J : Type} [Fintype J] (S : J → GrFGModuleCat ℂ G)
    (i : Additive G) : Module.finrank ℂ ((⨁ S) i) = ∑ j, Module.finrank ℂ (S j i) := by
  exact (FGModuleCat.isoToLinearEquiv ((GradedObject.eval i).mapBiproduct S)).finrank_eq.trans
    (finrank_biproduct _)

theorem exists_iso_biproduct_sing [Fintype G] (X : GrFGModuleCat ℂ G) :
    ∃ (n : ℕ) (g : Fin n → Additive G), Nonempty (X ≅ ⨁ fun j => sing (g j)) := by
  classical
  let eσ := Fintype.equivFin (Σ a : Additive G, Fin (Module.finrank ℂ (X a)))
  refine ⟨_, fun j => (eσ.symm j).1, nonempty_iso_of_finrank fun i => ?_⟩
  rw [finrank_biproduct_apply]
  refine Eq.trans ?_ (Equiv.sum_comp eσ.symm fun p => Module.finrank ℂ (sing p.1 i)).symm
  rw [Fintype.sum_sigma]
  simp [finrank_sing]

theorem mono_apply {X Y : GrFGModuleCat ℂ G} (f : X ⟶ Y) [Mono f] (i : Additive G) :
    Mono (f i) := by
  have : Mono ((piEquivalenceFunctorDiscrete (Additive G) (FGModuleCat.{0} ℂ)).functor.map f) :=
    inferInstance
  exact (NatTrans.mono_iff_mono_app _).1 this ⟨i⟩

theorem isZero_of_finrank {V : FGModuleCat.{0} ℂ} (h : Module.finrank ℂ V = 0) : IsZero V := by
  have := Module.finrank_zero_iff.mp h
  exact (IsZero.iff_id_eq_zero V).2 (by ext x; exact Subsingleton.elim _ _)

instance simple_sing (a : Additive G) : Simple (sing a) where
  mono_isIso_iff_nonzero {Y} f _ := by
    classical
    constructor
    · intro _ h0
      subst h0
      have h1 := IsIso.inv_hom_id (0 : Y ⟶ sing a)
      rw [comp_zero] at h1
      replace h1 := h1.symm
      have h2 := finrank_eq_zero_of_isZero
        ((GradedObject.eval a).map_isZero ((IsZero.iff_id_eq_zero _).2 h1))
      change Module.finrank ℂ (sing a a) = 0 at h2
      rw [finrank_sing, if_pos rfl] at h2
      exact one_ne_zero h2
    · intro hf
      have hfa : f a ≠ 0 := by
        intro h
        refine hf (GradedObject.hom_ext _ _ fun i => ?_)
        by_cases hi : i = a
        · subst hi; exact h
        · exact (isZero_of_finrank (by rw [finrank_sing, if_neg hi])).eq_of_tgt _ _
      haveI (i : Additive G) : IsIso (f i) := by
        have hm := mono_apply f i
        by_cases hi : i = a
        · subst hi
          have hinj := injective_of_mono (f i)
          obtain ⟨y, hy⟩ : ∃ y, (f i).hom.hom y ≠ 0 := by
            by_contra! h
            exact hfa (by ext y; exact h y)
          have h1 : Module.finrank ℂ (sing i i) = 1 := by rw [finrank_sing, if_pos rfl]
          have hs : Function.Surjective (f i).hom.hom := fun w => by
            obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hy).1 h1 w
            exact ⟨c • y, by rw [map_smul, hc]⟩
          exact (LinearEquiv.ofBijective (f i).hom.hom ⟨hinj, hs⟩).toFGModuleCatIso.isIso_hom
        · have hz := isZero_of_finrank (V := sing a i) (by rw [finrank_sing, if_neg hi])
          have hY := IsZero.of_mono (f i) hz
          exact ⟨⟨0, hY.eq_of_src _ _, hz.eq_of_src _ _⟩⟩
      exact GradedObject.isIso_of_isIso_apply f

theorem exists_iso_sing_of_simple [Fintype G] (X : GrFGModuleCat ℂ G) [Simple X] :
    ∃ a, Nonempty (X ≅ sing a) := by
  obtain ⟨n, g, ⟨u⟩⟩ := exists_iso_biproduct_sing X
  cases n with
  | zero =>
    have h0 : u.inv = 0 := biproduct.hom_ext' _ _ fun j => j.elim0
    exact absurd (by rw [← u.hom_inv_id, h0, comp_zero]) (id_nonzero X)
  | succ n =>
    refine ⟨g 0, ⟨?_⟩⟩
    have hne : u.hom ≫ biproduct.π (fun j => sing (g j)) 0 ≠ 0 := by
      intro h
      have h1 : biproduct.ι (fun j => sing (g j)) 0 ≫ u.inv ≫ u.hom ≫
          biproduct.π (fun j => sing (g j)) 0 = 𝟙 _ := by simp
      rw [h, comp_zero, comp_zero] at h1
      exact id_nonzero _ h1.symm
    haveI := isIso_of_hom_simple hne
    exact asIso (u.hom ≫ biproduct.π (fun j => sing (g j)) 0)

theorem eq_of_iso_sing {a b : Additive G} (u : sing a ≅ sing b) : a = b := by
  classical
  have h := (FGModuleCat.isoToLinearEquiv ((GradedObject.eval a).mapIso u)).finrank_eq
  change Module.finrank ℂ (sing a a) = Module.finrank ℂ (sing b a) at h
  rw [finrank_sing, finrank_sing, if_pos rfl] at h
  by_contra hab
  rw [if_neg hab] at h
  exact one_ne_zero h

instance (X Y : GrFGModuleCat ℂ G) : Module.Finite ℂ (X ⟶ Y) :=
  inferInstanceAs (Module.Finite ℂ (∀ i, X i ⟶ Y i))

theorem finrank_end_unit [Fintype G] :
    Module.finrank ℂ (𝟙_ (GrFGModuleCat ℂ G) ⟶ 𝟙_ (GrFGModuleCat ℂ G)) = 1 := by
  classical
  change Module.finrank ℂ (∀ i, (𝟙_ (GrFGModuleCat ℂ G) : GrFGModuleCat ℂ G) i ⟶
    (𝟙_ (GrFGModuleCat ℂ G) : GrFGModuleCat ℂ G) i) = 1
  rw [Module.finrank_pi_fintype, Finset.sum_eq_single (0 : Additive G)]
  · exact (Linear.homCongr ℂ (tensorUnit₀ (I := Additive G) (C := FGModuleCat.{0} ℂ))
      tensorUnit₀).finrank_eq.trans ((homUnitEquiv _).finrank_eq.trans finrank_unit)
  · intro i _ hi
    haveI : Subsingleton ((𝟙_ (GrFGModuleCat ℂ G) : GrFGModuleCat ℂ G) i ⟶
        (𝟙_ (GrFGModuleCat ℂ G) : GrFGModuleCat ℂ G) i) :=
      ⟨fun f g => (isInitialTensorUnitApply (C := FGModuleCat.{0} ℂ) i hi).hom_ext f g⟩
    exact Module.finrank_zero_of_subsingleton
  · intro h
    exact absurd (Finset.mem_univ _) h

open Classical in
theorem finrank_tensor_sing (a b k : Additive G) :
    Module.finrank ℂ ((sing a ⊗ sing b : GrFGModuleCat ℂ G) k) =
      if k = a + b then 1 else 0 := by
  haveI : Fintype ((fun p : Additive G × Additive G => p.1 + p.2) ⁻¹' {k}) := Fintype.ofFinite _
  have hsum (q : ((fun p : Additive G × Additive G => p.1 + p.2) ⁻¹' {k})) :
      Module.finrank ℂ ((sing a q.1.1 ⊗ sing b q.1.2 : FGModuleCat.{0} ℂ)) =
        (if q.1.1 = a then 1 else 0) * (if q.1.2 = b then 1 else 0) := by
    rw [finrank_tensor, finrank_sing, finrank_sing]
  refine (finrank_coproduct _).trans ((Finset.sum_congr rfl fun q _ => hsum q).trans ?_)
  split_ifs with hk
  · rw [Fintype.sum_eq_single ⟨(a, b), by simp [hk]⟩]
    · simp
    · rintro ⟨⟨i, j⟩, hij⟩ hne
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hne
      by_cases hi : i = a
      · simp [hi, show j ≠ b from fun hj => hne ⟨hi, hj⟩]
      · simp [hi]
  · refine Finset.sum_eq_zero fun ⟨⟨i, j⟩, hij⟩ _ => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hij
    by_cases hi : i = a
    · have hj : j ≠ b := fun hj => hk (by rw [← hij, hi, hj])
      simp [hi, hj]
    · simp [hi]

noncomputable def singTensorIso (a b : Additive G) : sing a ⊗ sing b ≅ sing (a + b) :=
  (nonempty_iso_of_finrank fun k => by
    classical
    rw [finrank_tensor_sing, finrank_sing]).some

theorem braiding_self_of_iso {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {V W : C} (u : V ≅ W) (hW : (β_ W W).hom = 𝟙 _) : (β_ V V).hom = 𝟙 _ := by
  have h := BraidedCategory.braiding_naturality u.hom u.hom
  rw [hW, Category.comp_id] at h
  exact (cancel_mono (u.hom ⊗ₘ u.hom)).1 (by rw [Category.id_comp]; exact h.symm)

theorem braiding_unit_self {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]

theorem isZero_tensor_left {V : FGModuleCat.{0} ℂ} (h : IsZero V) (W : FGModuleCat.{0} ℂ) :
    IsZero (V ⊗ W) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_tensorHom_id, h.eq_of_src (𝟙 V) 0,
    MonoidalPreadditive.zero_tensor]

theorem isZero_tensor_right (V : FGModuleCat.{0} ℂ) {W : FGModuleCat.{0} ℂ} (h : IsZero W) :
    IsZero (V ⊗ W) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_tensorHom_id, h.eq_of_src (𝟙 W) 0,
    MonoidalPreadditive.tensor_zero]

theorem braiding_sing_self (a : Additive G) : (β_ (sing a) (sing a)).hom = 𝟙 _ := by
  classical
  refine GradedObject.hom_ext _ _ fun k => tensorObj_ext _ _ fun i j h => ?_
  change ιTensorObj (sing a) (sing a) i j k h ≫ tensorObjDesc _ = _
  rw [ι_tensorObjDesc]
  by_cases hij : i = a ∧ j = a
  · obtain ⟨rfl, rfl⟩ := hij
    rw [braiding_self_of_iso (V := sing j j) (GradedObject.singleObjApplyIso j _)
      braiding_unit_self]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · refine IsZero.eq_of_src ?_ _ _
    by_cases hi : i = a
    · exact isZero_tensor_right _ (isZero_of_finrank (by
        rw [finrank_sing, if_neg fun hj => hij ⟨hi, hj⟩]))
    · exact isZero_tensor_left (isZero_of_finrank (by rw [finrank_sing, if_neg hi])) _

noncomputable def charAct (χ : Additive G → ℂ) (X : GrFGModuleCat ℂ G) : X ⟶ X :=
  fun i => χ i • 𝟙 (X i)

variable (χ : Additive G → ℂ)

theorem charAct_naturality {X Y : GrFGModuleCat ℂ G} (f : X ⟶ Y) :
    f ≫ charAct χ Y = charAct χ X ≫ f :=
  GradedObject.hom_ext _ _ fun i => by
    change f i ≫ (χ i • 𝟙 (Y i)) = (χ i • 𝟙 (X i)) ≫ f i
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

theorem charAct_of_iso {X Y : GrFGModuleCat ℂ G} (u : X ≅ Y) (c : ℂ)
    (h : charAct χ X = c • 𝟙 X) : charAct χ Y = c • 𝟙 Y :=
  (cancel_epi u.hom).1 (by
    rw [charAct_naturality, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.comp_id])

theorem charAct_sing (a : Additive G) : charAct χ (sing a) = χ a • 𝟙 (sing a) := by
  classical
  refine GradedObject.hom_ext _ _ fun i => ?_
  change χ i • 𝟙 (sing a i) = χ a • 𝟙 (sing a i)
  by_cases hi : i = a
  · rw [hi]
  · exact (isZero_of_finrank (by rw [finrank_sing, if_neg hi])).eq_of_src _ _

theorem charAct_unit (h0 : χ 0 = 1) : charAct χ (𝟙_ (GrFGModuleCat ℂ G)) = 𝟙 _ := by
  classical
  refine GradedObject.hom_ext _ _ fun i => ?_
  change χ i • 𝟙 _ = 𝟙 _
  by_cases hi : i = 0
  · rw [hi, h0, one_smul]
  · exact (isInitialTensorUnitApply (C := FGModuleCat.{0} ℂ) i hi).hom_ext _ _

theorem charAct_tensor (hmul : ∀ a b, χ (a + b) = χ a * χ b) (X Y : GrFGModuleCat ℂ G) :
    charAct χ (X ⊗ Y) = charAct χ X ⊗ₘ charAct χ Y := by
  refine GradedObject.hom_ext _ _ fun k => tensorObj_ext _ _ fun i j h => ?_
  change ιTensorObj X Y i j k h ≫ (χ k • 𝟙 _) =
    ιTensorObj X Y i j k h ≫ GradedObject.Monoidal.tensorHom (charAct χ X) (charAct χ Y) k
  rw [ι_tensorHom]
  change _ = ((χ i • 𝟙 (X i)) ⊗ₘ (χ j • 𝟙 (Y j))) ≫ _
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, MonoidalCategory.id_whiskerRight,
    MonoidalCategory.whiskerLeft_id]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, Category.comp_id]
  congr 1
  rw [← h, hmul]
  try ring

theorem charAct_comp_self (hχ : ∀ a, χ a * χ a = 1) (X : GrFGModuleCat ℂ G) :
    charAct χ X ≫ charAct χ X = 𝟙 X :=
  GradedObject.hom_ext _ _ fun i => by
    change (χ i • 𝟙 (X i)) ≫ (χ i • 𝟙 (X i)) = 𝟙 (X i)
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, hχ, one_smul]

end GradedVec


section GModel

variable {G : Type} [CommGroup G] [Finite G] {D : Type} [Category.{0} D]
  (e : GrFGModuleCat ℂ G ≌ D)

abbrev GModel : Type := Monoidal.Transported e

noncomputable abbrev gdn : GModel e ⥤ GrFGModuleCat ℂ G :=
  (Monoidal.equivalenceTransported e).inverse

noncomputable abbrev gup : GrFGModuleCat ℂ G ⥤ GModel e :=
  (Monoidal.equivalenceTransported e).functor

noncomputable abbrev gunit (s : GrFGModuleCat ℂ G) : s ≅ (gdn e).obj ((gup e).obj s) :=
  (Monoidal.equivalenceTransported e).unitIso.app s

noncomputable instance : Preadditive (GModel e) :=
  .ofFullyFaithful (Monoidal.equivalenceTransported e).fullyFaithfulInverse

instance : (gdn e).Additive :=
  (Monoidal.equivalenceTransported e).symm.fullyFaithfulFunctor.additive_ofFullyFaithful

instance : (gdn e).IsEquivalence := (Monoidal.equivalenceTransported e).isEquivalence_inverse

instance : HasFiniteLimits (GModel e) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (gdn e)⟩

noncomputable instance : Abelian (GModel e) := abelianOfEquivalence (gdn e)

noncomputable instance ghomModule (X Y : GModel e) : Module ℂ (X ⟶ Y) :=
  ((Monoidal.equivalenceTransported e).fullyFaithfulInverse.homEquiv (X := X) (Y := Y)).module ℂ

variable {e}

theorem gdn_map_smul {X Y : GModel e} (c : ℂ) (f : X ⟶ Y) :
    (gdn e).map (c • f) = c • (gdn e).map f :=
  (Monoidal.equivalenceTransported e).fullyFaithfulInverse.map_preimage _

theorem gdn_map_injective {X Y : GModel e} {f g : X ⟶ Y} (h : (gdn e).map f = (gdn e).map g) :
    f = g :=
  (Monoidal.equivalenceTransported e).fullyFaithfulInverse.map_injective h

variable (e)

noncomputable instance : Linear ℂ (GModel e) where
  smul_comp _ _ _ _ _ _ := gdn_map_injective (by
    rw [(gdn e).map_comp, gdn_map_smul, gdn_map_smul, (gdn e).map_comp, Linear.smul_comp])
  comp_smul _ _ _ _ _ _ := gdn_map_injective (by
    rw [(gdn e).map_comp, gdn_map_smul, gdn_map_smul, (gdn e).map_comp, Linear.comp_smul])

instance : MonoidalPreadditive (GModel e) where
  whiskerLeft_zero := gdn_map_injective (by
    rw [Functor.Monoidal.map_whiskerLeft, Functor.map_zero, MonoidalPreadditive.whiskerLeft_zero,
      zero_comp, comp_zero, Functor.map_zero])
  zero_whiskerRight := gdn_map_injective (by
    rw [Functor.Monoidal.map_whiskerRight, Functor.map_zero,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, Functor.map_zero])
  whiskerLeft_add f g := gdn_map_injective (by
    rw [Functor.map_add, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerLeft, Functor.map_add, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add])
  add_whiskerRight f g := gdn_map_injective (by
    rw [Functor.map_add, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_whiskerRight, Functor.map_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add])

instance : MonoidalLinear ℂ (GModel e) where
  whiskerLeft_smul X _ _ r f := gdn_map_injective (by
    rw [gdn_map_smul, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft,
      gdn_map_smul, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul])
  smul_whiskerRight r _ _ f X := gdn_map_injective (by
    rw [gdn_map_smul, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight,
      gdn_map_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul])

noncomputable instance (X : GModel e) : HasRightDual X where
  rightDual := e.functor.obj ((gdn e).obj X)ᘁ
  exact :=
    letI : ExactPairing ((gdn e).obj X) ((gdn e).obj (e.functor.obj ((gdn e).obj X)ᘁ)) :=
      exactPairingCongrRight (Y' := ((gdn e).obj X)ᘁ) (e.unitIso.app ((gdn e).obj X)ᘁ).symm
    ExactPairing.ofFullyFaithful (gdn e) X (e.functor.obj ((gdn e).obj X)ᘁ)

noncomputable instance : RightRigidCategory (GModel e) where

noncomputable instance : RigidCategory (GModel e) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

noncomputable instance : RibbonCategory (GModel e) where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp
  twist_rightDual X := by simp

noncomputable def gdnEquiv (X Y : GModel e) :
    (X ⟶ Y) ≃ₗ[ℂ] ((gdn e).obj X ⟶ (gdn e).obj Y) where
  toFun := (gdn e).map
  map_add' _ _ := (gdn e).map_add
  map_smul' := gdn_map_smul
  invFun := (gdn e).preimage
  left_inv _ := (gdn e).preimage_map _
  right_inv _ := (gdn e).map_preimage _

instance simple_gup_sing (a : Additive G) : Simple ((gup e).obj (sing a)) :=
  (simple_obj_iff (gdn e) _).1 (Simple.of_iso (gunit e (sing a)).symm)

instance [Fintype G] : IsFusionCategory ℂ (GModel e) where
  finiteDimensional_hom X Y := Module.Finite.equiv (gdnEquiv e X Y).symm
  exists_iso_biproduct_simple X := by
    obtain ⟨n, g, ⟨u⟩⟩ := exists_iso_biproduct_sing ((gdn e).obj X)
    refine ⟨n, fun j => (gup e).obj (sing (g j)), fun j => inferInstance, ⟨?_⟩⟩
    exact (gdn e).preimageIso (u ≪≫ biproduct.mapIso (fun j => gunit e (sing (g j))) ≪≫
      ((gdn e).mapBiproduct _).symm)
  exists_simple_representatives := by
    refine ⟨Fintype.card (Additive G),
      fun j => (gup e).obj (sing ((Fintype.equivFin _).symm j)), fun X _ => ?_⟩
    haveI := simple_obj (gdn e) X
    obtain ⟨a, ⟨u⟩⟩ := exists_iso_sing_of_simple ((gdn e).obj X)
    refine ⟨Fintype.equivFin _ a, ⟨(gdn e).preimageIso (u ≪≫ gunit e (sing a)) ≪≫
      eqToIso ?_⟩⟩
    dsimp only
    rw [Equiv.symm_apply_apply]
  finrank_end_tensorUnit :=
    (((gdnEquiv e (𝟙_ (GModel e)) (𝟙_ (GModel e))).trans
      (Linear.homCongr ℂ (Functor.Monoidal.εIso (gdn e))
        (Functor.Monoidal.εIso (gdn e))).symm)).finrank_eq.trans finrank_end_unit

open Functor.LaxMonoidal Functor.OplaxMonoidal in
theorem braiding_gup_sing (a : Additive G) :
    (β_ ((gup e).obj (sing a)) ((gup e).obj (sing a))).hom = 𝟙 _ := by
  refine gdn_map_injective ?_
  rw [Functor.map_braiding, braiding_self_of_iso (gunit e (sing a)).symm (braiding_sing_self _),
    Category.id_comp, Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id]

noncomputable def modelChar (χ : Additive G → ℂ) (hχ : ∀ a, χ a * χ a = 1) :
    𝟭 (GModel e) ≅ 𝟭 (GModel e) :=
  NatIso.ofComponents
    (fun X => (gdn e).preimageIso
      { hom := charAct χ ((gdn e).obj X)
        inv := charAct χ ((gdn e).obj X)
        hom_inv_id := charAct_comp_self χ hχ _
        inv_hom_id := charAct_comp_self χ hχ _ })
    (fun f => gdn_map_injective (by
      simp only [Functor.id_map, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
      exact charAct_naturality χ _))

theorem gdn_modelChar_app (χ : Additive G → ℂ) (hχ : ∀ a, χ a * χ a = 1) (X : GModel e) :
    (gdn e).map ((modelChar e χ hχ).hom.app X) = charAct χ ((gdn e).obj X) :=
  (gdn e).map_preimage _

theorem modelChar_app_sing (χ : Additive G → ℂ) (hχ : ∀ a, χ a * χ a = 1) (a : Additive G) :
    (modelChar e χ hχ).hom.app ((gup e).obj (sing a)) = χ a • 𝟙 _ := by
  refine gdn_map_injective ?_
  rw [gdn_modelChar_app, gdn_map_smul, CategoryTheory.Functor.map_id]
  exact charAct_of_iso χ (gunit e (sing a)) (χ a) (charAct_sing χ a)

open Functor.LaxMonoidal Functor.OplaxMonoidal in
theorem isMonoidal_modelChar (χ : Additive G → ℂ) (hχ : ∀ a, χ a * χ a = 1) (h0 : χ 0 = 1)
    (hmul : ∀ a b, χ (a + b) = χ a * χ b) : NatTrans.IsMonoidal (modelChar e χ hχ).hom where
  unit := by
    refine gdn_map_injective ?_
    simp only [Functor.LaxMonoidal.id_ε, Category.id_comp, gdn_modelChar_app, Functor.id_obj]
    rw [charAct_of_iso χ (Functor.Monoidal.εIso (gdn e)) 1 (by rw [charAct_unit χ h0, one_smul]),
      one_smul, CategoryTheory.Functor.map_id]
  tensor X Y := by
    refine gdn_map_injective ?_
    simp only [Functor.LaxMonoidal.id_μ, Category.id_comp, Category.comp_id, Functor.id_obj]
    rw [gdn_modelChar_app, Functor.Monoidal.map_tensor, gdn_modelChar_app, gdn_modelChar_app,
      ← charAct_tensor χ hmul, ← charAct_naturality, Functor.Monoidal.δ_μ_assoc]

end GModel


noncomputable abbrev z2Equiv : GrFGModuleCat ℂ (Multiplicative (ZMod 2)) ≌
    (Additive (Multiplicative (ZMod 2)) → SmallModel.{0} (FGModuleCat.{0} ℂ)) :=
  Equivalence.pi fun _ => equivSmallModel _

abbrev VecZ2 : Type := GModel z2Equiv

def deg (g : ZMod 2) : Additive (Multiplicative (ZMod 2)) := Additive.ofMul (Multiplicative.ofAdd g)

noncomputable abbrev z2Obj (g : ZMod 2) : VecZ2 := (gup z2Equiv).obj (sing (deg g))

theorem zmodTwo_eq (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

noncomputable def signChar : AddChar (ZMod 2) ℂ where
  toFun x := if x = 0 then 1 else -1
  map_zero_eq_one' := if_pos rfl
  map_add_eq_mul' a b := by
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rcases zmodTwo_eq a with rfl | rfl <;> rcases zmodTwo_eq b with rfl | rfl <;> simp [h1, h2]

theorem signChar_apply (x : ZMod 2) : signChar x = if x = 0 then 1 else -1 := rfl

theorem signChar_mul_self (a : ZMod 2) : signChar a * signChar a = 1 := by
  rw [signChar_apply]
  split_ifs <;> norm_num

noncomputable def signDeg (a : Additive (Multiplicative (ZMod 2))) : ℂ :=
  signChar (Multiplicative.toAdd (Additive.toMul a))


end QT.Witnesses.RepresentationTheory.QuantumGroup.FusionCategory
