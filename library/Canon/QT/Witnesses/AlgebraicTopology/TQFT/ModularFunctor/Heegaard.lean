import Canon.AlgebraicTopology.TQFT.ModularFunctor.Heegaard
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.RingTheory.PiTensorProduct

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

namespace QT.Witnesses.AlgebraicTopology.TQFT.ModularFunctor.Heegaard

/-- The equivalence `Vec_ℂ ≌ AsSmall Vec_ℂ`. -/
abbrev smallEquiv : FGModuleCat.{0} ℂ ≌ AsSmall.{0} (FGModuleCat.{0} ℂ) := AsSmall.equiv

/-- `Vec_ℂ` as a small category (objects and morphisms in `Type 1`). -/
abbrev SmallVec : Type 1 := Monoidal.Transported smallEquiv

instance : Abelian SmallVec := inferInstanceAs (Abelian (AsSmall.{0} (FGModuleCat.{0} ℂ)))

/-- The forgetful functor `SmallVec ⥤ Vec_ℂ`. -/
abbrev dn : SmallVec ⥤ FGModuleCat.{0} ℂ := smallEquiv.inverse

/-- The `ℂ`-module structure on morphisms of `SmallVec`, through `dn`. -/
noncomputable instance homModule (X Y : SmallVec) : Module ℂ (X ⟶ Y) :=
  (smallEquiv.fullyFaithfulInverse.homEquiv (X := X) (Y := Y)).module ℂ

theorem dn_map_smul {X Y : SmallVec} (c : ℂ) (f : X ⟶ Y) : dn.map (c • f) = c • dn.map f :=
  smallEquiv.fullyFaithfulInverse.map_preimage _

theorem dn_map_injective {X Y : SmallVec} {f g : X ⟶ Y} (h : dn.map f = dn.map g) : f = g :=
  smallEquiv.fullyFaithfulInverse.map_injective h

noncomputable instance : Linear ℂ SmallVec where
  smul_comp _ _ _ _ _ _ := dn_map_injective (by
    rw [dn.map_comp, dn_map_smul, dn_map_smul, dn.map_comp, Linear.smul_comp])
  comp_smul _ _ _ _ _ _ := dn_map_injective (by
    rw [dn.map_comp, dn_map_smul, dn_map_smul, dn.map_comp, Linear.comp_smul])

instance : dn.Additive := inferInstanceAs (AsSmall.down (C := FGModuleCat.{0} ℂ)).Additive

instance : dn.Full := smallEquiv.fullyFaithfulInverse.full

instance : dn.Faithful := smallEquiv.fullyFaithfulInverse.faithful

theorem dn_whiskerLeft (X : SmallVec) {Y Z : SmallVec} (f : Y ⟶ Z) :
    dn.map (X ◁ f) = dn.obj X ◁ dn.map f := rfl

theorem dn_whiskerRight {Y Z : SmallVec} (f : Y ⟶ Z) (X : SmallVec) :
    dn.map (f ▷ X) = dn.map f ▷ dn.obj X := rfl

instance : MonoidalPreadditive SmallVec where
  whiskerLeft_zero := dn_map_injective (by
    rw [dn_whiskerLeft, dn.map_zero, dn.map_zero, MonoidalPreadditive.whiskerLeft_zero]; rfl)
  zero_whiskerRight := dn_map_injective (by
    rw [dn_whiskerRight, dn.map_zero, dn.map_zero, MonoidalPreadditive.zero_whiskerRight]; rfl)
  whiskerLeft_add _ _ := dn_map_injective (by
    rw [dn_whiskerLeft, dn.map_add, dn.map_add, MonoidalPreadditive.whiskerLeft_add,
      dn_whiskerLeft, dn_whiskerLeft]; rfl)
  add_whiskerRight _ _ := dn_map_injective (by
    rw [dn_whiskerRight, dn.map_add, dn.map_add, MonoidalPreadditive.add_whiskerRight,
      dn_whiskerRight, dn_whiskerRight]; rfl)

instance : MonoidalLinear ℂ SmallVec where
  whiskerLeft_smul _ _ _ _ _ := dn_map_injective (by
    rw [dn_whiskerLeft, dn_map_smul, dn_map_smul, MonoidalLinear.whiskerLeft_smul,
      dn_whiskerLeft]; rfl)
  smul_whiskerRight _ _ _ _ _ := dn_map_injective (by
    rw [dn_whiskerRight, dn_map_smul, dn_map_smul, MonoidalLinear.smul_whiskerRight,
      dn_whiskerRight]; rfl)

/-- Right duals in `SmallVec`, pulled back from `Vec_ℂ` along the monoidal functor `dn`. -/
noncomputable instance (X : SmallVec) : HasRightDual X where
  rightDual := smallEquiv.functor.obj (dn.obj X)ᘁ
  exact :=
    letI : ExactPairing (dn.obj X) (dn.obj (smallEquiv.functor.obj (dn.obj X)ᘁ)) :=
      inferInstanceAs (ExactPairing (dn.obj X) (dn.obj X)ᘁ)
    ExactPairing.ofFullyFaithful dn X (smallEquiv.functor.obj (dn.obj X)ᘁ)

noncomputable instance : RightRigidCategory SmallVec where

noncomputable instance : RigidCategory SmallVec :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The trivial ribbon structure on the symmetric category `SmallVec`: `θ = 𝟙`. -/
noncomputable instance : RibbonCategory SmallVec where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp
  twist_rightDual X := by simp

attribute [local instance] Abelian.hasFiniteBiproducts

section Vec

/-- `Hom(𝟙, W) ≃ W` in `Vec_ℂ`, `f ↦ f 1`. -/
def homUnitEquiv (W : FGModuleCat.{0} ℂ) : (𝟙_ (FGModuleCat.{0} ℂ) ⟶ W) ≃ₗ[ℂ] W where
  toFun f := f.hom.hom (1 : ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ W w)
  left_inv _ := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul ℂ _))
  right_inv w := one_smul ℂ w

/-- `Hom(X, ⨁ S) ≃ Π i, Hom(X, S i)` as `ℂ`-modules. -/
noncomputable def homBiproductEquiv {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [HasFiniteBiproducts C] {n : ℕ} (X : C) (S : Fin n → C) :
    (X ⟶ ⨁ S) ≃ₗ[ℂ] ((i : Fin n) → (X ⟶ S i)) where
  toFun g i := g ≫ biproduct.π S i
  map_add' f g := by funext i; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c f := by funext i; exact Linear.smul_comp _ _ _ _ _ _
  invFun h := biproduct.lift h
  left_inv g := biproduct.hom_ext _ _ fun i => by simp only [biproduct.lift_π]
  right_inv h := by funext i; simp only [biproduct.lift_π]

/-- A monomorphism of `Vec_ℂ` is injective. -/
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

/-- The unit `ℂ` of `Vec_ℂ` is simple. -/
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

/-- Every simple object of `Vec_ℂ` is isomorphic to the unit `ℂ`. -/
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

/-- `dim ⨁_{i < n} ℂ = n` in `Vec_ℂ`. -/
theorem finrank_biproduct_unit (n : ℕ) :
    Module.finrank ℂ (⨁ fun _ : Fin n => 𝟙_ (FGModuleCat.{0} ℂ) : FGModuleCat.{0} ℂ) = n := by
  rw [← (homUnitEquiv _).finrank_eq, (homBiproductEquiv _ _).finrank_eq,
    (LinearEquiv.piCongrRight fun _ => homUnitEquiv (𝟙_ (FGModuleCat.{0} ℂ))).finrank_eq]
  exact Module.finrank_fin_fun ℂ

end Vec

section Fusion

/-- `dn` on morphisms, as a `ℂ`-linear equivalence. -/
noncomputable def dnEquiv (X Y : SmallVec) : (X ⟶ Y) ≃ₗ[ℂ] (dn.obj X ⟶ dn.obj Y) where
  toFun := dn.map
  map_add' _ _ := dn.map_add
  map_smul' := dn_map_smul
  invFun := dn.preimage
  left_inv _ := dn.preimage_map _
  right_inv _ := dn.map_preimage _

instance : dn.IsEquivalence := smallEquiv.isEquivalence_inverse

instance simple_unit_small : Simple (𝟙_ SmallVec) :=
  haveI := simple_unit
  (simple_obj_iff dn (𝟙_ SmallVec)).1 (inferInstanceAs (Simple (𝟙_ (FGModuleCat.{0} ℂ))))

instance : IsFusionCategory ℂ SmallVec where
  finiteDimensional_hom X Y := Module.Finite.equiv (dnEquiv X Y).symm
  exists_iso_biproduct_simple X := by
    refine ⟨Module.finrank ℂ (dn.obj X), fun _ => 𝟙_ _, fun _ => inferInstance, ⟨?_⟩⟩
    refine dn.preimageIso (?_ ≪≫ (dn.mapBiproduct _).symm)
    exact (LinearEquiv.ofFinrankEq (dn.obj X) _
      (finrank_biproduct_unit (Module.finrank ℂ (dn.obj X))).symm).toFGModuleCatIso
  exists_simple_representatives :=
    ⟨1, fun _ => 𝟙_ _, fun X _ =>
      haveI := simple_obj dn X
      ⟨0, ⟨dn.preimageIso (nonempty_iso_unit_of_simple (dn.obj X)).some⟩⟩⟩
  finrank_end_tensorUnit :=
    ((dnEquiv (𝟙_ SmallVec) (𝟙_ SmallVec)).trans (homUnitEquiv _)).finrank_eq.trans
      (Module.finrank_self ℂ)

instance : IsAbsolutelySimple ℂ (𝟙_ SmallVec) where
  surjective_algebraMap f := ⟨(homUnitEquiv _ (dn.map f) : ℂ), dn_map_injective (by
    erw [Algebra.algebraMap_eq_smul_one, dn_map_smul]
    ext
    change (show ℂ from homUnitEquiv _ (dn.map f)) • (1 : ℂ) = (dn.map f).hom.hom (1 : ℂ)
    rw [smul_eq_mul, mul_one]; rfl)⟩

end Fusion

open Functor.LaxMonoidal Functor.OplaxMonoidal

theorem dn_coevaluation (X : SmallVec) :
    dn.map (η_ X Xᘁ) = ε dn ≫ η_ (dn.obj X) (dn.obj X)ᘁ ≫ μ dn _ _ :=
  dn.map_preimage _

theorem dn_evaluation (X : SmallVec) :
    dn.map (ε_ X Xᘁ) = δ dn _ _ ≫ ε_ (dn.obj X) (dn.obj X)ᘁ ≫ η dn :=
  dn.map_preimage _

/-- The quantum-dimension loop of `V` in `Vec_ℂ` with trivial twist. -/
noncomputable def dimFG (V : FGModuleCat.{0} ℂ) : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ _ :=
  η_ V Vᘁ ≫ ((ρ_ V).inv ≫ V ◁ η_ Vᘁ (Vᘁ)ᘁ ≫ (α_ V Vᘁ (Vᘁ)ᘁ).inv ≫ (β_ V Vᘁ).hom ▷ (Vᘁ)ᘁ ≫
    ε_ V Vᘁ ▷ (Vᘁ)ᘁ ≫ (λ_ (Vᘁ)ᘁ).hom) ▷ Vᘁ ≫ ε_ Vᘁ (Vᘁ)ᘁ

theorem dn_μ (X Y : SmallVec) : μ dn X Y = 𝟙 _ := rfl
theorem dn_δ (X Y : SmallVec) : δ dn X Y = 𝟙 _ := rfl
theorem dn_ε : ε dn = 𝟙 _ := rfl
theorem dn_η : η dn = 𝟙 _ := rfl
theorem dn_braiding (X Y : SmallVec) : dn.map (β_ X Y).hom = (β_ (dn.obj X) (dn.obj Y)).hom :=
  rfl
theorem dn_associator_inv (X Y Z : SmallVec) :
    dn.map (α_ X Y Z).inv = (α_ (dn.obj X) (dn.obj Y) (dn.obj Z)).inv := by
  rw [Functor.Monoidal.map_associator_inv, dn_μ, dn_δ, dn_δ]
  erw [Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
theorem dn_leftUnitor (X : SmallVec) : dn.map (λ_ X).hom = (λ_ (dn.obj X)).hom := by
  rw [Functor.Monoidal.map_leftUnitor, dn_η, dn_δ]
  erw [Category.id_comp, MonoidalCategory.id_whiskerRight, Category.id_comp]
theorem dn_rightUnitor_inv (X : SmallVec) : dn.map (ρ_ X).inv = (ρ_ (dn.obj X)).inv := by
  rw [Functor.Monoidal.map_rightUnitor_inv, dn_ε, dn_μ]
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

theorem dn_dim (X : SmallVec) : dn.map (RibbonCategory.dim X) = dimFG (dn.obj X) := by
  simp only [RibbonCategory.dim, RibbonCategory.canonicalPivotal, Functor.map_comp,
    dn_whiskerLeft, dn_whiskerRight, dn_coevaluation, dn_evaluation, dn_associator_inv,
    dn_leftUnitor, dn_rightUnitor_inv, dn_braiding, dn_ε, dn_η, dimFG]
  rfl

/-- The pivotal loop `V → V**` of `dimFG`. -/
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

/-- `pivFG` as a linear map between the plain duals. -/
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
    homUnitEquiv _ (dn.map (algebraMap ℂ (End (𝟙_ SmallVec)) c)) = c := by
  change homUnitEquiv _ (dn.map (c • 𝟙 (𝟙_ SmallVec))) = c
  refine (congrArg (homUnitEquiv _) (dn_map_smul c (𝟙 (𝟙_ SmallVec)))).trans ?_
  change c * 1 = c
  rw [mul_one]

theorem scalar_eq (f : 𝟙_ SmallVec ⟶ 𝟙_ SmallVec) :
    IsAbsolutelySimple.scalar ℂ f = homUnitEquiv _ (dn.map f) := by
  have h := Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ SmallVec) f)
  rw [IsAbsolutelySimple.scalar]
  conv_rhs => rw [← h]
  rw [homUnitEquiv_algebraMap]

theorem qdim_unit : RibbonCategory.qdim ℂ (𝟙_ SmallVec) = 1 := by
  rw [RibbonCategory.qdim, scalar_eq]
  erw [dn_dim]
  refine (dimFG_apply _).trans ?_
  exact_mod_cast Module.finrank_self ℂ

theorem nonempty_iso_unit (X : SmallVec) [Simple X] : Nonempty (X ≅ 𝟙_ SmallVec) :=
  haveI := simple_obj dn X
  ⟨dn.preimageIso (nonempty_iso_unit_of_simple (dn.obj X)).some⟩

section Modular

open RibbonCategory

/-- Two simple objects of `SmallVec` are isomorphic: `Vec_ℂ` has one simple class. -/
instance : Subsingleton (SimpleClass SmallVec) := ⟨fun i j => by
  have : Simple i.1.out := i.2
  have : Simple j.1.out := j.2
  apply Subtype.ext
  rw [← Quotient.out_eq i.1, ← Quotient.out_eq j.1]
  exact Quotient.sound ⟨(nonempty_iso_unit _).some ≪≫ (nonempty_iso_unit _).some.symm⟩⟩

/-- The class of the unit `𝟙 = ℂ`. -/
noncomputable def unitClass : SimpleClass SmallVec :=
  ⟨Quotient.mk (isIsomorphicSetoid SmallVec) (𝟙_ SmallVec), Simple.of_iso
    (Classical.choice (Quotient.mk_out (s := isIsomorphicSetoid SmallVec) (𝟙_ SmallVec)))⟩

noncomputable instance : Unique (SimpleClass SmallVec) where
  default := unitClass
  uniq _ := Subsingleton.elim _ _

/-- The monodromy `c_{U,X} c_{X,U}` with an object `U ≅ 𝟙` is the identity. -/
theorem monodromy_of_iso_unit (X : SmallVec) {U : SmallVec} (u : U ≅ 𝟙_ SmallVec) :
    ((β_ X U).hom ≫ (β_ U X).hom) = 𝟙 _ := by
  rw [← cancel_mono (X ◁ u.hom), Category.id_comp, Category.assoc,
    ← BraidedCategory.braiding_naturality_left,
    ← BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right,
    braiding_tensorUnit_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- `dim ℂ = 1`: an object isomorphic to the unit has a one-dimensional underlying space. -/
theorem finrank_dn_of_iso_unit {X : SmallVec} (e : X ≅ 𝟙_ SmallVec) :
    Module.finrank ℂ (dn.obj X) = 1 :=
  (FGModuleCat.isoToLinearEquiv (dn.mapIso e)).finrank_eq.trans (Module.finrank_self ℂ)

/-- `tr(𝟙_X) = d_X`. -/
theorem qtrace_id (X : SmallVec) : qtrace (𝟙 X) = qdim ℂ X := by
  simp only [qtrace, qdim, dim, Category.id_comp]

/-- The quantum dimension in `SmallVec` is the dimension of the underlying space. -/
theorem qdim_eq_finrank (Y : SmallVec) : qdim ℂ Y = Module.finrank ℂ (dn.obj Y) := by
  rw [qdim, scalar_eq]
  erw [dn_dim]
  exact dimFG_apply _

/-- `S = (1)` for `Vec_ℂ`: `S_{𝟙𝟙} = tr(𝟙_{𝟙* ⊗ 𝟙}) = 1`. -/
theorem sMatrix_default : sMatrix SmallVec default default = 1 := by
  change qtrace ((β_ (unitClass.1.out)ᘁ unitClass.1.out).hom ≫
    (β_ unitClass.1.out (unitClass.1.out)ᘁ).hom) = 1
  have : Simple unitClass.1.out := unitClass.2
  have e := (nonempty_iso_unit unitClass.1.out).some
  rw [monodromy_of_iso_unit _ e, qtrace_id, qdim_eq_finrank]
  have h : Module.finrank ℂ (dn.obj ((unitClass.1.out)ᘁ ⊗ unitClass.1.out)) =
      Module.finrank ℂ (TensorProduct ℂ (Module.Dual ℂ (dn.obj unitClass.1.out))
        (dn.obj unitClass.1.out)) := rfl
  rw [h, Module.finrank_tensorProduct, Subspace.dual_finrank_eq, finrank_dn_of_iso_unit e]
  norm_num

/-- `Vec_ℂ` is modular: fusion, with `S = (1)` non-singular. -/
theorem isModular : IsModular SmallVec := by
  refine ⟨inferInstance, fun x hx => funext fun i => ?_⟩
  obtain rfl : i = default := Subsingleton.elim _ _
  have h := hx default
  rw [finsum_unique, sMatrix_default, mul_one] at h
  exact h

end Modular

section TQFT

open RibbonCategory _root_.ModularFunctor

/-- The trivial `3`-dimensional TQFT: `τ(S) = ℂ` for every surface, `τ(M) = id`, `f_# = id`. -/
noncomputable def trivialTQFT : HQFT.{0} PUnit.{1} PUnit.unit 2 ℂ where
  space _ := ModuleCat.of ℂ ℂ
  act _ := LinearEquiv.refl ℂ ℂ
  τ _ := LinearMap.id
  projective _ := inferInstanceAs (Module.Projective ℂ ℂ)
  finite _ := inferInstanceAs (Module.Finite ℂ ℂ)
  act_comp _ _ _ _ := rfl
  act_isotopic _ _ _ := rfl
  tensorIso _ := (TensorProduct.lid ℂ ℂ).symm
  tensorIso_natural _ _ _ _ _ _ _ := by ext; simp
  tensorIso_swap _ _ _ _ := by ext; simp
  tensorIso_assoc _ _ _ _ _ _ _ := by ext; simp
  unitIso _ _ := LinearEquiv.refl ℂ ℂ
  tensorIso_unit_right _ _ _ _ := by ext; simp
  tensorIso_unit_left _ _ _ _ := by ext; simp
  τ_natural _ := rfl
  τ_disjointUnion _ := by ext; simp
  τ_gluing _ _ := rfl
  τ_cylinder _ := rfl
  τ_homotopy _ _ _ _ _ _ _ _ _ := rfl

/-- A tensor product of objects isomorphic to `𝟙` is isomorphic to `𝟙`. -/
theorem nonempty_tensorList_iso : ∀ l : List SmallVec, (∀ X ∈ l, Nonempty (X ≅ 𝟙_ SmallVec)) →
    Nonempty (tensorList l ≅ 𝟙_ SmallVec)
  | [], _ => ⟨Iso.refl _⟩
  | [X], h => h X (List.mem_singleton_self X)
  | X :: Y :: l, h => by
    obtain ⟨e⟩ := h X List.mem_cons_self
    obtain ⟨f⟩ := nonempty_tensorList_iso (Y :: l) fun Z hZ => h Z (List.mem_cons_of_mem _ hZ)
    rw [tensorList_cons_cons]
    exact ⟨tensorIso e f ≪≫ λ_ _⟩

/-- `⊗_i X_{α_i} ≅ 𝟙` for simple labels in `Vec_ℂ`. -/
noncomputable def labelIso (l : List (SimpleClass SmallVec)) :
    tensorList (l.map fun i => i.1.out) ≅ 𝟙_ SmallVec :=
  (nonempty_tensorList_iso _ fun X hX => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hX
    have : Simple i.1.out := i.2
    exact nonempty_iso_unit _).some

/-- Every genus zero space of `Vec_ℂ` is a line: `Hom(⊗ X_α, ⊗ X_β) ≅ End(𝟙) = ℂ`. -/
noncomputable def genusZeroEquiv (α β : List (SimpleClass SmallVec)) :
    genusZeroSpace SmallVec α β ≃ₗ[ℂ] ℂ :=
  (Linear.homCongr ℂ (labelIso α) (labelIso β)).trans
    ((dnEquiv (𝟙_ SmallVec) (𝟙_ SmallVec)).trans (homUnitEquiv _))

open scoped Classical in
/-- `τ(S) = ⊕_L ⊗_k Hom(⊗ X_α, ⊗ X_β) = ℂ` for every cutting `P` in `Vec_ℂ`: one labelling, a
tensor product of lines. -/
noncomputable def cutStateSpaceEquiv (P : CutPattern) : cutStateSpace SmallVec P ≃ₗ[ℂ] ℂ :=
  haveI : Fintype (P.cut → SimpleClass SmallVec) := Unique.fintype
  (DirectSum.linearEquivFunOnFintype ℂ (P.cut → SimpleClass SmallVec)
    fun L => ⨂[ℂ] k : P.piece, genusZeroSpace SmallVec ((P.inc k).map L) ((P.out k).map L)).trans
    ((LinearEquiv.piUnique ℂ _).trans ((PiTensorProduct.congr fun _ => genusZeroEquiv _ _).trans
      (PiTensorProduct.constantBaseRingEquiv P.piece ℂ).toLinearEquiv))

/-- The twist of a simple object of `SmallVec` is the scalar `1` (`θ = 𝟙`). -/
theorem twistScalar_eq_one (X : SmallVec) [Simple X] : twistScalar X = 1 := by
  have hc := Classical.epsilon_spec (p := fun c : ℂ => (BalancedCategory.twist X).hom = c • 𝟙 X)
    ⟨1, (one_smul ℂ (𝟙 X)).symm⟩
  change 𝟙 X = twistScalar X • 𝟙 X at hc
  by_contra hne
  have h0 : (1 - twistScalar X) • 𝟙 X = 0 := by
    rw [sub_smul, one_smul, ← hc, sub_self]
  exact id_nonzero X ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))

/-- A simple object of `SmallVec` has quantum dimension `1`. -/
theorem qdim_of_simple (X : SmallVec) [Simple X] : qdim ℂ X = 1 := by
  rw [qdim_eq_finrank, finrank_dn_of_iso_unit (nonempty_iso_unit X).some, Nat.cast_one]

/-- `Vec_ℂ` has central charge `1`: `p₊ = d_𝟙² θ_𝟙 = 1 = √(dim Vec_ℂ)`. -/
theorem gaussSum_eq_sqrt_globalDim :
    gaussSum SmallVec = (Real.sqrt (globalDim SmallVec).re : ℂ) := by
  have : Simple (default : SimpleClass SmallVec).1.out := (default : SimpleClass SmallVec).2
  rw [gaussSum, globalDim, finsum_unique, finsum_unique, qdim_of_simple, twistScalar_eq_one]
  simp

/-- The identity of `⊗ X_α` is the vector `1` of the line `genusZeroSpace α α`. -/
theorem genusZeroEquiv_id (α : List (SimpleClass SmallVec)) : genusZeroEquiv α α (𝟙 _) = 1 := by
  simp only [genusZeroEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply, Category.comp_id,
    Iso.inv_hom_id]
  exact congrArg (fun f => (f : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ _).hom.hom (1 : ℂ)) (dn.map_id _)

/-- The handlebody vector is the vector `1` of `τ(Σ_g) = ℂ`. -/
theorem cutStateSpaceEquiv_handlebodyVector (g : ℕ) :
    cutStateSpaceEquiv (CutPattern.aCycle g) (handlebodyVector SmallVec g) = 1 := by
  classical
  have key (L : (CutPattern.aCycle g).cut → SimpleClass SmallVec) :
      PiTensorProduct.constantBaseRingEquiv (CutPattern.aCycle g).piece ℂ
        (PiTensorProduct.congr (fun k => genusZeroEquiv (((CutPattern.aCycle g).inc k).map L)
          (((CutPattern.aCycle g).out k).map L)) (handlebodyVector SmallVec g L)) = 1 := by
    obtain rfl : L = fun _ => unitClass := Subsingleton.elim _ _
    have hv : handlebodyVector SmallVec g (fun _ => unitClass) =
        PiTensorProduct.tprod ℂ fun k => (𝟙 _ : genusZeroSpace SmallVec
          (((CutPattern.aCycle g).inc k).map fun _ => unitClass)
          (((CutPattern.aCycle g).out k).map fun _ => unitClass)) := by
      rw [handlebodyVector]
      exact @DirectSum.of_eq_same _ _ _ (fun a b => Classical.propDecidable (a = b)) _ _
    rw [hv]
    erw [PiTensorProduct.congr_tprod]
    simp only [PiTensorProduct.constantBaseRingEquiv_tprod]
    exact Finset.prod_eq_one fun _ _ => genusZeroEquiv_id _
  exact key default

/-- DEGENERATE witness for `ModularFunctorTQFT`: the modular functor of the trivial modular
category `Vec_ℂ`, the trivial TQFT `τ(S) = ℂ`, with every cut description `τ(S) ≅ ℂ`. -/
noncomputable def vecModularFunctor : ModularFunctorTQFT.{0} SmallVec where
  toHQFT := trivialTQFT
  isModular := isModular
  gaussSum_eq := gaussSum_eq_sqrt_globalDim
  cutIso _ P _ _ := (cutStateSpaceEquiv P).symm
  cutIso_trans _ _ _ _ _ := rfl
  cutIso_dehnTwist _ P _ _ k j _ _ _ _ _ v L := by
    have : Simple (L (P.inc k)[j]).1.out := (L (P.inc k)[j]).2
    change (cutStateSpaceEquiv P).symm ((cutStateSpaceEquiv P).symm.symm v) L = _
    rw [LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply, twistScalar_eq_one, one_smul]
  cutIso_handlebody g _ _ _ _ _ _ :=
    (LinearEquiv.symm_apply_eq _).2 (cutStateSpaceEquiv_handlebodyVector g).symm

end TQFT

end QT.Witnesses.AlgebraicTopology.TQFT.ModularFunctor.Heegaard
