import Canon.Tilting.Semisimplification
import Canon.Tilting.QuantumGroupCategory.Sanity
import Canon.Lemmas.FurtherTheory.TiltingRibbon.RankOneExamples
import Canon.Lemmas.FurtherTheory.TiltingRibbon.RibbonExistence
import Canon.Lemmas.Tilting.Spherical

/-!
# Tests for the semisimplified category of tilting modules

* The quotient, `Tilting.semisimplification`, for a Cartan datum of finite type and every field:
  the functor from the tilting modules is a bijection on objects and surjective on morphisms; the
  class of a tensor product of modules or of homomorphisms is the tensor product of the classes,
  the class of the trivial module is the unit object, and classes of linear combinations are linear
  combinations of classes.
* The morphisms, when the tilting modules form a spherical category: the class of
  `f : X ⟶ Y` is zero exactly when the quantum trace of `f ≫ g`, the trace of
  `K_{2ρ} ∘ (f ≫ g)`, vanishes for every `g : Y ⟶ X`, and two homomorphisms have the same class
  exactly when their difference is negligible in this sense.  The class of a module is a zero
  object exactly when all its endomorphisms have quantum trace zero; the unit object is not a
  zero object and its endomorphisms are the scalars; modules with isomorphic classes have the
  same quantum dimension.  Over an algebraically closed field of any characteristic, the setting of
  the source, the tilting modules do form a spherical category.
* Characteristic zero: the objects are the tilting modules `Tilting.isTilting`, and the category of
  the quantum group, `Tilting.quantumGroupCategory`, agrees with the semisimplified category when
  the tilting modules form a spherical category: it has the same objects, and a homomorphism has
  class zero in one exactly when it has class zero in the other.
* Quantum `sl₂`, over every field and at every parameter: the tilting modules form a spherical
  category.  The class of a Weyl module that is a tilting module is not a zero object when its
  quantum dimension `[n + 1]` is not zero and is a zero object when it is zero; its endomorphisms
  are the scalars; two such classes of non-zero quantum dimension are isomorphic only for equal
  highest weights; the class of the natural module is not isomorphic to the unit object when
  `ζ + ζ⁻¹ ≠ 1`.
* Quantum `sl₂` at a root of unity: when `ζ ^ 2` has order `ℓ ≥ 2`, the classes of the Weyl
  modules of highest weights `0, …, ℓ - 2` are not zero objects and are pairwise not
  isomorphic, and the class of the Weyl module of highest weight `ℓ - 1` is a zero object; over
  an algebraically closed field there is such a `ζ` for every `ℓ ≥ 2` that is not zero in the field.
* Something that fails: at a parameter with `ζ ^ 2 = -1` the functor to the semisimplified
  category is not faithful, the identity of the natural module being a negligible morphism that
  is not zero.
-/

namespace Tilting

namespace SemisimplificationSanity

open QuantumGroup CategoryTheory MonoidalCategory

universe v u

-- The scalars of a representation are those of the Hopf algebra structure.
attribute [local instance 2000] Bialgebra.toAlgebra

attribute [local instance] semisimplification.rightRigidCategory semisimplification.pivotalCategory

section General

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] (ζ : kˣ)
  [Fact C.IsFiniteType] [H : HopfAlgebra k (RestrictedUq (RootDatum.rootLattice C) k ζ)]
  [hH : Fact (H = RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ Fact.out)]

/-- The objects of the semisimplified category are those of the category of tilting modules:
the functor to the quotient is a bijection on objects. -/
theorem functor_obj_bijective : Function.Bijective (semisimplification.functor C ζ).obj :=
  ⟨fun _ _ h => congrArg CategoryTheory.Quotient.as h,
    TensorIdeal.quotientFunctor_obj_surjective _⟩

/-- Every morphism of the semisimplified category is the class of a homomorphism of tilting
modules. -/
theorem functor_map_surjective
    (X Y : (IsRibbonStructure.tiltingModules C ζ).FullSubcategory) :
    Function.Surjective ((semisimplification.functor C ζ).map : (X ⟶ Y) → _) :=
  TensorIdeal.quotientFunctor_map_surjective _ X Y

/-- The class of the tensor product of two tilting modules is the tensor product of their
classes. -/
theorem functor_obj_tensor (X Y : (IsRibbonStructure.tiltingModules C ζ).FullSubcategory) :
    (semisimplification.functor C ζ).obj (X ⊗ Y) =
      (semisimplification.functor C ζ).obj X ⊗ (semisimplification.functor C ζ).obj Y :=
  rfl

/-- The class of the trivial module is the unit object. -/
theorem functor_obj_unit :
    (semisimplification.functor C ζ).obj
        (𝟙_ (IsRibbonStructure.tiltingModules C ζ).FullSubcategory) =
      𝟙_ (semisimplification C ζ) :=
  rfl

/-- The class of the tensor product of two homomorphisms is the tensor product of their
classes. -/
theorem functor_map_tensorHom
    {X₁ Y₁ X₂ Y₂ : (IsRibbonStructure.tiltingModules C ζ).FullSubcategory} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) :
    (semisimplification.functor C ζ).map (f ⊗ₘ g) =
      (semisimplification.functor C ζ).map f ⊗ₘ (semisimplification.functor C ζ).map g :=
  TensorIdeal.quotientFunctor_map_tensorHom _ f g

/-- Linear combinations of classes are the classes of those of representatives. -/
theorem functor_map_smul_add {X Y : (IsRibbonStructure.tiltingModules C ζ).FullSubcategory}
    (c : k) (f g : X ⟶ Y) :
    (semisimplification.functor C ζ).map (c • f + g) =
      c • (semisimplification.functor C ζ).map f + (semisimplification.functor C ζ).map g := by
  have : (semisimplification.functor C ζ).Additive := TensorIdeal.quotientFunctor_additive _
  have : (semisimplification.functor C ζ).Linear k := TensorIdeal.quotientFunctor_linear _
  rw [Functor.map_add, Functor.map_smul]

/-- The right trace of an endomorphism `f` of a tilting module is its quantum trace, the trace of
`K_{2ρ} ∘ f`. -/
theorem rightTrace_eq_smul {X : (IsRibbonStructure.tiltingModules C ζ).FullSubcategory}
    (f : X ⟶ X) :
    PivotalCategoryB.rightTrace f =
      Hopf.quantumTraceB X.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) f.hom.1 •
        𝟙 (𝟙_ (IsRibbonStructure.tiltingModules C ζ).FullSubcategory) := by
  apply ObjectProperty.hom_ext
  exact Hopf.FDRep.rightTrace_eq
    (FurtherTheory.isPivotalElem_K_twoRho_of_eq (C := C) Fact.out hH.out) f.hom

/-- The identity of the trivial module is not zero. -/
theorem id_tensorUnit_ne_zero :
    𝟙 (𝟙_ (IsRibbonStructure.tiltingModules C ζ).FullSubcategory) ≠ 0 := fun h =>
  Hopf.FDRep.id_unit_ne_zero (congrArg (fun f => f.hom) h)

/-- The class of a homomorphism `f : X ⟶ Y` of tilting modules is zero exactly when `f` is
negligible: the quantum trace of `f ≫ g`, the trace of `K_{2ρ} ∘ (f ≫ g)`, vanishes for every
`g : Y ⟶ X`.  Here the tilting modules are supposed to form a spherical category. -/
theorem functor_map_eq_zero_iff
    [IsSpherical (IsRibbonStructure.tiltingModules C ζ).FullSubcategory]
    {X Y : (IsRibbonStructure.tiltingModules C ζ).FullSubcategory} (f : X ⟶ Y) :
    (semisimplification.functor C ζ).map f = 0 ↔
      ∀ g : Y ⟶ X, Hopf.quantumTraceB X.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) (f ≫ g).hom.1 = 0 := by
  refine (TensorIdeal.quotientFunctor_map_eq_zero_iff _ f).trans
    ((TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero f).trans
      (forall_congr' fun g => ?_))
  rw [IsSpherical.leftTrace_eq_rightTrace, rightTrace_eq_smul]
  exact ⟨fun h => TensorCat.smul_id_injective k (id_tensorUnit_ne_zero C ζ)
      (h.trans (zero_smul k _).symm), fun h => by rw [h, zero_smul]⟩

/-- Two homomorphisms of tilting modules have the same class exactly when their difference is
negligible. -/
theorem functor_map_eq_iff
    [IsSpherical (IsRibbonStructure.tiltingModules C ζ).FullSubcategory]
    {X Y : (IsRibbonStructure.tiltingModules C ζ).FullSubcategory} (f f' : X ⟶ Y) :
    (semisimplification.functor C ζ).map f = (semisimplification.functor C ζ).map f' ↔
      ∀ g : Y ⟶ X, Hopf.quantumTraceB X.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) ((f - f') ≫ g).hom.1 = 0 := by
  have : (semisimplification.functor C ζ).Additive := TensorIdeal.quotientFunctor_additive _
  rw [← functor_map_eq_zero_iff, Functor.map_sub, sub_eq_zero]

/-- The class of a tilting module is a zero object exactly when every endomorphism of the
module has quantum trace zero. -/
theorem isZero_obj_iff
    [IsSpherical (IsRibbonStructure.tiltingModules C ζ).FullSubcategory]
    (X : (IsRibbonStructure.tiltingModules C ζ).FullSubcategory) :
    Limits.IsZero ((semisimplification.functor C ζ).obj X) ↔
      ∀ g : X ⟶ X, Hopf.quantumTraceB X.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) g.hom.1 = 0 := by
  rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, functor_map_eq_zero_iff]
  exact forall_congr' fun g => by rw [Category.id_comp]

/-- The quantum trace of the identity of the trivial module is `1`. -/
theorem quantumTrace_id_unit :
    Hopf.quantumTraceB (𝟙_ (IsRibbonStructure.tiltingModules C ζ).FullSubcategory).obj.ρ
      (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) LinearMap.id = 1 := by
  refine (Hopf.quantumTrace_trivialRep _ _).trans ?_
  rw [LinearMap.id_apply, mul_one]
  obtain rfl := hH.out
  exact RestrictedUq.counit_K_ofIsFiniteType _ _ _ _ _

/-- The unit object of the semisimplified category is not a zero object. -/
theorem not_isZero_unit [IsSpherical (IsRibbonStructure.tiltingModules C ζ).FullSubcategory] :
    ¬ Limits.IsZero (𝟙_ (semisimplification C ζ)) := fun hz =>
  one_ne_zero ((quantumTrace_id_unit C ζ).symm.trans ((isZero_obj_iff C ζ
    (𝟙_ (IsRibbonStructure.tiltingModules C ζ).FullSubcategory)).1 hz (𝟙 _)))

/-- Every endomorphism of the unit object of the semisimplified category is a scalar multiple
of the identity. -/
theorem exists_eq_smul_id_unit
    (f : 𝟙_ (semisimplification C ζ) ⟶ 𝟙_ (semisimplification C ζ)) :
    ∃ c : k, f = c • 𝟙 (𝟙_ (semisimplification C ζ)) := by
  obtain ⟨a, rfl⟩ := functor_map_surjective C ζ
    (𝟙_ (IsRibbonStructure.tiltingModules C ζ).FullSubcategory)
    (𝟙_ (IsRibbonStructure.tiltingModules C ζ).FullSubcategory) f
  refine ⟨a.hom.1 (1 : k), ?_⟩
  have ha : a = a.hom.1 (1 : k) •
      𝟙 (𝟙_ (IsRibbonStructure.tiltingModules C ζ).FullSubcategory) := by
    ext : 1
    apply Hopf.FDRep.hom_ext
    apply LinearMap.ext_ring
    change a.hom.1 (1 : k) = a.hom.1 (1 : k) • (1 : k)
    rw [smul_eq_mul, mul_one]
  have : (semisimplification.functor C ζ).Linear k := TensorIdeal.quotientFunctor_linear _
  conv_lhs => rw [ha]
  exact ((semisimplification.functor C ζ).map_smul _ _).trans
    (congrArg _ (CategoryTheory.Functor.map_id _ _))

/-- Tilting modules whose classes are isomorphic in the semisimplified category have the same
quantum dimension. -/
theorem quantumTrace_id_eq_of_iso
    [IsSpherical (IsRibbonStructure.tiltingModules C ζ).FullSubcategory]
    {X Y : (IsRibbonStructure.tiltingModules C ζ).FullSubcategory}
    (e : (semisimplification.functor C ζ).obj X ≅ (semisimplification.functor C ζ).obj Y) :
    Hopf.quantumTraceB X.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)
        LinearMap.id =
      Hopf.quantumTraceB Y.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)
        LinearMap.id := by
  obtain ⟨a, ha⟩ := functor_map_surjective C ζ X Y e.hom
  obtain ⟨b, hb⟩ := functor_map_surjective C ζ Y X e.inv
  have h1 := (functor_map_eq_iff C ζ (a ≫ b) (𝟙 X)).1
    (by rw [Functor.map_comp, ha, hb, e.hom_inv_id, CategoryTheory.Functor.map_id]) (𝟙 X)
  have h2 := (functor_map_eq_iff C ζ (b ≫ a) (𝟙 Y)).1
    (by rw [Functor.map_comp, ha, hb, e.inv_hom_id, CategoryTheory.Functor.map_id]) (𝟙 Y)
  have h1' : LinearMap.trace k X.obj.V (X.obj.ρ
      (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) ∘ₗ
        (b.hom.1 ∘ₗ a.hom.1 - LinearMap.id)) = 0 := h1
  have h2' : LinearMap.trace k Y.obj.V (Y.obj.ρ
      (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) ∘ₗ
        (a.hom.1 ∘ₗ b.hom.1 - LinearMap.id)) = 0 := h2
  rw [LinearMap.comp_sub, map_sub, sub_eq_zero] at h1' h2'
  have hcyc : LinearMap.trace k X.obj.V (X.obj.ρ
      (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) ∘ₗ (b.hom.1 ∘ₗ a.hom.1)) =
      LinearMap.trace k Y.obj.V (Y.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) ∘ₗ (a.hom.1 ∘ₗ b.hom.1)) := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, a.hom.2,
      LinearMap.comp_assoc]
  exact h1'.symm.trans (hcyc.trans h2')

end General

section CharacteristicZero

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ) [Fact C.IsFiniteType]

/-- In characteristic zero the objects of the semisimplified category are the tilting modules
`Tilting.isTilting`. -/
theorem tiltingModules_eq_isTilting :
    IsRibbonStructure.tiltingModules C ζ = isTilting C ζ :=
  (IsRibbonStructure.fact_isTilting C ζ).out.symm

/-- In characteristic zero the semisimplified category and the category of the quantum group,
`Tilting.quantumGroupCategory`, agree: when the tilting modules form a spherical category, the
objects of the latter are the tilting modules and a homomorphism of tilting modules has class
zero in one exactly when it has class zero in the other. -/
theorem functor_map_eq_zero_iff_quantumGroupCategory
    [IsSpherical (IsRibbonStructure.tiltingModules C ζ).FullSubcategory] :
    ∃ e : IsRibbonStructure.tiltingModules C ζ = quantumGroupCategory.tilting C ζ,
      ∀ {X Y : (IsRibbonStructure.tiltingModules C ζ).FullSubcategory} (f : X ⟶ Y),
        (semisimplification.functor C ζ).map f = 0 ↔
          (quantumGroupCategory.functor C ζ).map (ObjectProperty.homMk f.hom :
            (⟨X.obj, e.le _ X.property⟩ : (quantumGroupCategory.tilting C ζ).FullSubcategory) ⟶
            ⟨Y.obj, e.le _ Y.property⟩) = 0 := by
  have e := tiltingModules_eq_isTilting C ζ
  have : (isTilting C ζ).IsMonoidal := isMonoidal_isTilting_of_isFiniteType C ζ Fact.out
  have : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ) := IsRibbonStructure.fact_rightDual
  have : IsSpherical (isTilting C ζ).FullSubcategory := by
    refine ⟨fun {X} f => ?_⟩
    have h := IsSpherical.leftTrace_eq_rightTrace (ObjectProperty.homMk f.hom :
      (⟨X.obj, e.ge _ X.property⟩ : (IsRibbonStructure.tiltingModules C ζ).FullSubcategory) ⟶
        ⟨X.obj, e.ge _ X.property⟩)
    exact ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) h)
  refine ⟨e.trans (QuantumGroupCategorySanity.tilting_eq_isTilting C ζ).symm, fun {X Y} f => ?_⟩
  refine (functor_map_eq_zero_iff C ζ f).trans (Iff.trans ?_
    (QuantumGroupCategorySanity.mem_negligible_iff_map_eq_zero C ζ (ObjectProperty.homMk f.hom :
      (⟨X.obj, e.le _ X.property⟩ : (isTilting C ζ).FullSubcategory) ⟶
        ⟨Y.obj, e.le _ Y.property⟩)))
  rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
  have key : ∀ g : Y.obj ⟶ X.obj, Hopf.quantumTraceB X.obj.ρ
      (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) (f.hom ≫ g).1 = 0 ↔
        PivotalCategoryB.leftTrace (ObjectProperty.homMk (f.hom ≫ g) :
          (⟨X.obj, e.le _ X.property⟩ : (isTilting C ζ).FullSubcategory) ⟶ ⟨X.obj, _⟩) = 0 := by
    intro g
    rw [IsSpherical.leftTrace_eq_rightTrace, RestrictedUq.rightTrace_eq_smul]
    exact ⟨fun h => (congrArg (· • _) h).trans (zero_smul k _), fun h =>
      TensorCat.smul_id_injective k (RestrictedUq.id_tensorUnit_fullSubcategory_ne_zero C ζ _)
        (h.trans (zero_smul k _).symm)⟩
  exact ⟨fun h g => (key g.hom).1 (h (ObjectProperty.homMk g.hom)),
    fun h g => (key g.hom).2 (h (ObjectProperty.homMk g.hom))⟩

end CharacteristicZero

section AlgClosed

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [IsAlgClosed k]
  (ζ : kˣ) [Fact C.IsFiniteType] [H : HopfAlgebra k (RestrictedUq (RootDatum.rootLattice C) k ζ)]
  [hH : Fact (H = RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ Fact.out)]

/-- Over an algebraically closed field of any characteristic, the setting of the source, the
tilting modules form a spherical category. -/
theorem isSpherical_of_isAlgClosed :
    IsSpherical (IsRibbonStructure.tiltingModules C ζ).FullSubcategory := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s : kˣ, s ^ C.index = ζ := by
    have hpos : 0 < C.index := (Fact.out : C.IsFiniteType).det_cartan_pos
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos.le
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ζ : k) (show 0 < n by omega)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hz
      exact ζ.ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, Units.ext (by
      rw [hn, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0, hz])⟩
  obtain ⟨c, θ, h⟩ := FurtherTheory.TiltingRibbon.exists_isRibbonStructure C s
    (T := IsRibbonStructure.tiltingModules C (s ^ C.index))
  obtain ⟨b, hb, hθ⟩ := FurtherTheory.TiltingRibbon.exists_braidedCategory_isRibbon h
  obtain rfl : (fun X Y => @BraidedCategory.braiding _ _ _ b X Y) = c := funext₂ hb
  have e : TensorCat.pivotalTwist (IsRibbonStructure.tiltingModules C (s ^ C.index)).FullSubcategory
      PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality = θ := by
    ext X
    rw [h.2 X, TensorCat.pivotalTwist_hom_app_eq_rightPartialTrace]
    rfl
  exact TensorCat.isSpherical_of_isRibbon_pivotalTwist (e ▸ hθ)

/-- Over an algebraically closed field of any characteristic, the setting of the source, the class
of a homomorphism `f : X ⟶ Y` of tilting modules in the semisimplified category is zero exactly
when the quantum trace of `f ≫ g` vanishes for every `g : Y ⟶ X`. -/
theorem functor_map_eq_zero_iff_of_isAlgClosed
    {X Y : (IsRibbonStructure.tiltingModules C ζ).FullSubcategory} (f : X ⟶ Y) :
    (semisimplification.functor C ζ).map f = 0 ↔
      ∀ g : Y ⟶ X, Hopf.quantumTraceB X.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) (f ≫ g).hom.1 = 0 :=
  haveI := isSpherical_of_isAlgClosed C ζ
  functor_map_eq_zero_iff C ζ f

/-- Over an algebraically closed field of any characteristic the unit object of the semisimplified
category is not a zero object. -/
theorem not_isZero_unit_of_isAlgClosed : ¬ Limits.IsZero (𝟙_ (semisimplification C ζ)) :=
  haveI := isSpherical_of_isAlgClosed C ζ
  not_isZero_unit C ζ

end AlgClosed

section RankOne

variable {k : Type u} [Field k] (ζ : kˣ)

/-- The Hopf algebra structure of quantum `sl₂` over every field. -/
noncomputable local instance :
    HopfAlgebra k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ) :=
  RestrictedUq.hopfAlgebraOfIsFiniteType _ k ζ Fact.out

local instance : Fact ((inferInstance :
      HopfAlgebra k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ)) =
    RestrictedUq.hopfAlgebraOfIsFiniteType _ k ζ Fact.out) :=
  ⟨rfl⟩

/-- For quantum `sl₂`, over every field and at every value of the parameter, the tilting modules
form a spherical category. -/
theorem isSpherical_typeA_one :
    IsSpherical (IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ).FullSubcategory := by
  let hg := FurtherTheory.isPivotalElem_K_twoRho_of_eq (C := CartanDatum.typeA 1) (k := k) (ζ := ζ)
    Fact.out rfl
  let _ := Hopf.FDRep.pivotalCategory hg
  have : IsSpherical (Hopf.FDRep k
      (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ)) :=
    (Hopf.FDRep.isSpherical_iff hg).2 fun M f => by
      rw [RestrictedUq.antipode_K_ofIsFiniteType, CartanDatum.twoRho_typeA_one]
      exact trace_K_root_comp_eq (CartanDatum.typeA 1) ζ 0 M f
  exact (IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ).isSpherical_fullSubcategory
    IsRibbonStructure.fact_rightDual.out

/-- For quantum `sl₂` the quantum dimension of the Weyl module of highest weight `n` is the quantum
integer `[n + 1]` at `ζ`. -/
theorem quantumTrace_id_rankOneWeyl (n : ℕ) :
    Hopf.quantumTraceB (rankOneWeyl (CartanDatum.typeA 1) ζ n).ρ
      (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
        (CartanDatum.typeA 1).twoRho) LinearMap.id = qInt ζ ((n : ℤ) + 1) := by
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  have e := trace_K_root_comp_eq (CartanDatum.typeA 1) ζ 0
    (rankOneWeyl (CartanDatum.typeA 1) ζ n) (𝟙 _)
  change LinearMap.trace k _ (WeylModule.action (CartanDatum.typeA 1) k ζ (fun _ => (n : ℤ))
    (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
      (CartanDatum.typeA 1).twoRho) ∘ₗ LinearMap.id) = _
  rw [CartanDatum.twoRho_typeA_one]
  refine e.trans ?_
  change LinearMap.trace k _ (WeylModule.action (CartanDatum.typeA 1) k ζ (fun _ => (n : ℤ))
    (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
      (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) ∘ₗ LinearMap.id) = _
  rw [LinearMap.comp_id,
    trace_K_neg_root_weylModule (CartanDatum.typeA 1) k ζ (fun _ => (n : ℤ)) n rfl 0, hd, pow_one]

/-- For quantum `sl₂` the class of the Weyl module of highest weight `n`, when it is a tilting
module, is not a zero object of the semisimplified category if the quantum integer `[n + 1]`,
its quantum dimension, is not zero. -/
theorem not_isZero_obj_rankOneWeyl (n : ℕ)
    (h : IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ n))
    (hn : qInt ζ ((n : ℤ) + 1) ≠ 0) :
    ¬ Limits.IsZero ((semisimplification.functor (CartanDatum.typeA 1) ζ).obj
      ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩) := fun hz =>
  haveI := isSpherical_typeA_one ζ
  hn ((quantumTrace_id_rankOneWeyl ζ n).symm.trans
    ((isZero_obj_iff (CartanDatum.typeA 1) ζ _).1 hz (𝟙 _)))

/-- For quantum `sl₂` every endomorphism of a Weyl module is a scalar multiple of the identity. -/
theorem exists_eq_smul_id_rankOneWeyl (n : ℕ)
    (h : IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ n))
    (g : (⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩ :
      (IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ).FullSubcategory) ⟶ ⟨_, h⟩) :
    ∃ c : k, g = c • 𝟙 _ := by
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isRepHom_weylModule (CartanDatum.typeA 1) k ζ
    (fun _ => (n : ℤ)) n rfl g.hom.2
  refine ⟨c, ?_⟩
  ext : 1
  exact Hopf.FDRep.hom_ext hc

/-- For quantum `sl₂` the class of the Weyl module of highest weight `n`, when it is a tilting
module, is a zero object of the semisimplified category if the quantum integer `[n + 1]` is
zero: the endomorphisms of the module are the scalars and its quantum dimension is zero, so its
identity is negligible. -/
theorem isZero_obj_rankOneWeyl (n : ℕ)
    (h : IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ n))
    (h0 : qInt ζ ((n : ℤ) + 1) = 0) :
    Limits.IsZero ((semisimplification.functor (CartanDatum.typeA 1) ζ).obj
      ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩) := by
  have := isSpherical_typeA_one ζ
  refine (isZero_obj_iff (CartanDatum.typeA 1) ζ _).2 fun g => ?_
  obtain ⟨c, rfl⟩ := exists_eq_smul_id_rankOneWeyl ζ n h g
  refine (congrArg (LinearMap.trace k _) (LinearMap.comp_smul _ c _)).trans ?_
  rw [map_smul]
  exact (congrArg (c • ·) ((quantumTrace_id_rankOneWeyl ζ n).trans h0)).trans (smul_zero c)

/-- For quantum `sl₂` the Weyl module of highest weight `n` is a tilting module when the quantum
factorial `[n]!` at `ζ` is not zero. -/
theorem tiltingModules_rankOneWeyl (n : ℕ) (h : qFactorial ζ n ≠ 0) :
    IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ n) := by
  have : Fact (@CartanDatum.IsFiniteType _ (CartanDatum.typeA 1) Unique.fintype) :=
    ⟨(Fact.out : (CartanDatum.typeA 1).IsFiniteType)⟩
  refine FurtherTheory.TiltingRibbon.tiltingModules_rankOneWeyl (CartanDatum.typeA 1) ζ n
    fun j hj => h ?_
  rw [show (CartanDatum.typeA 1).d default = 1 from rfl, pow_one] at hj
  rw [← qBinomial_mul_qFactorial ζ (Nat.lt_succ_iff.1 j.isLt), hj, zero_mul]

/-- Quantum `sl₂` at a root of unity: when `ζ ^ 2` has order `ℓ ≥ 2`, the Weyl modules of
highest weights `0, …, ℓ - 2` are tilting modules whose classes are not zero objects of the
semisimplified category. -/
theorem not_isZero_obj_rankOneWeyl_of_lt_orderOf (hℓ : 2 ≤ orderOf (ζ ^ 2)) (n : ℕ)
    (hn : n + 1 < orderOf (ζ ^ 2)) :
    ∃ h : IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
        (rankOneWeyl (CartanDatum.typeA 1) ζ n),
      ¬ Limits.IsZero ((semisimplification.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩) := by
  refine ⟨tiltingModules_rankOneWeyl ζ n (qFactorial_ne_zero_of_lt_orderOf ζ hℓ (by omega)),
    not_isZero_obj_rankOneWeyl ζ n _ ?_⟩
  have e : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, Ne, qInt_natCast_eq_zero_iff_orderOf_dvd ζ hℓ]
  exact fun hdvd => absurd (Nat.le_of_dvd (Nat.succ_pos n) hdvd) (by omega)

/-- Quantum `sl₂` at a root of unity: when `ζ ^ 2` has order `ℓ ≥ 2`, the Weyl module of
highest weight `ℓ - 1`, the Steinberg module, is a tilting module, not zero, whose class is a
zero object of the semisimplified category. -/
theorem isZero_obj_rankOneWeyl_of_orderOf (hℓ : 2 ≤ orderOf (ζ ^ 2)) :
    ∃ h : IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
        (rankOneWeyl (CartanDatum.typeA 1) ζ (orderOf (ζ ^ 2) - 1)),
      Limits.IsZero ((semisimplification.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ (orderOf (ζ ^ 2) - 1), h⟩) := by
  refine ⟨tiltingModules_rankOneWeyl ζ _ (qFactorial_ne_zero_of_lt_orderOf ζ hℓ (by omega)),
    isZero_obj_rankOneWeyl ζ _ _ ?_⟩
  have e : ((orderOf (ζ ^ 2) - 1 : ℕ) : ℤ) + 1 = ((orderOf (ζ ^ 2) : ℕ) : ℤ) := by
    have : 1 ≤ orderOf (ζ ^ 2) := by omega
    push_cast [Nat.cast_sub this]
    ring
  rw [e, qInt_natCast_eq_zero_iff_orderOf_dvd ζ hℓ]

/-- For quantum `sl₂` every endomorphism of the class of a Weyl module that is a tilting module
is a scalar multiple of the identity, as for a simple object. -/
theorem exists_eq_smul_id_obj_rankOneWeyl (n : ℕ)
    (h : IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ n))
    (f : (semisimplification.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩ ⟶
      (semisimplification.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩) :
    ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨g, rfl⟩ := functor_map_surjective (CartanDatum.typeA 1) ζ _ _ f
  obtain ⟨c, rfl⟩ := exists_eq_smul_id_rankOneWeyl ζ n h g
  have : (semisimplification.functor (CartanDatum.typeA 1) ζ).Linear k :=
    TensorIdeal.quotientFunctor_linear _
  exact ⟨c, by rw [Functor.map_smul, CategoryTheory.Functor.map_id]⟩

/-- The quantum integer `[2]` is `ζ + ζ⁻¹`. -/
theorem qInt_one_add_one : qInt ζ (((1 : ℕ) : ℤ) + 1) = (ζ : k) + ((ζ⁻¹ : kˣ) : k) := by
  have h5 : ((1 : ℕ) : ℤ) + 1 = ((2 : ℕ) : ℤ) := rfl
  rw [h5, qInt_natCast]
  simp [Finset.sum_range_succ]

/-- For quantum `sl₂` the natural module is a tilting module, over every field. -/
theorem tiltingModules_rankOneWeyl_one :
    IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ 1) := by
  have : Fact (@CartanDatum.IsFiniteType _ (CartanDatum.typeA 1) Unique.fintype) :=
    ⟨(Fact.out : (CartanDatum.typeA 1).IsFiniteType)⟩
  exact FurtherTheory.TiltingRibbon.tiltingModules_rankOneWeyl_one (CartanDatum.typeA 1) ζ

/-- For quantum `sl₂` the class of the natural module, of quantum dimension `ζ + ζ⁻¹`, is not
isomorphic to the unit object of the semisimplified category when `ζ + ζ⁻¹ ≠ 1`. -/
theorem not_iso_unit_rankOneWeyl_one (hζ : (ζ : k) + ((ζ⁻¹ : kˣ) : k) ≠ 1) :
    IsEmpty ((semisimplification.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ 1, tiltingModules_rankOneWeyl_one ζ⟩ ≅
      (semisimplification.functor (CartanDatum.typeA 1) ζ).obj
        (𝟙_ (IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ).FullSubcategory)) :=
  haveI := isSpherical_typeA_one ζ
  ⟨fun e => hζ ((qInt_one_add_one ζ).symm.trans ((quantumTrace_id_rankOneWeyl ζ 1).symm.trans
    ((quantumTrace_id_eq_of_iso (CartanDatum.typeA 1) ζ e).trans
      (quantumTrace_id_unit (CartanDatum.typeA 1) ζ))))⟩

/-- For quantum `sl₂` the classes of two Weyl modules that are tilting modules of non-zero
quantum dimension are isomorphic in the semisimplified category only if the highest weights are
equal: the surviving classes are pairwise distinct. -/
theorem eq_of_iso_obj_rankOneWeyl (n m : ℕ)
    (h : IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ n))
    (h' : IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ m))
    (hn : qInt ζ ((n : ℤ) + 1) ≠ 0) (hm : qInt ζ ((m : ℤ) + 1) ≠ 0)
    (e : (semisimplification.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩ ≅
      (semisimplification.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ m, h'⟩) :
    n = m := by
  have : (semisimplification.functor (CartanDatum.typeA 1) ζ).Linear k :=
    TensorIdeal.quotientFunctor_linear _
  -- an endomorphism whose class is the identity is the identity, for a module of non-zero dimension
  have key : ∀ (j : ℕ) (hj : IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
        (rankOneWeyl (CartanDatum.typeA 1) ζ j)), qInt ζ ((j : ℤ) + 1) ≠ 0 →
      ∀ g : (⟨rankOneWeyl (CartanDatum.typeA 1) ζ j, hj⟩ :
          (IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ).FullSubcategory) ⟶ ⟨_, hj⟩,
        (semisimplification.functor (CartanDatum.typeA 1) ζ).map g = 𝟙 _ → g = 𝟙 _ := by
    intro j hj hq g hg
    obtain ⟨c, rfl⟩ := exists_eq_smul_id_rankOneWeyl ζ j hj g
    rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hg
    have h1 : (c - 1) • 𝟙 ((semisimplification.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ j, hj⟩) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact hg
    rcases smul_eq_zero.1 h1 with h2 | h2
    · rw [sub_eq_zero.1 h2, one_smul]
    · exact absurd ((Limits.IsZero.iff_id_eq_zero _).2 h2)
        (not_isZero_obj_rankOneWeyl ζ j hj hq)
  obtain ⟨a, ha⟩ := functor_map_surjective (CartanDatum.typeA 1) ζ _ _ e.hom
  obtain ⟨b, hb⟩ := functor_map_surjective (CartanDatum.typeA 1) ζ _ _ e.inv
  have hab := key n h hn (a ≫ b) (by rw [Functor.map_comp, ha, hb, e.hom_inv_id])
  have hba := key m h' hm (b ≫ a) (by rw [Functor.map_comp, ha, hb, e.inv_hom_id])
  have e' : (rankOneWeyl (CartanDatum.typeA 1) ζ n).V ≃ₗ[k]
      (rankOneWeyl (CartanDatum.typeA 1) ζ m).V :=
    LinearEquiv.ofLinearMap a.hom.1 b.hom.1
      (congrArg (fun f => f.hom.1) hba) (congrArg (fun f => f.hom.1) hab)
  have hfin := ((WeylModule.rankOneCoord (CartanDatum.typeA 1) k ζ (fun _ => (n : ℤ)) n
    rfl).symm.trans (e'.trans (WeylModule.rankOneCoord (CartanDatum.typeA 1) k ζ
      (fun _ => (m : ℤ)) m rfl))).finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hfin
  omega

/-- Quantum `sl₂` at a root of unity: when `ζ ^ 2` has order `ℓ ≥ 2`, the classes of the Weyl
modules of highest weights `0, …, ℓ - 2` in the semisimplified category are pairwise not
isomorphic. -/
theorem eq_of_iso_obj_rankOneWeyl_of_lt_orderOf (hℓ : 2 ≤ orderOf (ζ ^ 2)) (n m : ℕ)
    (hn : n + 1 < orderOf (ζ ^ 2)) (hm : m + 1 < orderOf (ζ ^ 2))
    (h : IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ n))
    (h' : IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ m))
    (e : (semisimplification.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩ ≅
      (semisimplification.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ m, h'⟩) :
    n = m := by
  have key : ∀ j : ℕ, j + 1 < orderOf (ζ ^ 2) → qInt ζ ((j : ℤ) + 1) ≠ 0 := by
    intro j hj
    have e : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, Ne, qInt_natCast_eq_zero_iff_orderOf_dvd ζ hℓ]
    exact fun hdvd => absurd (Nat.le_of_dvd (Nat.succ_pos j) hdvd) (by omega)
  exact eq_of_iso_obj_rankOneWeyl ζ n m h h' (key n hn) (key m hm) e

/-- Something that fails: at a parameter with `ζ ^ 2 = -1` the natural module of quantum `sl₂`
is a tilting module, not zero, of quantum dimension `ζ + ζ⁻¹ = 0`, and its class is a zero
object; so the functor to the semisimplified category is not faithful there, and the
semisimplified category is not the category of tilting modules itself. -/
theorem not_faithful_of_sq_eq_neg_one (hζ : (ζ : k) ^ 2 = -1) :
    ¬ (semisimplification.functor (CartanDatum.typeA 1) ζ).Faithful := by
  intro hF
  have h4 : qInt ζ (((1 : ℕ) : ℤ) + 1) = 0 := by
    have h1 : (ζ : k) * ((ζ⁻¹ : kˣ) : k) = 1 := Units.mul_inv _
    rw [qInt_one_add_one]
    linear_combination ((ζ⁻¹ : kˣ) : k) * hζ - (ζ : k) * h1
  have hz := isZero_obj_rankOneWeyl ζ 1 (tiltingModules_rankOneWeyl_one ζ) h4
  have h0 := hF.map_injective (hz.eq_of_src
    ((semisimplification.functor (CartanDatum.typeA 1) ζ).map (𝟙 _))
    ((semisimplification.functor (CartanDatum.typeA 1) ζ).map 0))
  have hnt := nontrivial_rankOneWeyl (CartanDatum.typeA 1) ζ 1
  obtain ⟨v, hv⟩ := exists_ne (0 : (rankOneWeyl (CartanDatum.typeA 1) ζ 1).V)
  exact hv (congrArg (fun f => f.hom.1 v) h0)

/-- The case of the source, in every characteristic: over an algebraically closed field `k` and for
every `ℓ ≥ 2` that is not zero in `k` there is a root of unity `ζ` with `ζ ^ 2` of order `ℓ`, and in
the semisimplified category of tilting modules of quantum `sl₂` at `ζ` the classes of the Weyl
modules of highest weights `0, …, ℓ - 2` are not zero objects, while the class of the Weyl module of
highest weight `ℓ - 1` is a zero object. -/
theorem exists_orderOf_sq_eq [IsAlgClosed k] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hk : (ℓ : k) ≠ 0) :
    ∃ ζ : kˣ, orderOf (ζ ^ 2) = ℓ ∧
      (∀ n : ℕ, n + 1 < ℓ →
        ∃ h : IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
            (rankOneWeyl (CartanDatum.typeA 1) ζ n),
          ¬ Limits.IsZero ((semisimplification.functor (CartanDatum.typeA 1) ζ).obj
            ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩)) ∧
      ∃ h : IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) ζ
          (rankOneWeyl (CartanDatum.typeA 1) ζ (ℓ - 1)),
        Limits.IsZero ((semisimplification.functor (CartanDatum.typeA 1) ζ).obj
          ⟨rankOneWeyl (CartanDatum.typeA 1) ζ (ℓ - 1), h⟩) := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : kˣ, orderOf (ζ ^ 2) = ℓ := by
    have : NeZero (ℓ : k) := ⟨hk⟩
    obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k ℓ
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ω two_pos
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hω.ne_zero (by omega) (by rw [← hz, zero_pow two_ne_zero])
    refine ⟨Units.mk0 z hz0, ?_⟩
    rw [← orderOf_units, Units.val_pow_eq_pow_val, Units.val_mk0, hz, ← hω.eq_orderOf]
  subst hζ
  exact ⟨ζ, rfl, fun n hn => not_isZero_obj_rankOneWeyl_of_lt_orderOf ζ hℓ n hn,
    isZero_obj_rankOneWeyl_of_orderOf ζ hℓ⟩

end RankOne

end SemisimplificationSanity

end Tilting
