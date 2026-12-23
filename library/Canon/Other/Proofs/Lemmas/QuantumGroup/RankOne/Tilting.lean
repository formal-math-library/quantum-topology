import Canon.Other.Proofs.Category.Spherical
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Braided
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Extension
import Canon.Other.Proofs.Lemmas.QuantumGroup.TiltingFour.Category

/-!
# The tilting modules of quantum `sl₂` as an additive spherical category

At every parameter with a square root the balancing of `K` is the twist of a ribbon structure, so
the two traces of the pivotal structure of `K` agree. The category has finite sums.

## Main results

* `Canon.LusztigSpecialisation.isAdditiveSpherical_rankOne`
* `Canon.LusztigSpecialisation.exists_rankOneBiproduct`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.LusztigSpecialisation

open CartanDatum (typeA)

variable {k : Type} [Field k] [CharZero k] {ζ : kˣ}

/-- Tilting modules of quantum `sl₂` are closed under tensor products. -/
instance isMonoidal_tiltingModules_typeA : (tiltingModules (typeA 1) ζ).IsMonoidal :=
  tiltingModules_isMonoidal_rankOne (typeA 1) (CartanDatum.TypeA.isFiniteType (m := 1))
    (0 : Fin 1) ζ

/-- Tilting modules of quantum `sl₂` are closed under duals. -/
instance isClosedUnderRightDuals_tiltingModules_typeA :
    IsClosedUnderRightDuals (tiltingModules (typeA 1) ζ) :=
  tiltingModules_isClosedUnderRightDuals_rankOne (typeA 1)
    (CartanDatum.TypeA.isFiniteType (m := 1)) (0 : Fin 1) ζ

variable (ζ) in
/-- The category of tilting modules of quantum `sl₂`. -/
abbrev RankOneTilting := (tiltingModules (typeA 1) ζ).FullSubcategory

/-- Tilting modules of quantum `sl₂` have right duals. -/
@[instance_reducible]
def rankOneRightRigid : RightRigidCategory (RankOneTilting ζ) := DualClosed.rightRigidCategory _

attribute [local instance] rankOneRightRigid

/-- Tilting modules of quantum `sl₂` with the pivotal element `K`. -/
@[instance_reducible]
def rankOnePivotal : PivotalCategory (RankOneTilting ζ) := tiltingPivotal ζ

attribute [local instance] rankOnePivotal

/-- The pivotal structure of `K` is spherical on tilting modules. -/
theorem isSpherical_rankOne {s : kˣ} (hs : s ^ 2 = ζ) : IsSpherical (RankOneTilting ζ) := by
  let := rankOneBraided (ζ := ζ) hs
  let R := rMatrixRibbonOf hs (isRankOneBraiding_rankOneBraided (ζ := ζ) hs)
  have key : ∀ (X : RankOneTilting ζ),
      (RibbonCategory.pivotalIso X) = (tiltingPivotal ζ).pivotalIso X :=
    fun X => Iso.ext (pivotalBalancing_comp_drinfeldMorphism X)
  refine ⟨fun {X} f => ?_⟩
  have h := @IsSpherical.trace_eq (RankOneTilting ζ) _ _ _ RibbonCategory.pivotalCategory
    RibbonCategory.isSpherical X f
  simp only [catTrace, rightCatTrace] at h ⊢
  rw [show PivotalCategory.pivotalIso X = RibbonCategory.pivotalIso X from (key X).symm]
  exact h

/-- The tilting modules of quantum `sl₂` form an additive spherical category. -/
theorem isAdditiveSpherical_rankOne {s : kˣ} (hs : s ^ 2 = ζ) :
    IsAdditiveSpherical k (RankOneTilting ζ) where
  trace_eq := (isSpherical_rankOne hs).trace_eq
  finiteDimensional X Y :=
    Module.Finite.of_injective
      ({ toFun := fun f => f.hom, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        (X ⟶ Y) →ₗ[k] (X.obj ⟶ Y.obj))
      fun _ _ h => ObjectProperty.hom_ext _ h
  unit_bijective := by
    have e : ∀ c : k, ((c • 𝟙 (𝟙_ (RankOneTilting ζ))).hom.hom.hom.hom (1 : k) : k) = c :=
      fun c => mul_one c
    refine ⟨fun c d h => (e c).symm.trans ((congrArg (fun f => (f.hom.hom.hom.hom (1 : k) : k))
      h).trans (e d)), fun f => ⟨(f.hom.hom.hom.hom (1 : k) : k), ?_⟩⟩
    exact ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext_ring
      (e _))))

/-- Two tilting modules have a sum among the tilting modules. -/
theorem exists_rankOneBiproduct (A B : RankOneTilting ζ) :
    ∃ (W : RankOneTilting ζ) (inl : A ⟶ W) (inr : B ⟶ W) (fst : W ⟶ A) (snd : W ⟶ B),
      inl ≫ fst = 𝟙 A ∧ inr ≫ snd = 𝟙 B ∧ inl ≫ snd = 0 ∧ inr ≫ fst = 0 ∧
        fst ≫ inl + snd ≫ inr = 𝟙 W := by
  let Y : FinDimModule k (LusztigSpecialisation (typeA 1) ζ) :=
    FinDimModule.of k (LusztigSpecialisation (typeA 1) ζ) (A.obj × B.obj)
  let inl : A.obj ⟶ Y :=
    ⟨FGModuleCat.ofHom (LinearMap.inl k A.obj B.obj), fun a => LinearMap.ext fun x =>
      show ((a • x, (0 : B.obj)) : A.obj × B.obj) = a • (x, (0 : B.obj)) by
        rw [Prod.smul_mk, smul_zero]⟩
  let inr : B.obj ⟶ Y :=
    ⟨FGModuleCat.ofHom (LinearMap.inr k A.obj B.obj), fun a => LinearMap.ext fun x =>
      show (((0 : A.obj), a • x) : A.obj × B.obj) = a • ((0 : A.obj), x) by
        rw [Prod.smul_mk, smul_zero]⟩
  let fst : Y ⟶ A.obj :=
    ⟨FGModuleCat.ofHom (LinearMap.fst k A.obj B.obj), fun _ => LinearMap.ext fun _ => rfl⟩
  let snd : Y ⟶ B.obj :=
    ⟨FGModuleCat.ofHom (LinearMap.snd k A.obj B.obj), fun _ => LinearMap.ext fun _ => rfl⟩
  have hY : tiltingModules (typeA 1) ζ Y := by
    refine ⟨?_, A.property.2.prod B.property.2⟩
    show ⨆ μ, weightSpace (typeA 1) ζ (A.obj × B.obj) μ = ⊤
    refine top_le_iff.mp ?_
    rw [← LinearMap.sup_range_inl_inr, LinearMap.range_eq_map, LinearMap.range_eq_map,
      ← (show ⨆ μ, weightSpace (typeA 1) ζ A.obj μ = ⊤ from A.property.1), Submodule.map_iSup,
      ← (show ⨆ μ, weightSpace (typeA 1) ζ B.obj μ = ⊤ from B.property.1), Submodule.map_iSup]
    refine sup_le (iSup_mono fun μ => ?_) (iSup_mono fun μ => ?_) <;>
    · rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, mem_weightSpace] at hv
      simp [mem_weightSpace, hv.1, hv.2]
  refine ⟨⟨Y, hY⟩, ObjectProperty.homMk inl, ObjectProperty.homMk inr, ObjectProperty.homMk fst,
    ObjectProperty.homMk snd, rfl, rfl, rfl, rfl, ?_⟩
  exact ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext fun ⟨x, y⟩ => show (((x : A.obj), (0 : B.obj)) : A.obj × B.obj) +
      ((0 : A.obj), y) = (x, y) by simp)))

end Canon.LusztigSpecialisation

end
