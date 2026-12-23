import Canon.Other.Proofs.Lemmas.Category.Ribbon.FunctorDim
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Dimension
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Quotient
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Ribbon

/-!
# Twisting ribbon structures by the parity of weights

A natural monoidal automorphism of the identity that commutes with duals can be multiplied into a
twist. For quantum `sl₂` the sign `(-1) ^ μ` on weight `μ` is one, and it exchanges the twists
prescribed by the two square roots `s`, `-s` of the parameter.

## Main definitions and results

* `Canon.RibbonCategory.mulTwist`
* `Canon.LusztigSpecialisation.parityIso`
* `Canon.LusztigSpecialisation.isInverseRibbonAction_parity`
* `Canon.LusztigSpecialisation.catDim_parityRibbon_weylTilting`
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing TensorProduct

namespace Canon

namespace RibbonCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The ribbon structure with twist `p` followed by the twist of `R`, for a natural monoidal
automorphism `p` of the identity which commutes with duals. -/
@[implicit_reducible]
def mulTwist (R : RibbonCategory C) (p : ∀ X : C, X ≅ X)
    (hn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (p Y).hom = (p X).hom ≫ f)
    (ht : ∀ X Y : C, (p (X ⊗ Y)).hom = (p X).hom ⊗ₘ (p Y).hom)
    (hd : ∀ X : C, (p Xᘁ).hom = (p X).homᘁ) : RibbonCategory C where
  twist X := p X ≪≫ R.twist X
  twist_naturality {X Y} f := by
    simp only [Iso.trans_hom, ← Category.assoc, hn f]
    simp only [Category.assoc, R.twist_naturality f]
  twist_tensor X Y := by
    simp only [Iso.trans_hom, ht, R.twist_tensor, ← MonoidalCategory.tensorHom_comp_tensorHom]
    rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc,
      ← Category.assoc ((p Y).hom ⊗ₘ (p X).hom), BraidedCategory.braiding_naturality,
      Category.assoc]
  twist_rightDual X := by
    rw [Iso.trans_hom, Iso.trans_hom, comp_rightAdjointMate, hd, R.twist_rightDual,
      ← R.twist_rightDual X, ← R.twist_naturality]

end RibbonCategory

namespace LusztigSpecialisation

open CartanDatum (typeA)

variable {k : Type} [Field k] [CharZero k] {ζ : kˣ}

variable (k) in
/-- The sign `(-1) ^ μ` of a weight of `sl₂`. -/
def paritySign (μ : Fin 1 → ℤ) : k := (((-1 : kˣ) ^ μ 0 : kˣ) : k)

omit [CharZero k] in
lemma paritySign_add_two_mul (μ : Fin 1 → ℤ) (n : ℤ) (ν : Fin 1 → ℤ) (h : ν 0 = μ 0 + 2 * n) :
    paritySign k ν = paritySign k μ := by
  rw [paritySign, paritySign, h, zpow_add, zpow_mul,
    show ((-1 : kˣ) ^ (2 : ℤ)) = 1 from neg_one_sq, one_zpow, mul_one]

omit [CharZero k] in
lemma paritySign_mul_self (μ : Fin 1 → ℤ) : paritySign k μ * paritySign k μ = 1 := by
  rw [paritySign, ← Units.val_mul, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, Units.val_one]

variable {X : FinDimModule k (LusztigSpecialisation (typeA 1) ζ)}
  (hX : IsTypeOne (typeA 1) ζ X)

/-- The sign `(-1) ^ μ` on each weight space commutes with the action. -/
lemma weightScale_paritySign_comp_action (a : LusztigSpecialisation (typeA 1) ζ) :
    weightScale hX (paritySign k) ∘ₗ X.action a = X.action a ∘ₗ weightScale hX (paritySign k) := by
  refine comp_action_of_generators (X := X) (Y := X) _ (fun i r => ?_) (fun i r => ?_)
    (fun γ => ?_) a
  all_goals refine ext_weight hX fun μ x hx => ?_
  · obtain rfl := Subsingleton.elim i 0
    have hy := dividedE_smul_mem_weightSpace (D := typeA 1) (0 : Fin 1) hx r
    rw [FinDimModule.smul_def] at hy
    rw [LinearMap.comp_apply, LinearMap.comp_apply, weightScale_apply hX _ hx, map_smul,
      weightScale_apply hX _ hy, paritySign_add_two_mul μ r]
    simp
  · obtain rfl := Subsingleton.elim i 0
    have hy := dividedF_smul_mem_weightSpace (D := typeA 1) (0 : Fin 1) hx r
    rw [FinDimModule.smul_def] at hy
    rw [LinearMap.comp_apply, LinearMap.comp_apply, weightScale_apply hX _ hx, map_smul,
      weightScale_apply hX _ hy, paritySign_add_two_mul μ (-r)]
    simp
    ring
  · obtain ⟨s, rfl⟩ : ∃ n, γ = Finsupp.single 0 n := ⟨γ 0, Finsupp.unique_single γ⟩
    have hy := K_single_smul_of_weight hx (i := (0 : Fin 1)) s
    rw [FinDimModule.smul_def] at hy
    rw [LinearMap.comp_apply, LinearMap.comp_apply, weightScale_apply hX _ hx, map_smul, hy,
      map_smul, weightScale_apply hX _ hx, smul_comm]

/-- The parity of weights as an automorphism of a module of type one. -/
def parityModuleIso : X ≅ X :=
  FinDimModule.isoMk
    (LinearEquiv.toFGModuleCatIso (LinearEquiv.ofLinearMap (weightScale hX (paritySign k))
      (weightScale hX (paritySign k))
      (ext_weight hX fun μ x hx => by
        rw [LinearMap.comp_apply, weightScale_apply hX _ hx, map_smul, weightScale_apply hX _ hx,
          smul_smul, paritySign_mul_self, one_smul, LinearMap.id_apply])
      (ext_weight hX fun μ x hx => by
        rw [LinearMap.comp_apply, weightScale_apply hX _ hx, map_smul, weightScale_apply hX _ hx,
          smul_smul, paritySign_mul_self, one_smul, LinearMap.id_apply])))
    (weightScale_paritySign_comp_action hX)

/-- The parity of weights as an automorphism of a tilting module. -/
def parityIso (X : (tiltingModules (typeA 1) ζ).FullSubcategory) : X ≅ X :=
  ObjectProperty.isoMk _ (parityModuleIso X.property.1)

lemma tiltingMap_parityIso {X : (tiltingModules (typeA 1) ζ).FullSubcategory} {μ : Fin 1 → ℤ}
    {x : X.obj} (hx : x ∈ weightSpace (typeA 1) ζ X.obj μ) :
    tiltingMap (parityIso X).hom x = paritySign k μ • x :=
  weightScale_apply X.property.1 _ hx

/-- The parity is natural. -/
lemma parityIso_naturality {X Y : (tiltingModules (typeA 1) ζ).FullSubcategory} (f : X ⟶ Y) :
    f ≫ (parityIso Y).hom = (parityIso X).hom ≫ f :=
  ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <| FGModuleCat.hom_ext <|
    ext_weight X.property.1 fun μ x hx => by
      show tiltingMap (parityIso Y).hom (tiltingMap f x) =
        tiltingMap f (tiltingMap (parityIso X).hom x)
      rw [tiltingMap_parityIso hx, tiltingMap_parityIso (hom_mem_weightSpace f.hom hx), map_smul]

variable [(tiltingModules (typeA 1) ζ).IsMonoidal]

/-- The parity is monoidal. -/
lemma parityIso_tensor (X Y : (tiltingModules (typeA 1) ζ).FullSubcategory) :
    (parityIso (X ⊗ Y)).hom = (parityIso X).hom ⊗ₘ (parityIso Y).hom :=
  ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <| FGModuleCat.hom_ext <|
    ext_weight_tmul X.property.1 Y.property.1 fun μ x hx ν y hy => by
      show tiltingMap (parityIso (X ⊗ Y)).hom (x ⊗ₜ[k] y) =
        TensorProduct.map (tiltingMap (parityIso X).hom) (tiltingMap (parityIso Y).hom) (x ⊗ₜ y)
      rw [TensorProduct.map_tmul, tiltingMap_parityIso hx, tiltingMap_parityIso hy,
        TensorProduct.smul_tmul_smul,
        tiltingMap_parityIso (X := X ⊗ Y) (x := (x ⊗ₜ[k] y : TensorProduct k X.obj Y.obj))
          (tmul_mem_weightSpace hx hy)]
      rw [paritySign, paritySign, paritySign, ← Units.val_mul, ← zpow_add, Pi.add_apply]

variable [IsClosedUnderRightDuals (tiltingModules (typeA 1) ζ)]

/-- The parity commutes with duals. -/
lemma parityIso_rightDual (X : (tiltingModules (typeA 1) ζ).FullSubcategory) :
    letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
    (parityIso Xᘁ).hom = (parityIso X).homᘁ := by
  let := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
  let W : (tiltingModules (typeA 1) ζ).FullSubcategory :=
    DualClosed.dualObj (tiltingModules (typeA 1) ζ) X
  refine ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <| FGModuleCat.hom_ext <| ?_
  refine ext_weight W.property.1 fun μ φ hφ => ?_
  refine ext_weight (V := X.obj) X.property.1 (f := (_ : Module.Dual k X.obj))
    (g := (_ : Module.Dual k X.obj)) fun ν x hx => ?_
  have key : DFunLike.coe (F := Module.Dual k X.obj)
        (tiltingMap ((parityIso X).homᘁ) φ) x =
      DFunLike.coe (F := Module.Dual k X.obj) φ (tiltingMap (parityIso X).hom x) :=
    congrArg (fun g => g.hom.hom.hom.hom (φ ⊗ₜ[k] x))
      (rightAdjointMate_comp_evaluation (parityIso X).hom)
  show DFunLike.coe (F := Module.Dual k X.obj) (tiltingMap (parityIso W).hom φ) x =
    DFunLike.coe (F := Module.Dual k X.obj) (tiltingMap ((parityIso X).homᘁ) φ) x
  rw [key, tiltingMap_parityIso hx, tiltingMap_parityIso (X := W) hφ]
  show paritySign k μ • DFunLike.coe (F := Module.Dual k X.obj) φ x =
    DFunLike.coe (F := Module.Dual k X.obj) φ (paritySign k ν • x)
  refine Eq.trans ?_ (LinearMap.map_smul (φ : Module.Dual k X.obj) _ x).symm
  rcases eq_or_ne (μ + ν) 0 with h | h
  · have h0 : μ 0 = ν 0 + 2 * -ν 0 := by
      have := congrFun h 0
      simp at this
      omega
    rw [paritySign_add_two_mul ν _ μ h0]
  · rw [dual_apply_eq_zero hφ hx h, smul_zero, smul_zero]

/-- A ribbon structure on the tilting modules, retwisted by the parity. -/
@[implicit_reducible]
def parityRibbon [BraidedCategory (tiltingModules (typeA 1) ζ).FullSubcategory]
    (R : letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
      RibbonCategory (tiltingModules (typeA 1) ζ).FullSubcategory) :
    letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
    RibbonCategory (tiltingModules (typeA 1) ζ).FullSubcategory :=
  letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
  R.mulTwist parityIso parityIso_naturality parityIso_tensor parityIso_rightDual

omit [(tiltingModules (typeA 1) ζ).IsMonoidal]
  [IsClosedUnderRightDuals (tiltingModules (typeA 1) ζ)] in
/-- The inverse ribbon action at the root `-s` is that at `s` times the parity. -/
theorem isInverseRibbonAction_parity {s : kˣ} {X : (tiltingModules (typeA 1) ζ).FullSubcategory}
    {θ : X.obj →ₗ[k] X.obj} (h : IsInverseRibbonAction (typeA 1) ζ (-s) [0] X.obj θ) :
    IsInverseRibbonAction (typeA 1) ζ s [0] X.obj (θ ∘ₗ tiltingMap (parityIso X).hom) := by
  obtain ⟨hs, hw, hfd, ht, hv⟩ := h
  have hs' : s ^ (typeA 1).weightDenominator = ζ := by
    rw [← hs, NaturalModule.weightDenominator_A1, neg_sq]
  refine ⟨hs', hw, hfd, ht, fun μ v hvμ => ?_⟩
  rw [LinearMap.comp_apply, tiltingMap_parityIso hvμ, map_smul]
  obtain ⟨hmem, hfin, hsum⟩ := hv μ v hvμ
  have e : ∀ m, drinfeldTerm (typeA 1) ζ s [0] X.obj m μ (paritySign k μ • θ v) =
      drinfeldTerm (typeA 1) ζ (-s) [0] X.obj m μ (θ v) := fun m => by
    rw [drinfeldTerm, drinfeldTerm, smul_comm (HopfAlgebra.antipode k _ * _) (paritySign k μ) (θ v),
      smul_smul, mul_assoc, paritySign, ← Units.val_mul]
    congr 3
    rw [← neg_one_mul s, mul_zpow, mul_comm ((-1 : kˣ) ^ _)]
    congr 1
    rw [NaturalModule.monomialWeight_A1, NaturalModule.symmetriserGcd_A1,
      NaturalModule.weightExponent_A1]
    obtain ⟨c, hc⟩ := Int.even_mul_succ_self ((μ + ![2 * (m 0 : ℤ)]) 0)
    rw [show μ 0 = -(((1 : ℕ) : ℤ) * ((μ + ![2 * (m 0 : ℤ)]) 0 * (μ + ![2 * (m 0 : ℤ)]) 0)) +
      2 * (c - (m 0 : ℤ)) by simp at hc ⊢; linear_combination hc, zpow_add, zpow_mul,
      show ((-1 : kˣ) ^ (2 : ℤ)) = 1 from neg_one_sq, one_zpow, mul_one]
  refine ⟨Submodule.smul_mem _ _ hmem, ?_, ?_⟩
  · simpa only [e] using hfin
  · simpa only [e] using hsum

omit [(tiltingModules (typeA 1) ζ).IsMonoidal]
  [IsClosedUnderRightDuals (tiltingModules (typeA 1) ζ)] in
/-- On the Weyl module of weight one the parity is minus the identity. -/
lemma parityIso_weylTilting_one {ℓ : ℕ} (hne : ∀ m, m + 1 < ℓ → qNat ζ (m + 1) ≠ 0) (h : 1 < ℓ) :
    (parityIso (weylTilting hne 1 h)).hom = ((-1 : k)) • 𝟙 (weylTilting hne 1 h) := by
  refine ObjectProperty.hom_ext _ (moduleMap_injective (rankOneWeyl_linearMap_ext ?_))
  have e : tiltingMap (parityIso (weylTilting hne 1 h)).hom (rankOneTop ζ 1) =
      (-1 : k) • rankOneTop ζ 1 := by
    rw [tiltingMap_parityIso (X := weylTilting hne 1 h) (rankOneTop_mem 1)]
    simp [paritySign]
    exact neg_one_smul k _
  exact e

/-- Retwisting by the parity changes the sign of the dimension of the module of weight one. -/
theorem catDim_parityRibbon_weylTilting {s : kˣ} (hs : s ^ 2 = ζ)
    [B : BraidedCategory (tiltingModules (typeA 1) ζ).FullSubcategory]
    (hβ : IsRankOneBraiding ζ s) {ℓ : ℕ} (hne : ∀ m, m + 1 < ℓ → qNat ζ (m + 1) ≠ 0) (h : 1 < ℓ) :
    letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
    letI := parityRibbon (rMatrixRibbonOf hs hβ)
    catDim (weylTilting hne 1 h) =
      (-qNat ζ 2) • 𝟙 (𝟙_ (tiltingModules (typeA 1) ζ).FullSubcategory) := by
  let := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
  let V := weylTilting hne 1 h
  let R := rMatrixRibbonOf hs hβ
  have e : @catDim _ _ _ _ (@RibbonCategory.pivotalCategory _ _ _ B _ R) V =
      qNat ζ 2 • 𝟙 (𝟙_ (tiltingModules (typeA 1) ζ).FullSubcategory) := by
    rw [catDim_eq_of_twist_eq_pivotalBalancing (P := tiltingPivotal ζ) V rfl]
    let := tiltingPivotal ζ
    rw [← catTrace_id, ← one_smul k (𝟙 V)]
    refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
      (LinearMap.ext_ring ((catTrace_smul_id_weyl 1 _ 1).trans ?_))))
    show (1 : k) * qNat ζ 2 = qNat ζ 2 * (1 : k)
    exact mul_comm _ _
  rw [@catDim_eq_loop _ _ _ B _ R V Vᘁ _] at e
  let T := parityRibbon R
  show @catDim _ _ _ _ (@RibbonCategory.pivotalCategory _ _ _ B _ T) V = _
  rw [@catDim_eq_loop _ _ _ B _ T V Vᘁ _, neg_smul, ← e]
  show η_ V Vᘁ ≫ ((parityIso V).hom ≫ (R.twist V).hom) ▷ Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ = _
  rw [parityIso_weylTilting_one hne h, Linear.smul_comp, Category.id_comp,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, neg_one_smul]

end LusztigSpecialisation

end Canon

end
