/-
Tests for the cup and the cap of the natural module of quantum `sl₂`.
-/
import Canon.Published.QuantumGroup.TiltingCupCap
import Canon.Published3.RestrictedSl2.CupCap
import Canon.QuantumGroup.RestrictedBraiding.Sanity

/-!
# Tests

* A closed circle has the value `-(ζ + ζ⁻¹)`, and the two zigzags are straight lines.
* The cup and the cap have the matrices of the cup and the cap of the fundamental tilting module.
* The values of the cap on pure tensors; every homomorphism from the trivial module to `V ⊗ V` is a
  multiple of the cup.
* The braiding of `V ⊗ V` is resolved into two parallel strands and a cap followed by a cup.
-/

namespace Published3.RestrictedSl2.CupCapSanity

open QuantumGroup CategoryTheory MonoidalCategory TensorProduct

universe u

variable {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- The value of the cap on a pure tensor. -/
theorem cap_tmul (v w : Fin 2 → k) :
    (cap ζ).1 (v ⊗ₜ[k] w) = (ζ : k) * v 0 * w 1 - v 1 * w 0 :=
  congrArg (· - v 1 * w 0) (mul_assoc _ _ _).symm

/-- In the basis of the tensors `vᵢ ⊗ vⱼ` the cup has the matrix of the cup of the fundamental
tilting module. -/
theorem repr_cup (i j : Fin 2) :
    ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).repr ((cup ζ).1 (1 : k))
        (i, j) =
      (Published.QuantumGroup.fundamentalTilting.cup ζ).hom.1.1 (i, j) () := by
  have h : (cup ζ).1 (1 : k) = cupVector k ζ := one_smul k _
  change _ = Published.QuantumGroup.fundamentalTilting.cupMatrix ζ (i, j) ()
  rw [h, map_sub, map_smul]
  fin_cases i <;> fin_cases j <;>
    simp [Published.QuantumGroup.fundamentalTilting.cupMatrix]

/-- In the same basis the cap has the matrix of the cap of the fundamental tilting module. -/
theorem cap_single_tmul_single (i j : Fin 2) :
    (cap ζ).1 (Pi.single i 1 ⊗ₜ[k] Pi.single j 1) =
      (Published.QuantumGroup.fundamentalTilting.cap ζ).hom.1.1 () (i, j) := by
  change _ = Published.QuantumGroup.fundamentalTilting.capMatrix ζ () (i, j)
  refine (capForm_tmul ζ _ _).trans ?_
  fin_cases i <;> fin_cases j <;>
    simp [Published.QuantumGroup.fundamentalTilting.capMatrix]

/-- A closed circle has the value `-(ζ + ζ⁻¹)`. -/
theorem cup_comp_cap : cup ζ ≫ cap ζ = (-((ζ : k) + ((ζ⁻¹ : kˣ) : k))) • 𝟙 _ := by
  refine Hopf.FDRep.hom_ext (LinearMap.ext_ring ?_)
  change capForm k ζ ((1 : k) • cupVector k ζ) = -((ζ : k) + ((ζ⁻¹ : kˣ) : k)) * 1
  rw [one_smul, map_sub, map_smul, capForm_tmul, capForm_tmul]
  simp
  ring

/-- A strand that first turns to the left, with a cup and then a cap to its right, is straight. -/
theorem zigzag_left :
    cup ζ ▷ naturalModule ζ ≫ (α_ _ _ _).hom ≫ naturalModule ζ ◁ cap ζ =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  refine Hopf.FDRep.hom_ext (TensorProduct.ext (LinearMap.ext_ring ?_))
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  change TensorProduct.map LinearMap.id (capForm k ζ) (TensorProduct.assoc k _ _ _
    (((1 : k) • cupVector k ζ) ⊗ₜ[k] Pi.single i 1)) =
      (TensorProduct.rid k (Fin 2 → k)).symm ((1 : k) • Pi.single i 1)
  rw [one_smul, one_smul, TensorProduct.rid_symm_apply, TensorProduct.sub_tmul,
    ← TensorProduct.smul_tmul', map_sub, map_smul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_tmul, map_sub, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul,
    capForm_tmul, capForm_tmul]
  fin_cases i
  · simp [TensorProduct.tmul_neg]
  · simp [← TensorProduct.tmul_smul]

/-- The mirrored zigzag is straight, too. -/
theorem zigzag_right :
    naturalModule ζ ◁ cup ζ ≫ (α_ _ _ _).inv ≫ cap ζ ▷ naturalModule ζ =
      (ρ_ _).hom ≫ (λ_ _).inv := by
  refine Hopf.FDRep.hom_ext (TensorProduct.ext ?_)
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring (LinearMap.ext_ring ?_)
  change TensorProduct.map (capForm k ζ) LinearMap.id ((TensorProduct.assoc k _ _ _).symm
    (Pi.single i 1 ⊗ₜ[k] ((1 : k) • cupVector k ζ))) =
      (TensorProduct.lid k (Fin 2 → k)).symm ((1 : k) • Pi.single i 1)
  rw [one_smul, one_smul, TensorProduct.lid_symm_apply, TensorProduct.tmul_sub,
    TensorProduct.tmul_smul, map_sub, map_smul, TensorProduct.assoc_symm_tmul,
    TensorProduct.assoc_symm_tmul, map_sub, map_smul, TensorProduct.map_tmul,
    TensorProduct.map_tmul, capForm_tmul, capForm_tmul]
  fin_cases i
  · simp [TensorProduct.smul_tmul']
  · simp [TensorProduct.neg_tmul]

omit [Algebra ℚ k] in
/-- The associator and the left unit isomorphism of vector spaces, with a scalar. -/
theorem map_smul_lid_assoc_symm {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (c : k) (x : V ⊗[k] W) :
    TensorProduct.map (c • (TensorProduct.lid k V).toLinearMap) LinearMap.id
      ((TensorProduct.assoc k k V W).symm ((1 : k) ⊗ₜ[k] x)) = c • x := by
  have h : (TensorProduct.map (c • (TensorProduct.lid k V).toLinearMap) LinearMap.id) ∘ₗ
      (TensorProduct.assoc k k V W).symm.toLinearMap ∘ₗ TensorProduct.mk k k (V ⊗[k] W) 1 =
        c • LinearMap.id := by
    refine TensorProduct.ext' fun v w => ?_
    simp [TensorProduct.smul_tmul']
  exact LinearMap.congr_fun h x

/-- Every homomorphism from the trivial module to `V ⊗ V` is a multiple of the cup. -/
theorem exists_eq_smul_cup (f : 𝟙_ _ ⟶ naturalModule ζ ⊗ naturalModule ζ) :
    ∃ c : k, f = c • cup ζ := by
  let _ : ExactPairing (naturalModule ζ) (naturalModule ζ) :=
    { coevaluation' := cup ζ
      evaluation' := cap ζ
      coevaluation_evaluation' := zigzag_right ζ
      evaluation_coevaluation' := zigzag_left ζ }
  obtain ⟨h, rfl⟩ := (tensorRightHomEquiv (𝟙_ _) (naturalModule ζ) (naturalModule ζ)
    (naturalModule ζ)).surjective f
  obtain ⟨c, hc⟩ := exists_eq_smul_id_of_isRepHom ((λ_ (naturalModule ζ)).inv ≫ h).2
  have hc' : (λ_ (naturalModule ζ)).inv ≫ h = c • 𝟙 _ := Hopf.FDRep.hom_ext hc
  rw [Iso.inv_comp_eq, Linear.comp_smul, Category.comp_id] at hc'
  refine ⟨c, hc' ▸ Hopf.FDRep.hom_ext (LinearMap.ext_ring ?_)⟩
  exact map_smul_lid_assoc_symm c ((1 : k) • cupVector k ζ)

/-- The braiding of the natural module with itself, at `ζ = s ^ 2`, is resolved into two parallel
strands and a cap followed by a cup. -/
theorem braiding_eq (s : kˣ) :
    RestrictedUq.braiding (CartanDatum.typeA 1) s
        (naturalModule (s ^ (CartanDatum.typeA 1).index)).ρ
        (naturalModule (s ^ (CartanDatum.typeA 1).index)).ρ [0] =
      (s : k) • LinearMap.id + ((s⁻¹ : kˣ) : k) •
        (cap (s ^ (CartanDatum.typeA 1).index) ≫ cup (s ^ (CartanDatum.typeA 1).index)).1 := by
  set ζ := s ^ (CartanDatum.typeA 1).index with hζ
  let e := Tilting.WeylModule.naturalCoord (CartanDatum.typeA 1) k ζ ![1]
    CartanDatum.vecOne_default
  have hfin : Module.Finite k (Tilting.WeylModule (CartanDatum.typeA 1) k ζ ![1]) :=
    Module.Finite.equiv e.symm
  have he := isRepHom_naturalCoord k ζ ![1] CartanDatum.vecOne_default
  have hW := Tilting.isTypeOne_weylModule_of_unique (CartanDatum.typeA 1) k ζ ![1] 1 rfl
  have hV := (isTilting_naturalAction ζ).1
  have hnat := RestrictedUq.braiding_naturality (CartanDatum.typeA 1) s hW hW hV hV [0] he he
  have h0 : e (RestrictedBraiding.v₀ k s) = Pi.single 0 1 :=
    Tilting.WeylModule.naturalCoord_highestWeightVector _ k ζ ![1] CartanDatum.vecOne_default
  have h1 : e (RestrictedBraiding.v₁ k s) = Pi.single 1 1 :=
    Tilting.WeylModule.naturalCoord_lowVector _ k ζ ![1] CartanDatum.vecOne_default
  have b00 := LinearMap.congr_fun hnat (RestrictedBraiding.v₀ k s ⊗ₜ[k] RestrictedBraiding.v₀ k s)
  have b01 := LinearMap.congr_fun hnat (RestrictedBraiding.v₀ k s ⊗ₜ[k] RestrictedBraiding.v₁ k s)
  have b10 := LinearMap.congr_fun hnat (RestrictedBraiding.v₁ k s ⊗ₜ[k] RestrictedBraiding.v₀ k s)
  have b11 := LinearMap.congr_fun hnat (RestrictedBraiding.v₁ k s ⊗ₜ[k] RestrictedBraiding.v₁ k s)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, RestrictedBraiding.braiding_natural_hw_hw,
    map_smul, TensorProduct.map_tmul, LinearEquiv.coe_coe, h0] at b00
  rw [LinearMap.comp_apply, LinearMap.comp_apply, RestrictedBraiding.braiding_natural_hw_low,
    map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe, h0, h1] at b01
  rw [LinearMap.comp_apply, LinearMap.comp_apply, RestrictedBraiding.braiding_natural_low_hw,
    map_add, map_smul, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, h0, h1] at b10
  rw [LinearMap.comp_apply, LinearMap.comp_apply, RestrictedBraiding.braiding_natural_low_low,
    map_smul, TensorProduct.map_tmul, LinearEquiv.coe_coe, h1] at b11
  have hs : ((ζ : kˣ) : k) = (s : k) ^ 2 := by
    rw [hζ, CartanDatum.index_typeA_one, zpow_ofNat, Units.val_pow_eq_pow_val]
  have hs' : ((ζ⁻¹ : kˣ) : k) = ((s⁻¹ : kˣ) : k) ^ 2 := by
    rw [hζ, CartanDatum.index_typeA_one, ← inv_zpow, zpow_ofNat, Units.val_pow_eq_pow_val]
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  have hc (v w : Fin 2 → k) : ((s : k) • LinearMap.id + ((s⁻¹ : kˣ) : k) • (cap ζ ≫ cup ζ).1 :
        (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k) ⊗[k] (Fin 2 → k)) (v ⊗ₜ[k] w) =
      (s : k) • (v ⊗ₜ[k] w) + ((s⁻¹ : kˣ) : k) •
        (((ζ : k) * (v 0 * w 1) - v 1 * w 0) • cupVector k ζ) := rfl
  refine tensorSquare_hom_ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · refine b00.trans ((hc _ _).trans ?_).symm
    simp
  · refine b01.trans ((hc _ _).trans ?_).symm
    rw [cupVector, hs, hs', smul_smul, smul_sub, smul_smul]
    simp only [Fin.zero_eta, Fin.mk_one, Pi.single_eq_same, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Pi.single_eq_of_ne, mul_one, mul_zero, sub_zero]
    match_scalars <;> field_simp
    ring
  · refine b10.trans ((hc _ _).trans ?_).symm
    rw [cupVector, hs, hs', smul_smul, smul_sub, smul_smul]
    simp only [Fin.zero_eta, Fin.mk_one, Pi.single_eq_same, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Pi.single_eq_of_ne, mul_one, mul_zero, zero_sub]
    match_scalars <;> field_simp
    ring
  · refine b11.trans ((hc _ _).trans ?_).symm
    simp

end Published3.RestrictedSl2.CupCapSanity
