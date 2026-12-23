import Canon.Other.Proofs.Category.DualClosed
import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.PositiveRoots
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Universal
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.TrivialTilting
import Canon.Other.Proofs.QuantumGroup.RMatrixAction

/-!
# Tilting modules of quantum `sl₂` at a parameter of square one

For `ζ ^ 2 = 1` and `s ^ 2 = ζ` only the Cartan part of the R-matrix remains: the braiding is
`v ⊗ w ↦ s^(a b) w ⊗ v` on vectors of weights `a`, `b`, and the twist is `t^(a²)` on weight `a`,
for any `t` with `t ^ 2 = ζ`; the twist of the R-matrix has `t = s ζ`.

## Main definitions and results

* `Canon.LusztigSpecialisation.cartanBraided`, `cartanRibbon`
* `Canon.LusztigSpecialisation.isRMatrixCommutor_cartanBraiding`,
  `isInverseRibbonAction_cartanTwist`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open scoped TensorProduct

namespace Canon

namespace LusztigSpecialisation

section General

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] {M : Type*} [AddCommGroup M] [Module k M]

lemma bijective_coeLinearMap_weightSpace [DecidableEq (I → ℤ)] (hV : IsTypeOne D ζ V) :
    Function.Bijective (DirectSum.coeLinearMap (weightSpace D ζ V)) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_weightSpace hV

open scoped Classical in
/-- The linear map on a module of type one with given values on each weight space. -/
def weightLift (hV : IsTypeOne D ζ V) (F : ∀ μ, weightSpace D ζ V μ →ₗ[k] M) : V →ₗ[k] M :=
  DirectSum.toModule k _ M F ∘ₗ
    (LinearEquiv.ofBijective _ (bijective_coeLinearMap_weightSpace hV)).symm.toLinearMap

open scoped Classical in
lemma weightLift_apply (hV : IsTypeOne D ζ V) (F : ∀ μ, weightSpace D ζ V μ →ₗ[k] M) {μ : I → ℤ}
    {v : V} (hv : v ∈ weightSpace D ζ V μ) : weightLift hV F v = F μ ⟨v, hv⟩ := by
  have e : (LinearEquiv.ofBijective _ (bijective_coeLinearMap_weightSpace hV)).symm v =
      DirectSum.lof k (I → ℤ) (fun μ => weightSpace D ζ V μ) μ ⟨v, hv⟩ :=
    (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_of _ μ ⟨v, hv⟩).symm
  rw [weightLift, LinearMap.comp_apply, LinearEquiv.coe_coe, e, DirectSum.toModule_lof]

/-- The operator by a scalar on each weight space. -/
def weightScale (hV : IsTypeOne D ζ V) (c : (I → ℤ) → k) : V →ₗ[k] V :=
  weightLift hV fun μ => c μ • (weightSpace D ζ V μ).subtype

lemma weightScale_apply (hV : IsTypeOne D ζ V) (c : (I → ℤ) → k) {μ : I → ℤ} {v : V}
    (hv : v ∈ weightSpace D ζ V μ) : weightScale hV c v = c μ • v := by
  rw [weightScale, weightLift_apply hV _ hv]; rfl

/-- Linear maps out of a module of type one agree when they agree on weight vectors. -/
lemma ext_weight (hV : IsTypeOne D ζ V) {f g : V →ₗ[k] M}
    (h : ∀ μ, ∀ v ∈ weightSpace D ζ V μ, f v = g v) : f = g := by
  refine LinearMap.ext fun v => ?_
  refine Submodule.iSup_induction (motive := fun v => f v = g v) _
    (show v ∈ ⨆ μ, weightSpace D ζ V μ by rw [hV]; trivial) h (by simp) ?_
  intro a b ha hb
  rw [map_add, map_add, ha, hb]

lemma ext_weight_tmul {W : Type*} [AddCommGroup W] [Module k W]
    [Module (LusztigSpecialisation D ζ) W] [IsScalarTower k (LusztigSpecialisation D ζ) W]
    (hV : IsTypeOne D ζ V) (hW : IsTypeOne D ζ W) {f g : V ⊗[k] W →ₗ[k] M}
    (h : ∀ μ, ∀ v ∈ weightSpace D ζ V μ, ∀ ν, ∀ w ∈ weightSpace D ζ W ν,
      f (v ⊗ₜ w) = g (v ⊗ₜ w)) : f = g :=
  TensorProduct.curry_injective <| ext_weight hV fun μ v hv =>
    ext_weight hW fun ν w hw => h μ v hv ν w hw

lemma ext_weight_tmul₃ {W U : Type*} [AddCommGroup W] [Module k W]
    [Module (LusztigSpecialisation D ζ) W] [IsScalarTower k (LusztigSpecialisation D ζ) W]
    [AddCommGroup U] [Module k U] [Module (LusztigSpecialisation D ζ) U]
    [IsScalarTower k (LusztigSpecialisation D ζ) U]
    (hV : IsTypeOne D ζ V) (hW : IsTypeOne D ζ W) (hU : IsTypeOne D ζ U)
    {f g : (V ⊗[k] W) ⊗[k] U →ₗ[k] M}
    (h : ∀ μ, ∀ v ∈ weightSpace D ζ V μ, ∀ ν, ∀ w ∈ weightSpace D ζ W ν,
      ∀ τ, ∀ u ∈ weightSpace D ζ U τ, f (v ⊗ₜ w ⊗ₜ u) = g (v ⊗ₜ w ⊗ₜ u)) : f = g :=
  TensorProduct.curry_injective <| ext_weight_tmul hV hW fun μ v hv ν w hw =>
    ext_weight hU fun τ u hu => h μ v hv ν w hw τ u hu

lemma ext_weight_tmul₃' {W U : Type*} [AddCommGroup W] [Module k W]
    [Module (LusztigSpecialisation D ζ) W] [IsScalarTower k (LusztigSpecialisation D ζ) W]
    [AddCommGroup U] [Module k U] [Module (LusztigSpecialisation D ζ) U]
    [IsScalarTower k (LusztigSpecialisation D ζ) U]
    (hV : IsTypeOne D ζ V) (hW : IsTypeOne D ζ W) (hU : IsTypeOne D ζ U)
    {f g : V ⊗[k] (W ⊗[k] U) →ₗ[k] M}
    (h : ∀ μ, ∀ v ∈ weightSpace D ζ V μ, ∀ ν, ∀ w ∈ weightSpace D ζ W ν,
      ∀ τ, ∀ u ∈ weightSpace D ζ U τ, f (v ⊗ₜ (w ⊗ₜ u)) = g (v ⊗ₜ (w ⊗ₜ u))) : f = g :=
  TensorProduct.curry_injective <| ext_weight hV fun μ v hv =>
    ext_weight_tmul hW hU fun ν w hw τ u hu => h μ v hv ν w hw τ u hu

/-- A morphism of modules maps weight spaces into weight spaces. -/
lemma hom_mem_weightSpace {X Y : FinDimModule k (LusztigSpecialisation D ζ)} (f : X ⟶ Y)
    {μ : I → ℤ} {x : X} (hx : x ∈ weightSpace D ζ X μ) :
    f.hom.hom.hom x ∈ weightSpace D ζ Y μ := by
  have hf : ∀ a, Y.action a (f.hom.hom.hom x) = f.hom.hom.hom (X.action a x) := fun a =>
    (LinearMap.congr_fun (f.comm a) x).symm
  refine mem_weightSpace.2 ⟨fun i => ?_, fun i t => ?_⟩
  · rw [FinDimModule.smul_def, hf, ← FinDimModule.smul_def X, (mem_weightSpace.1 hx).1 i, map_smul]
  · rw [FinDimModule.smul_def, hf, ← FinDimModule.smul_def X, (mem_weightSpace.1 hx).2 i, map_smul]

/-- A linear map that commutes with the divided powers and the `K γ` commutes with the algebra. -/
lemma comp_action_of_generators {X Y : FinDimModule k (LusztigSpecialisation D ζ)} (f : X →ₗ[k] Y)
    (hE : ∀ i r, f ∘ₗ X.action (ofForm D ζ (lusztigForm.dividedE D i r)) =
      Y.action (ofForm D ζ (lusztigForm.dividedE D i r)) ∘ₗ f)
    (hF : ∀ i r, f ∘ₗ X.action (ofForm D ζ (lusztigForm.dividedF D i r)) =
      Y.action (ofForm D ζ (lusztigForm.dividedF D i r)) ∘ₗ f)
    (hK : ∀ γ, f ∘ₗ X.action (ofForm D ζ (lusztigForm.K D γ)) =
      Y.action (ofForm D ζ (lusztigForm.K D γ)) ∘ₗ f)
    (a : LusztigSpecialisation D ζ) : f ∘ₗ X.action a = Y.action a ∘ₗ f := by
  have ha : a ∈ Submodule.span k (Set.range (ofForm D ζ)) := by rw [span_range_ofForm]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨u, hu⟩, rfl⟩ := ha
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      rcases hu with (⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨γ, rfl⟩
      exacts [hE i r, hF i r, hK γ]
    | algebraMap c =>
      show f ∘ₗ X.action (ofForm D ζ (algebraMap (LaurentPolynomial ℚ) (lusztigForm D) c)) =
        Y.action (ofForm D ζ (algebraMap (LaurentPolynomial ℚ) (lusztigForm D) c)) ∘ₗ f
      rw [Algebra.algebraMap_eq_smul_one, ofForm_smul, map_one, map_smul, map_smul, map_one,
        map_one]
      exact LinearMap.ext fun x => by simp
    | add u v hu' hv' hu hv =>
      show f ∘ₗ X.action (ofForm D ζ (⟨u, hu'⟩ + ⟨v, hv'⟩)) =
        Y.action (ofForm D ζ (⟨u, hu'⟩ + ⟨v, hv'⟩)) ∘ₗ f
      rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hu, hv]
    | mul u v hu' hv' hu hv =>
      show f ∘ₗ X.action (ofForm D ζ (⟨u, hu'⟩ * ⟨v, hv'⟩)) =
        Y.action (ofForm D ζ (⟨u, hu'⟩ * ⟨v, hv'⟩)) ∘ₗ f
      rw [map_mul, map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, hu, LinearMap.comp_assoc, hv, LinearMap.comp_assoc]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  | smul c a _ ha => rw [map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, ha]

/-- A linear form of weight `μ` on the dual vanishes on vectors of weight `ν` unless `μ + ν = 0`. -/
lemma dual_apply_eq_zero {X : FinDimModule k (LusztigSpecialisation D ζ)} {μ ν : I → ℤ}
    {φ : FinDimModule.dualModule X} (hφ : φ ∈ weightSpace D ζ (FinDimModule.dualModule X) μ)
    {x : X} (hx : x ∈ weightSpace D ζ X ν) (h : μ + ν ≠ 0) :
    DFunLike.coe (F := Module.Dual k X) φ x = 0 := by
  have h₁ := hom_mem_weightSpace (ε_ X (FinDimModule.dualModule X)) (tmul_mem_weightSpace hφ hx)
  exact Submodule.disjoint_def.1
    ((iSupIndep_weightSpace (D := D) (ζ := ζ)
      (V := (𝟙_ (FinDimModule k (LusztigSpecialisation D ζ)) :
        FinDimModule k (LusztigSpecialisation D ζ)))).pairwiseDisjoint h) _ h₁
    (mem_weightSpace_unit _)

end General

section MinusOne

open CartanDatum (typeA)

variable {k : Type} [Field k] [CharZero k] {ζ s : kˣ}

/-- The scalar of the integral power `s ^ n` of a unit. -/
abbrev unitZpow (s : kˣ) (n : ℤ) : k := ((s ^ n : kˣ) : k)

omit [CharZero k] in
lemma unitZpow_mul (a b : ℤ) : unitZpow s a * unitZpow s b = unitZpow s (a + b) := by
  rw [unitZpow, unitZpow, unitZpow, ← Units.val_mul, ← zpow_add]

variable (hs : s ^ 2 = ζ) (hζ : ζ ^ 2 = 1)

omit [CharZero k] in
include hs in
lemma coe_zpow_eq_unitZpow (n : ℤ) : ((ζ ^ n : kˣ) : k) = unitZpow s (2 * n) := by
  rw [unitZpow, zpow_mul, show s ^ (2 : ℤ) = ζ by rw [← hs]; rfl]

omit [CharZero k] in
include hs hζ in
private lemma pw_congr {a b : ℤ} (h : 4 ∣ a - b) : unitZpow s a = unitZpow s b := by
  obtain ⟨c, hc⟩ := h
  have h4 : s ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = 2 * 2 by rfl, zpow_mul, show s ^ (2 : ℤ) = ζ by rw [← hs]; rfl]
    exact hζ
  rw [unitZpow, unitZpow, show a = b + 4 * c by omega, zpow_add, zpow_mul, h4, one_zpow, mul_one]

variable {X Y : FinDimModule k (LusztigSpecialisation (typeA 1) ζ)}

private lemma d_typeA_one (i : Fin 1) : (typeA 1).d i = 1 := rfl

include hs in
lemma action_K_weight {μ : Fin 1 → ℤ} {x : X} (hx : x ∈ weightSpace (typeA 1) ζ X μ)
    (n : ℤ) : X.action (ofForm (typeA 1) ζ (lusztigForm.K (typeA 1) (Finsupp.single 0 n))) x =
      unitZpow s (2 * (μ 0 * n)) • x := by
  rw [← FinDimModule.smul_def X, K_single_smul_of_weight hx, d_typeA_one, pow_one, ← zpow_mul,
    coe_zpow_eq_unitZpow hs]

include hs in
/-- `E^(r)` on a tensor of weight vectors. -/
lemma action_dividedE_tmul {ν : Fin 1 → ℤ} (x : X) {y : Y}
    (hy : y ∈ weightSpace (typeA 1) ζ Y ν) (r : ℕ) :
    (X ⊗ Y : FinDimModule k _).action (ofForm (typeA 1) ζ (lusztigForm.dividedE _ 0 r))
      (x ⊗ₜ[k] y) = ∑ j ∈ Finset.range (r + 1),
        unitZpow s (-2 * ((j : ℤ) * ((r : ℤ) - j)) + 2 * ((ν 0 + 2 * ((r : ℤ) - j)) * j)) •
          (X.action (ofForm _ ζ (lusztigForm.dividedE _ 0 j)) x ⊗ₜ[k]
            Y.action (ofForm _ ζ (lusztigForm.dividedE _ 0 (r - j))) y) := by
  rw [smul_tmul_of_comul_eq_sum (comul_ofForm_of_eq_sum (comul_dividedE_form 0 r)) X Y x y]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hw := dividedE_smul_mem_weightSpace (D := typeA 1) (0 : Fin 1) hy (r - j)
  rw [FinDimModule.smul_def] at hw
  rw [ofForm_smul, evalLaurent_T, map_smul, LinearMap.smul_apply, map_mul (ofForm (typeA 1) ζ),
    map_mul, Module.End.mul_apply, action_K_weight hs hw, TensorProduct.smul_tmul_smul,
    d_typeA_one, coe_zpow_eq_unitZpow hs, unitZpow_mul,
    Nat.cast_sub (Finset.mem_range_succ_iff.1 hj)]
  congr 2
  push_cast
  ring

include hs in
/-- `F^(r)` on a tensor of weight vectors. -/
lemma action_dividedF_tmul {μ : Fin 1 → ℤ} {x : X} (hx : x ∈ weightSpace (typeA 1) ζ X μ)
    (y : Y) (r : ℕ) :
    (X ⊗ Y : FinDimModule k _).action (ofForm (typeA 1) ζ (lusztigForm.dividedF _ 0 r))
      (x ⊗ₜ[k] y) = ∑ j ∈ Finset.range (r + 1),
        unitZpow s (2 * ((j : ℤ) * ((r : ℤ) - j)) + -2 * (μ 0 * ((r : ℤ) - j))) •
          (X.action (ofForm _ ζ (lusztigForm.dividedF _ 0 j)) x ⊗ₜ[k]
            Y.action (ofForm _ ζ (lusztigForm.dividedF _ 0 (r - j))) y) := by
  rw [smul_tmul_of_comul_eq_sum (comul_ofForm_of_eq_sum (lusztigForm.comul_dividedF 0 r)) X Y x y]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ofForm_smul, evalLaurent_T, map_smul, LinearMap.smul_apply, map_mul (ofForm (typeA 1) ζ),
    map_mul, Module.End.mul_apply, action_K_weight hs hx, map_smul, smul_smul,
    ← TensorProduct.smul_tmul', d_typeA_one, coe_zpow_eq_unitZpow hs, unitZpow_mul,
    Nat.cast_sub (Finset.mem_range_succ_iff.1 hj)]
  congr 2
  push_cast
  ring

variable (hX : IsTypeOne (typeA 1) ζ X) (hY : IsTypeOne (typeA 1) ζ Y)

/-- The map `v ⊗ w ↦ s ^ (e a b) • (w ⊗ v)` on vectors of weights `a`, `b`. -/
def cartanSwap (s : kˣ) (e : ℤ) : X ⊗[k] Y →ₗ[k] Y ⊗[k] X :=
  TensorProduct.lift <| weightLift hX fun μ =>
    LinearMap.lcomp k _ (weightScale hY fun ν => unitZpow s (e * (μ 0 * ν 0))) ∘ₗ
      ((TensorProduct.mk k Y X).flip ∘ₗ (weightSpace (typeA 1) ζ X μ).subtype)

lemma cartanSwap_tmul (e : ℤ) {μ ν : Fin 1 → ℤ} {x : X}
    (hx : x ∈ weightSpace (typeA 1) ζ X μ) {y : Y} (hy : y ∈ weightSpace (typeA 1) ζ Y ν) :
    cartanSwap hX hY s e (x ⊗ₜ y) = unitZpow s (e * (μ 0 * ν 0)) • (y ⊗ₜ x) := by
  rw [cartanSwap, TensorProduct.lift.tmul, weightLift_apply hX _ hx]
  show (weightScale hY (fun ν => unitZpow s (e * (μ 0 * ν 0))) y) ⊗ₜ[k] x = _
  rw [weightScale_apply hY _ hy, TensorProduct.smul_tmul']

lemma cartanSwap_comp (e : ℤ) :
    cartanSwap hY hX s (-e) ∘ₗ cartanSwap hX hY s e = LinearMap.id :=
  ext_weight_tmul hX hY fun μ v hv ν w hw => by
    rw [LinearMap.comp_apply, cartanSwap_tmul hX hY e hv hw, map_smul,
      cartanSwap_tmul hY hX (-e) hw hv, smul_smul, unitZpow_mul,
      show e * (μ 0 * ν 0) + -e * (ν 0 * μ 0) = 0 by ring]
    simp [unitZpow]

include hs hζ in
lemma cartanSwap_comp_action (a : LusztigSpecialisation (typeA 1) ζ) :
    cartanSwap hX hY s 1 ∘ₗ (X ⊗ Y : FinDimModule k _).action a =
      (Y ⊗ X : FinDimModule k _).action a ∘ₗ cartanSwap hX hY s 1 := by
  refine comp_action_of_generators (X := X ⊗ Y) (Y := Y ⊗ X) _ (fun i r => ?_) (fun i r => ?_)
    (fun γ => ?_) a
  · obtain rfl := Subsingleton.elim i 0
    refine ext_weight_tmul hX hY fun μ x hx ν y hy => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cartanSwap_tmul hX hY 1 hx hy, map_smul,
      action_dividedE_tmul hs x hy r, action_dividedE_tmul hs y hx r, map_sum, Finset.smul_sum,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range_succ_iff.1 hj
    have hx' := dividedE_smul_mem_weightSpace (D := typeA 1) (0 : Fin 1) hx (r - j)
    have hy' := dividedE_smul_mem_weightSpace (D := typeA 1) (0 : Fin 1) hy j
    rw [FinDimModule.smul_def] at hx' hy'
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hj', map_smul, cartanSwap_tmul hX hY 1 hx' hy',
      smul_smul, smul_smul, unitZpow_mul, unitZpow_mul, Nat.cast_sub hj']
    congr 1
    refine pw_congr hs hζ ⟨(ν 0 + (j : ℤ)) * ((r : ℤ) - j), ?_⟩
    ring
  · obtain rfl := Subsingleton.elim i 0
    refine ext_weight_tmul hX hY fun μ x hx ν y hy => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cartanSwap_tmul hX hY 1 hx hy, map_smul,
      action_dividedF_tmul hs hx y r, action_dividedF_tmul hs hy x r, map_sum, Finset.smul_sum,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range_succ_iff.1 hj
    have hx' := dividedF_smul_mem_weightSpace (D := typeA 1) (0 : Fin 1) hx (r - j)
    have hy' := dividedF_smul_mem_weightSpace (D := typeA 1) (0 : Fin 1) hy j
    rw [FinDimModule.smul_def] at hx' hy'
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hj', map_smul, cartanSwap_tmul hX hY 1 hx' hy',
      smul_smul, smul_smul, unitZpow_mul, unitZpow_mul, Nat.cast_sub hj']
    congr 1
    refine pw_congr hs hζ ⟨-((j : ℤ) * μ 0) + (j : ℤ) * ((r : ℤ) - j), ?_⟩
    ring
  · have hγ : γ = Finsupp.single 0 (γ 0) := Finsupp.unique_single γ
    refine ext_weight_tmul hX hY fun μ x hx ν y hy => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cartanSwap_tmul hX hY 1 hx hy, map_smul, hγ]
    have h₁ : (X ⊗ Y : FinDimModule k _).action
        (ofForm (typeA 1) ζ (lusztigForm.K _ (Finsupp.single 0 (γ 0)))) (x ⊗ₜ[k] y) =
        ((((ζ ^ (typeA 1).d 0) ^ (μ + ν) 0) ^ γ 0 : kˣ) : k) • (x ⊗ₜ[k] y) :=
      K_single_smul_of_weight (V := (X ⊗ Y : FinDimModule k _)) (tmul_mem_weightSpace hx hy) 0 _
    have h₂ : (Y ⊗ X : FinDimModule k _).action
        (ofForm (typeA 1) ζ (lusztigForm.K _ (Finsupp.single 0 (γ 0)))) (y ⊗ₜ[k] x) =
        ((((ζ ^ (typeA 1).d 0) ^ (ν + μ) 0) ^ γ 0 : kˣ) : k) • (y ⊗ₜ[k] x) :=
      K_single_smul_of_weight (V := (Y ⊗ X : FinDimModule k _)) (tmul_mem_weightSpace hy hx) 0 _
    erw [h₁, h₂, map_smul, cartanSwap_tmul hX hY 1 hx hy]
    rw [add_comm ν μ, smul_comm]

/-- The braiding as an isomorphism of modules. -/
def cartanBraidingIso : X ⊗ Y ≅ Y ⊗ X :=
  FinDimModule.isoMk
    (LinearEquiv.toFGModuleCatIso (LinearEquiv.ofLinearMap (cartanSwap hX hY s 1)
      (cartanSwap hY hX s (-1)) (by simpa using cartanSwap_comp hY hX (s := s) (-1))
      (cartanSwap_comp hX hY 1)))
    (cartanSwap_comp_action hs hζ hX hY)

/-- The operator `t ^ (e a²)` on weight `a`. -/
def cartanScale (t : kˣ) (e : ℤ) : X →ₗ[k] X :=
  weightScale hX fun μ => unitZpow t (e * (μ 0 * μ 0))

lemma cartanScale_apply (e : ℤ) {μ : Fin 1 → ℤ} {x : X}
    (hx : x ∈ weightSpace (typeA 1) ζ X μ) :
    cartanScale hX s e x = unitZpow s (e * (μ 0 * μ 0)) • x :=
  weightScale_apply hX _ hx

lemma cartanScale_comp (e : ℤ) : cartanScale hX s (-e) ∘ₗ cartanScale hX s e = LinearMap.id :=
  ext_weight hX fun μ x hx => by
    rw [LinearMap.comp_apply, cartanScale_apply hX e hx, map_smul, cartanScale_apply hX (-e) hx,
      smul_smul, unitZpow_mul, neg_mul, add_neg_cancel]
    simp [unitZpow]

include hs hζ in
lemma cartanScale_comp_action (a : LusztigSpecialisation (typeA 1) ζ) :
    cartanScale hX s 1 ∘ₗ X.action a = X.action a ∘ₗ cartanScale hX s 1 := by
  refine comp_action_of_generators _ (fun i r => ?_) (fun i r => ?_) (fun γ => ?_) a
  · obtain rfl := Subsingleton.elim i 0
    refine ext_weight hX fun μ x hx => ?_
    have hx' := dividedE_smul_mem_weightSpace (D := typeA 1) (0 : Fin 1) hx r
    rw [FinDimModule.smul_def] at hx'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cartanScale_apply hX 1 hx, map_smul,
      cartanScale_apply hX 1 hx']
    congr 1
    refine pw_congr hs hζ ⟨(r : ℤ) * (μ 0 + r), ?_⟩
    ring
  · obtain rfl := Subsingleton.elim i 0
    refine ext_weight hX fun μ x hx => ?_
    have hx' := dividedF_smul_mem_weightSpace (D := typeA 1) (0 : Fin 1) hx r
    rw [FinDimModule.smul_def] at hx'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cartanScale_apply hX 1 hx, map_smul,
      cartanScale_apply hX 1 hx']
    congr 1
    refine pw_congr hs hζ ⟨(r : ℤ) * ((r : ℤ) - μ 0), ?_⟩
    ring
  · have hγ : γ = Finsupp.single 0 (γ 0) := Finsupp.unique_single γ
    refine ext_weight hX fun μ x hx => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cartanScale_apply hX 1 hx, map_smul, hγ,
      action_K_weight hs hx, map_smul, cartanScale_apply hX 1 hx, smul_comm]

/-- The twist as an isomorphism of modules. -/
def cartanTwistIso : X ≅ X :=
  FinDimModule.isoMk
    (LinearEquiv.toFGModuleCatIso (LinearEquiv.ofLinearMap (cartanScale hX s 1)
      (cartanScale hX s (-1)) (by simpa using cartanScale_comp hX (s := s) (-1))
      (cartanScale_comp hX 1)))
    (cartanScale_comp_action hs hζ hX)

omit hX hY in
/-- A morphism carries the twist along. -/
lemma cartanScale_naturality {X Y : FinDimModule k (LusztigSpecialisation (typeA 1) ζ)}
    (hX : IsTypeOne (typeA 1) ζ X) (hY : IsTypeOne (typeA 1) ζ Y) (f : X ⟶ Y) (e : ℤ) :
    cartanScale hY s e ∘ₗ f.hom.hom.hom = f.hom.hom.hom ∘ₗ cartanScale hX s e :=
  ext_weight hX fun μ x hx => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cartanScale_apply hX e hx, map_smul,
      cartanScale_apply hY e (hom_mem_weightSpace f hx)]

omit [CharZero k] in
lemma rMatrixCoefficient_eq_zero {m : Fin [(0 : Fin 1)].length → ℕ} (hζ : ζ ^ 2 = 1)
    (hm : m ≠ 0) : rMatrixCoefficient (typeA 1) ζ [0] m = 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hm
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  rw [d_typeA_one, pow_one, hζ]
  simp [zero_pow (show m r ≠ 0 from hr)]

omit [CharZero k] in
lemma rMatrixCoefficient_zero :
    rMatrixCoefficient (typeA 1) ζ [(0 : Fin 1)] 0 = 1 := by
  simp [rMatrixCoefficient, qFactorial]

section Category

variable [(tiltingModules (typeA 1) ζ).IsMonoidal]

include hs hζ in
/-- The tilting modules braided by `v ⊗ w ↦ s^(a b) w ⊗ v`. -/
@[instance_reducible]
def cartanBraided :
    BraidedCategory (ObjectProperty.FullSubcategory (tiltingModules (typeA 1) ζ)) where
  braiding X Y := ObjectProperty.isoMk _ (cartanBraidingIso hs hζ X.property.1 Y.property.1)
  braiding_naturality_right X Y Z f := ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
    FGModuleCat.hom_ext <| ext_weight_tmul X.property.1 Y.property.1 fun μ x hx ν y hy => by
      show cartanSwap X.property.1 Z.property.1 s 1 (x ⊗ₜ f.hom.hom.hom.hom y) =
        f.hom.hom.hom.hom.rTensor X.obj (cartanSwap X.property.1 Y.property.1 s 1 (x ⊗ₜ y))
      rw [cartanSwap_tmul _ _ 1 hx hy, map_smul, LinearMap.rTensor_tmul,
        cartanSwap_tmul _ _ 1 hx (hom_mem_weightSpace f.hom hy)]
  braiding_naturality_left {X Y} f Z := ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
    FGModuleCat.hom_ext <| ext_weight_tmul X.property.1 Z.property.1 fun μ x hx ν z hz => by
      show cartanSwap Y.property.1 Z.property.1 s 1 (f.hom.hom.hom.hom x ⊗ₜ z) =
        f.hom.hom.hom.hom.lTensor Z.obj (cartanSwap X.property.1 Z.property.1 s 1 (x ⊗ₜ z))
      rw [cartanSwap_tmul _ _ 1 hx hz, map_smul, LinearMap.lTensor_tmul,
        cartanSwap_tmul _ _ 1 (hom_mem_weightSpace f.hom hx) hz]
  hexagon_forward X Y Z := ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
    FGModuleCat.hom_ext <| ext_weight_tmul₃ X.property.1 Y.property.1 Z.property.1
      fun μ x hx ν y hy τ z hz => by
      show (TensorProduct.assoc k Y.obj Z.obj X.obj)
          (cartanSwap X.property.1 (isTypeOne_tensor Y.property.1 Z.property.1) s 1
            (x ⊗ₜ (y ⊗ₜ z))) =
        (cartanSwap X.property.1 Z.property.1 s 1).lTensor Y.obj
          ((TensorProduct.assoc k Y.obj X.obj Z.obj)
            ((cartanSwap X.property.1 Y.property.1 s 1).rTensor Z.obj ((x ⊗ₜ y) ⊗ₜ z)))
      rw [cartanSwap_tmul _ _ 1 hx (tmul_mem_weightSpace hy hz), LinearMap.rTensor_tmul,
        cartanSwap_tmul _ _ 1 hx hy, map_smul, TensorProduct.assoc_tmul,
        ← TensorProduct.smul_tmul', map_smul, TensorProduct.assoc_tmul, map_smul,
        LinearMap.lTensor_tmul, cartanSwap_tmul _ _ 1 hx hz, TensorProduct.tmul_smul, smul_smul,
        unitZpow_mul, Pi.add_apply]
      congr 2
      ring
  hexagon_reverse X Y Z := ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
    FGModuleCat.hom_ext <| ext_weight_tmul₃' X.property.1 Y.property.1 Z.property.1
      fun μ x hx ν y hy τ z hz => by
      show (TensorProduct.assoc k Z.obj X.obj Y.obj).symm
          (cartanSwap (isTypeOne_tensor X.property.1 Y.property.1) Z.property.1 s 1
            ((TensorProduct.assoc k X.obj Y.obj Z.obj).symm (x ⊗ₜ (y ⊗ₜ z)))) =
        (cartanSwap X.property.1 Z.property.1 s 1).rTensor Y.obj
          ((TensorProduct.assoc k X.obj Z.obj Y.obj).symm
            ((cartanSwap Y.property.1 Z.property.1 s 1).lTensor X.obj (x ⊗ₜ (y ⊗ₜ z))))
      rw [TensorProduct.assoc_symm_tmul, cartanSwap_tmul _ _ 1 (tmul_mem_weightSpace hx hy) hz,
        LinearMap.lTensor_tmul, cartanSwap_tmul _ _ 1 hy hz, map_smul,
        TensorProduct.assoc_symm_tmul,
        TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_symm_tmul, map_smul,
        LinearMap.rTensor_tmul, cartanSwap_tmul _ _ 1 hx hz, ← TensorProduct.smul_tmul', smul_smul,
        unitZpow_mul, Pi.add_apply]
      congr 2
      ring

variable [IsClosedUnderRightDuals (tiltingModules (typeA 1) ζ)]

variable {t : kˣ} (ht : t ^ 2 = ζ)

/-- The ribbon structure with twist `t^(a²)` on weight `a`. -/
@[instance_reducible]
def cartanRibbon :
    letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
    letI := cartanBraided hs hζ
    RibbonCategory (ObjectProperty.FullSubcategory (tiltingModules (typeA 1) ζ)) :=
  letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
  letI := cartanBraided hs hζ
  { twist := fun X => ObjectProperty.isoMk _ (cartanTwistIso ht hζ X.property.1)
    twist_naturality := fun {X Y} f => ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
      FGModuleCat.hom_ext (cartanScale_naturality X.property.1 Y.property.1 f.hom 1)
    twist_tensor := fun X Y => ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
      FGModuleCat.hom_ext <|
      ext_weight_tmul X.property.1 Y.property.1 fun μ x hx ν y hy => by
        show cartanScale (isTypeOne_tensor X.property.1 Y.property.1) t 1 (x ⊗ₜ y) =
          TensorProduct.map (cartanScale X.property.1 t 1) (cartanScale Y.property.1 t 1)
            (cartanSwap Y.property.1 X.property.1 s 1
              (cartanSwap X.property.1 Y.property.1 s 1 (x ⊗ₜ y)))
        rw [cartanScale_apply _ 1 (tmul_mem_weightSpace hx hy), cartanSwap_tmul _ _ 1 hx hy,
          map_smul, cartanSwap_tmul _ _ 1 hy hx, map_smul, map_smul, TensorProduct.map_tmul,
          cartanScale_apply _ 1 hx, cartanScale_apply _ 1 hy, TensorProduct.smul_tmul_smul,
          smul_smul, smul_smul, Pi.add_apply]
        congr 1
        rw [unitZpow_mul, unitZpow_mul,
          show (1 : ℤ) * (μ 0 * ν 0) + 1 * (ν 0 * μ 0) = 2 * (μ 0 * ν 0) by ring,
          ← coe_zpow_eq_unitZpow hs, coe_zpow_eq_unitZpow ht, unitZpow_mul]
        congr 2
        ring
    twist_rightDual := fun X => ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
      FGModuleCat.hom_ext <| by
      let W : ObjectProperty.FullSubcategory (tiltingModules (typeA 1) ζ) :=
        DualClosed.dualObj (tiltingModules (typeA 1) ζ) X
      let f : X ⟶ X := (ObjectProperty.isoMk _ (cartanTwistIso ht hζ X.property.1)).hom
      refine ext_weight W.property.1 fun μ φ hφ => ?_
      refine ext_weight (V := X.obj) X.property.1 (f := (_ : Module.Dual k X.obj))
        (g := (_ : Module.Dual k X.obj)) fun ν x hx => ?_
      have key : DFunLike.coe (F := Module.Dual k X.obj) (fᘁ.hom.hom.hom.hom φ) x =
          DFunLike.coe (F := Module.Dual k X.obj) φ (cartanScale X.property.1 t 1 x) :=
        congrArg (fun g => g.hom.hom.hom.hom (φ ⊗ₜ[k] x)) (rightAdjointMate_comp_evaluation f)
      show DFunLike.coe (F := Module.Dual k X.obj) (cartanScale W.property.1 t 1 φ) x =
        DFunLike.coe (F := Module.Dual k X.obj) (fᘁ.hom.hom.hom.hom φ) x
      rw [key, cartanScale_apply _ 1 hφ, cartanScale_apply _ 1 hx]
      show unitZpow t (1 * (μ 0 * μ 0)) • DFunLike.coe (F := Module.Dual k X.obj) φ x =
        DFunLike.coe (F := Module.Dual k X.obj) φ (unitZpow t (1 * (ν 0 * ν 0)) • x)
      refine Eq.trans ?_ (LinearMap.map_smul (φ : Module.Dual k X.obj) _ x).symm
      rcases eq_or_ne (μ + ν) 0 with h | h
      · congr 1
        have h0 : μ 0 = -ν 0 := by
          have := congrFun h 0
          simp at this
          omega
        rw [h0]
        congr 2
        ring
      · rw [dual_apply_eq_zero hφ hx h, smul_zero, smul_zero] }

omit [IsClosedUnderRightDuals (tiltingModules (typeA 1) ζ)] in
/-- On every pair of tilting modules the braiding is the commutor of the R-matrix. -/
theorem isRMatrixCommutor_cartanBraiding
    (X Y : ObjectProperty.FullSubcategory (tiltingModules (typeA 1) ζ)) :
    letI := cartanBraided hs hζ
    IsRMatrixCommutor (typeA 1) ζ s [0] X.obj Y.obj
      (BraidedCategory.braiding X Y).hom.hom.hom.hom.hom := by
  refine ⟨(TensorProduct.comm k X.obj Y.obj).symm.toLinearMap ∘ₗ
    cartanSwap X.property.1 Y.property.1 s 1, ⟨by rw [NaturalModule.weightDenominator_A1, hs],
      NaturalModule.isLongestWord_A1, X.property.1, Y.property.1,
      fun μ ν v hv w hw => ?_⟩, ?_⟩
  · have hne : ∀ m : Fin [(0 : Fin 1)].length → ℕ, m ≠ 0 →
        rMatrixTerm (typeA 1) ζ s [0] X.obj Y.obj m μ ν v w = 0 := fun m hm => by
      rw [rMatrixTerm, rMatrixCoefficient_eq_zero hζ hm, zero_mul, zero_smul]
    refine ⟨(Set.finite_singleton 0).subset fun m hm => by_contra fun h => hm (hne m h), ?_⟩
    rw [finsum_eq_single _ 0 hne, rMatrixTerm, formMonomialE_zero, formMonomialF_zero,
      rMatrixCoefficient_zero,
      NaturalModule.monomialWeight_A1,
      NaturalModule.symmetriserGcd_A1, NaturalModule.weightExponent_A1, LinearMap.comp_apply,
      cartanSwap_tmul _ _ 1 hv hw, map_smul]
    simp [unitZpow]
  · refine LinearMap.ext fun t => ?_
    exact ((TensorProduct.comm k X.obj Y.obj).apply_symm_apply _).symm

omit [(tiltingModules (typeA 1) ζ).IsMonoidal]
  [IsClosedUnderRightDuals (tiltingModules (typeA 1) ζ)] [CharZero k] in
include hs hζ in
/-- The square of the root `s ζ` of the twist of the R-matrix. -/
lemma twistRoot_sq : (s * ζ) ^ 2 = ζ := by rw [mul_pow, hs, hζ, mul_one]

/-- On every tilting module the twist is the action of the inverse ribbon element. -/
theorem isInverseRibbonAction_cartanTwist
    (X : ObjectProperty.FullSubcategory (tiltingModules (typeA 1) ζ)) :
    letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
    letI := cartanBraided hs hζ
    letI := cartanRibbon hs hζ (twistRoot_sq hs hζ)
    IsInverseRibbonAction (typeA 1) ζ s [0] X.obj
      (RibbonCategory.twist X).hom.hom.hom.hom.hom := by
  refine ⟨by rw [NaturalModule.weightDenominator_A1, hs], NaturalModule.isLongestWord_A1,
    inferInstance, X.property.1, fun μ v hv => ?_⟩
  show cartanScale X.property.1 (s * ζ) 1 v ∈ _ ∧
    (Function.support fun m => drinfeldTerm _ ζ s [0] X.obj m μ
      (cartanScale X.property.1 (s * ζ) 1 v)).Finite ∧
    ∑ᶠ m, drinfeldTerm _ ζ s [0] X.obj m μ (cartanScale X.property.1 (s * ζ) 1 v) = _
  have hne : ∀ u : X.obj, ∀ m : Fin [(0 : Fin 1)].length → ℕ, m ≠ 0 →
      drinfeldTerm (typeA 1) ζ s [0] X.obj m μ u = 0 := fun u m hm => by
    rw [drinfeldTerm, rMatrixCoefficient_eq_zero hζ hm, zero_mul, zero_smul]
  refine ⟨by rw [cartanScale_apply _ 1 hv]; exact Submodule.smul_mem _ _ hv,
    (Set.finite_singleton 0).subset fun m hm => by_contra fun h => hm (hne _ m h), ?_⟩
  rw [finsum_eq_single _ 0 (hne _), drinfeldTerm, formMonomialE_zero, formMonomialF_zero,
    rMatrixCoefficient_zero,
    NaturalModule.monomialWeight_A1, NaturalModule.symmetriserGcd_A1,
    NaturalModule.weightExponent_A1, cartanScale_apply _ 1 hv]
  have h2 : (typeA 1).twoRho = Finsupp.single 0 1 := by
    rw [CartanDatum.twoRho, CartanDatum.positiveRoots_A1, finsum_mem_singleton]
  rw [pivotalElement, h2, (mem_weightSpace.1 hv).1 0, d_typeA_one, pow_one, coe_zpow_eq_unitZpow hs]
  simp only [Pi.zero_apply, map_one,
    HopfAlgebra.antipode_one, one_mul, one_smul, smul_smul, Nat.cast_zero, mul_zero]
  have h3 : ∀ n : ℤ, unitZpow (s * ζ) n = unitZpow s (3 * n) := fun n => by
    rw [unitZpow, unitZpow, zpow_mul, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, 
      pow_succ' s 2, hs]
  rw [h3, show ∀ a b : ℤ, ((s ^ a : kˣ) : k) * unitZpow s b = unitZpow s (a + b) from unitZpow_mul]
  congr 1
  obtain ⟨c, hc⟩ := Int.even_mul_pred_self (μ 0)
  refine pw_congr hs hζ ⟨c, ?_⟩
  simp
  linear_combination 2 * hc

end Category

end MinusOne

end LusztigSpecialisation

end Canon

end
