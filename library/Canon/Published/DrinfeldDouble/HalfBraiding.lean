import Mathlib.CategoryTheory.Monoidal.Center
import Canon.Hopf.DrinfeldDoubleInclusion

/-!
# The half-braiding of a representation of the Drinfeld double

Let `H` be a finite-dimensional Hopf algebra over a field `k`, with Drinfeld double `D(H)`. A
representation `V` of `D(H)` is a representation of `H` with an action of the dual `H*`, and this
action is the same as a half-braiding `γ_X : X ⊗ V ≅ V ⊗ X` on the restriction of `V` to `H`. In a
basis `eᵢ` of `H` with dual basis `eⁱ` it is `γ_X (x ⊗ v) = ∑ eⁱ v ⊗ eᵢ x`.

## Main definitions

* `Published.DrinfeldDouble.halfBraidingIso V X`: the isomorphism `X ⊗ V ≅ V ⊗ X`.
* `Published.DrinfeldDouble.halfBraiding V`: the half-braiding that these isomorphisms form.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorProduct Coalgebra
open Hopf (FDRep IsRepHom tensorRep extTensorRep tensorRep_eq_sum)
open Hopf.DrinfeldDouble (inl inr inrBialgHom dualInclusion)

noncomputable section

namespace Published.DrinfeldDouble

section Canonical

variable {k H W N ι κ : Type*} [CommSemiring k] [AddCommMonoid H] [Module k H]
  [AddCommMonoid W] [Module k W] [AddCommMonoid N] [Module k N] [Fintype ι] [Fintype κ]

/-- The element `∑ eⁱ ⊗ eᵢ` of `H* ⊗ H` is natural in `H`: a linear map `θ : H → W` carries it to
`∑ (wʲ ∘ θ) ⊗ wⱼ`. For `θ = id` this says that it does not depend on the basis. -/
theorem sum_coord_apply (b : Module.Basis ι k H) (w : Module.Basis κ k W) (θ : H →ₗ[k] W)
    (B : Module.Dual k H →ₗ[k] W →ₗ[k] N) :
    ∑ i, B (b.coord i) (θ (b i)) = ∑ j, B (w.coord j ∘ₗ θ) (w j) := by
  classical
  have h1 : ∀ i, θ (b i) = ∑ j, w.coord j (θ (b i)) • w j := fun i => (w.sum_repr _).symm
  have h2 : ∀ j, w.coord j ∘ₗ θ = ∑ i, w.coord j (θ (b i)) • b.coord i := fun j =>
    (b.sum_dual_apply_smul_coord (w.coord j ∘ₗ θ)).symm
  conv_lhs => enter [2, i]; rw [h1 i]
  conv_rhs => enter [2, j]; rw [h2 j]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_comm

end Canonical

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

variable (k H) in
/-- The restriction of representations of the double `D(H)` to `H`, along `h ↦ 1 ⊗ h`. -/
abbrev restriction : FDRep k (Hopf.DrinfeldDouble k H) ⥤ FDRep k H :=
  FDRep.restrict (inrBialgHom k H : H →ₐ[k] Hopf.DrinfeldDouble k H)

variable (V W : FDRep k (Hopf.DrinfeldDouble k H)) (X Y : FDRep k H)

/-- The action of the linear forms on `H` on a representation of the double `D(H)`, along
`f ↦ f ⊗ 1`. -/
def dualPart : Module.Dual k H →ₗ[k] Module.End k V.V :=
  V.ρ.toLinearMap ∘ₗ dualInclusion k H

/-- The counit of `H` acts as the identity. -/
theorem dualPart_counit : dualPart V counit = 1 :=
  map_one V.ρ

/-- The product of two linear forms on `H` acts as the composite. -/
theorem dualPart_mul (f g : Hopf.Dual k H) :
    dualPart V (Hopf.Dual.linearEquiv k H (f * g)) =
      dualPart V (Hopf.Dual.linearEquiv k H f) * dualPart V (Hopf.Dual.linearEquiv k H g) :=
  (congrArg V.ρ (Hopf.DrinfeldDouble.inl_mul_inl k H f g).symm).trans (map_mul V.ρ _ _)

/-- The commutation relation of the double, `∑ h₁ f(h₂ ·) = ∑ f(· h₁) h₂`. -/
theorem sum_ρ_mul_dualPart (f : Module.Dual k H) (a : H) :
    ∑ j ∈ (ℛ k a).index, ((restriction k H).obj V).ρ ((ℛ k a).left j) *
        dualPart V (f ∘ₗ LinearMap.mulLeft k ((ℛ k a).right j)) =
      ∑ j ∈ (ℛ k a).index, dualPart V (f ∘ₗ LinearMap.mulRight k ((ℛ k a).left j)) *
        ((restriction k H).obj V).ρ ((ℛ k a).right j) := by
  have hl : ∀ c : H, dualInclusion k H (f ∘ₗ LinearMap.mulLeft k c) =
      inl k H (Hopf.translate k c 1 ((Hopf.Dual.linearEquiv k H).symm f)) := fun c =>
    congrArg (inl k H) (Hopf.Dual.ext fun y => by
      rw [Hopf.translate_apply, mul_one]
      rfl)
  have hr : ∀ c : H, dualInclusion k H (f ∘ₗ LinearMap.mulRight k c) =
      inl k H (Hopf.translate k 1 c ((Hopf.Dual.linearEquiv k H).symm f)) := fun c =>
    congrArg (inl k H) (Hopf.Dual.ext fun y => by
      rw [Hopf.translate_apply, one_mul]
      rfl)
  have h := congrArg V.ρ (Hopf.DrinfeldDouble.sum_inr_mul_inl_translate k H
    ((Hopf.Dual.linearEquiv k H).symm f) _ _ _ (ℛ k a).eq)
  simp only [← hl, ← hr, map_sum, map_mul] at h
  exact h

/-- The linear map `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x` from `X ⊗ V` to `V ⊗ X`, for a representation `V` of the
double and a representation `X` of `H`. -/
def halfMap : X.V ⊗[k] V.V →ₗ[k] V.V ⊗[k] X.V :=
  (∑ i, TensorProduct.map (dualPart V ((Module.finBasis k H).coord i))
    (X.ρ (Module.finBasis k H i))) ∘ₗ (TensorProduct.comm k X.V V.V).toLinearMap

/-- The linear map `v ⊗ x ↦ ∑ S(eᵢ) x ⊗ eⁱ v` from `V ⊗ X` to `X ⊗ V`, for a representation `V` of
the double and a representation `X` of `H`; here `S` is the antipode. -/
def halfMapInv : V.V ⊗[k] X.V →ₗ[k] X.V ⊗[k] V.V :=
  (TensorProduct.comm k V.V X.V).toLinearMap ∘ₗ
    ∑ i, TensorProduct.map (dualPart V ((Module.finBasis k H).coord i))
      (X.ρ (HopfAlgebra.antipode k (Module.finBasis k H i)))

/-- `∑ eⁱ v ⊗ T(θ(eᵢ)) = ∑ (wʲ ∘ θ) v ⊗ T(wⱼ)` for linear maps `θ : H → W` and `T : W → P`. -/
theorem sum_tmul_apply {W P ι κ : Type*} [AddCommMonoid W] [Module k W] [AddCommMonoid P]
    [Module k P] [Fintype ι] [Fintype κ] (b : Module.Basis ι k H) (w : Module.Basis κ k W)
    (θ : H →ₗ[k] W) (T : W →ₗ[k] P) (v : V.V) :
    ∑ i, dualPart V (b.coord i) v ⊗ₜ[k] T (θ (b i)) =
      ∑ j, dualPart V (w.coord j ∘ₗ θ) v ⊗ₜ[k] T (w j) :=
  sum_coord_apply b w θ
    ((TensorProduct.mk k V.V P).compl₁₂ (LinearMap.applyₗ v ∘ₗ dualPart V) T)

/-- The value of `halfMap` in any basis of `H`. -/
theorem halfMap_tmul {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) (x : X.V) (v : V.V) :
    halfMap V X (x ⊗ₜ v) = ∑ i, dualPart V (b.coord i) v ⊗ₜ X.ρ (b i) x := by
  have h := sum_tmul_apply V (Module.finBasis k H) b LinearMap.id (X.ρ.toLinearMap.flip x) v
  simpa [halfMap] using h

/-- The map `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x` commutes with the action of `H`. -/
theorem isRepHom_halfMap :
    IsRepHom (tensorRep X.ρ ((restriction k H).obj V).ρ)
      (tensorRep ((restriction k H).obj V).ρ X.ρ) (halfMap V X) := by
  intro a
  refine TensorProduct.ext' fun x v => ?_
  let b := Module.finBasis k H
  simp only [LinearMap.comp_apply, tensorRep_eq_sum, LinearMap.sum_apply, TensorProduct.map_tmul,
    map_sum, halfMap_tmul V X b]
  have e1 : ∀ (c : H) (w : V.V), ∑ i, dualPart V (b.coord i) w ⊗ₜ[k] X.ρ (b i) (X.ρ c x) =
      ∑ i, dualPart V (b.coord i ∘ₗ LinearMap.mulRight k c) w ⊗ₜ[k] X.ρ (b i) x := fun c w => by
    have h := sum_tmul_apply V b b (LinearMap.mulRight k c) (X.ρ.toLinearMap.flip x) w
    simpa using h
  have e2 : ∀ c d : H, ∑ i, ((restriction k H).obj V).ρ c (dualPart V (b.coord i) v) ⊗ₜ[k]
      X.ρ d (X.ρ (b i) x) = ∑ i, ((restriction k H).obj V).ρ c
        (dualPart V (b.coord i ∘ₗ LinearMap.mulLeft k d) v) ⊗ₜ[k] X.ρ (b i) x := fun c d => by
    have h := congrArg ((((restriction k H).obj V).ρ c).rTensor X.V)
      (sum_tmul_apply V b b (LinearMap.mulLeft k d) (X.ρ.toLinearMap.flip x) v)
    simpa using h
  conv_rhs => rw [Finset.sum_comm]
  simp only [e1, e2]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← TensorProduct.sum_tmul]
  have h := LinearMap.congr_fun (sum_ρ_mul_dualPart V (b.coord i) a) v
  simp only [LinearMap.sum_apply, Module.End.mul_apply] at h
  rw [h]

/-- `∑ ε(eᵢ) eⁱ v = v`. -/
theorem sum_counit_smul {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) (v : V.V) :
    ∑ i, counit (R := k) (b i) • dualPart V (b.coord i) v = v := by
  have h := congrArg (dualPart V) (b.sum_dual_apply_smul_coord (counit (R := k) (A := H)))
  rw [dualPart_counit, map_sum] at h
  simpa using LinearMap.congr_fun h v

/-- `∑ eⁱ eʲ v ⊗ T(eᵢ ⊗ eⱼ) = ∑ eⁱ v ⊗ T(Δ eᵢ)` for a linear map `T` on `H ⊗ H`. -/
theorem sum_sum_tmul {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) {P : Type*}
    [AddCommMonoid P] [Module k P] (T : H ⊗[k] H →ₗ[k] P) (v : V.V) :
    ∑ i, ∑ j, dualPart V (b.coord i) (dualPart V (b.coord j) v) ⊗ₜ[k] T (b i ⊗ₜ b j) =
      ∑ i, dualPart V (b.coord i) v ⊗ₜ[k] T (comul (b i)) := by
  classical
  let e := Hopf.Dual.linearEquiv k H
  have hc : ∀ i j, (b.tensorProduct b).coord (i, j) ∘ₗ comul =
      e (e.symm (b.coord i) * e.symm (b.coord j)) := fun i j => by
    refine LinearMap.ext fun y => Eq.trans ?_ (Hopf.Dual.mul_apply_eq_dualDistrib _ _ y).symm
    change (b.tensorProduct b).coord (i, j) (comul y) = _
    generalize comul (R := k) y = t
    induction t with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, hs, ht]
    | tmul p q =>
      rw [Hopf.Dual.dualDistrib_tmul]
      simp [Module.Basis.tensorProduct_repr_tmul_apply, mul_comm, e]
  have h := sum_tmul_apply V b (b.tensorProduct b) comul T v
  simp only [Fintype.sum_prod_type, hc, Module.Basis.tensorProduct_apply, e, dualPart_mul,
    LinearEquiv.apply_symm_apply, Module.End.mul_apply] at h
  exact h.symm

/-- `v ⊗ x ↦ ∑ S(eᵢ) x ⊗ eⁱ v` is a left inverse of `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x`. -/
theorem halfMapInv_comp_halfMap : halfMapInv V X ∘ₗ halfMap V X = LinearMap.id := by
  refine TensorProduct.ext' fun x v => (TensorProduct.comm k X.V V.V).injective ?_
  let b := Module.finBasis k H
  let T : H ⊗[k] H →ₗ[k] X.V := LinearMap.applyₗ x ∘ₗ X.ρ.toLinearMap ∘ₗ LinearMap.mul' k H ∘ₗ
    (HopfAlgebra.antipode k).rTensor H
  have hT : ∀ p q, T (p ⊗ₜ q) = X.ρ (HopfAlgebra.antipode k p) (X.ρ q x) := fun p q => by
    simp [T]
  have hT' : ∀ p, T (comul p) = counit (R := k) p • x := fun p => by
    simp [T, Algebra.algebraMap_eq_smul_one]
  have h := sum_sum_tmul V b T v
  simp only [hT, hT', TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul,
    sum_counit_smul] at h
  rw [LinearMap.comp_apply, halfMap_tmul V X b, LinearMap.id_apply, TensorProduct.comm_tmul, ← h]
  simp only [halfMapInv, map_sum, LinearMap.comp_apply, LinearMap.sum_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  exact Finset.sum_comm

/-- `v ⊗ x ↦ ∑ S(eᵢ) x ⊗ eⁱ v` is a right inverse of `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x`. -/
theorem halfMap_comp_halfMapInv : halfMap V X ∘ₗ halfMapInv V X = LinearMap.id := by
  refine TensorProduct.ext' fun v x => ?_
  let b := Module.finBasis k H
  let T : H ⊗[k] H →ₗ[k] X.V := LinearMap.applyₗ x ∘ₗ X.ρ.toLinearMap ∘ₗ LinearMap.mul' k H ∘ₗ
    (HopfAlgebra.antipode k).lTensor H
  have hT : ∀ p q, T (p ⊗ₜ q) = X.ρ p (X.ρ (HopfAlgebra.antipode k q) x) := fun p q => by
    simp [T]
  have hT' : ∀ p, T (comul p) = counit (R := k) p • x := fun p => by
    simp [T, Algebra.algebraMap_eq_smul_one]
  have h := sum_sum_tmul V b T v
  simp only [hT, hT', TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul,
    sum_counit_smul] at h
  refine Eq.trans ?_ h
  simp only [halfMapInv, map_sum, LinearMap.comp_apply, LinearMap.sum_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul, halfMap_tmul V X b]
  exact Finset.sum_comm

/-- The half-braiding of a representation `V` of the double `D(H)` with a representation `X` of
`H`: the isomorphism `γ_X : X ⊗ V ≅ V ⊗ X` of representations of `H` given by
`γ_X (x ⊗ v) = ∑ eⁱ v ⊗ eᵢ x` for a basis `eᵢ` of `H` with dual basis `eⁱ`. It is the action of the
canonical element `∑ eᵢ ⊗ eⁱ` of `H ⊗ H*` on `X ⊗ V` followed by the flip, and its inverse is
`v ⊗ x ↦ ∑ S(eᵢ) x ⊗ eⁱ v`.

See more: egno-tensor-categories p.181 -/
def halfBraidingIso : X ⊗ (restriction k H).obj V ≅ (restriction k H).obj V ⊗ X :=
  FDRep.isoOfLinearEquiv (LinearEquiv.ofLinearMap (halfMap V X) (halfMapInv V X)
    (halfMap_comp_halfMapInv V X) (halfMapInv_comp_halfMap V X)) (isRepHom_halfMap V X)

variable {V W X Y}

/-- The half-braiding is compatible with tensor products. -/
theorem halfMap_tensor (x : X.V) (y : Y.V) (v : V.V) :
    halfMap V (X ⊗ Y) ((x ⊗ₜ y) ⊗ₜ v) =
      TensorProduct.assoc k V.V X.V Y.V ((halfMap V X).rTensor Y.V
        ((TensorProduct.assoc k X.V V.V Y.V).symm (x ⊗ₜ halfMap V Y (y ⊗ₜ v)))) := by
  let b := Module.finBasis k H
  let T : H ⊗[k] H →ₗ[k] X.V ⊗[k] Y.V := LinearMap.applyₗ (x ⊗ₜ[k] y) ∘ₗ
    (extTensorRep X.ρ Y.ρ).toLinearMap
  have hT : ∀ p q, T (p ⊗ₜ q) = X.ρ p x ⊗ₜ Y.ρ q y := fun p q => rfl
  have hT' : ∀ p, T (comul p) = (X ⊗ Y : FDRep k H).ρ p (x ⊗ₜ[k] y) := fun p => rfl
  have h := sum_sum_tmul V b T v
  simp only [hT, hT'] at h
  refine (halfMap_tmul V (X ⊗ Y) b (x ⊗ₜ[k] y) v).trans (h.symm.trans ?_)
  simp only [halfMap_tmul _ _ b, TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, TensorProduct.sum_tmul, TensorProduct.assoc_tmul]
  exact Finset.sum_comm

/-- The half-braiding is natural in the representation of `H`. -/
theorem halfMap_naturality (f : X ⟶ Y) (x : X.V) (v : V.V) :
    halfMap V Y (f.1 x ⊗ₜ v) = f.1.lTensor V.V (halfMap V X (x ⊗ₜ v)) := by
  have hf : ∀ a, Y.ρ a (f.1 x) = f.1 (X.ρ a x) := fun a => (IsRepHom.apply f.2 a x).symm
  simp only [halfMap_tmul _ _ (Module.finBasis k H), hf, map_sum, LinearMap.lTensor_tmul]

variable (V) in
/-- The half-braiding on the restriction to `H` of a representation `V` of the double `D(H)`: the
family of the isomorphisms `γ_X : X ⊗ V ≅ V ⊗ X` of `halfBraidingIso`, natural in the
representation `X` of `H` and compatible with tensor products. It is a half-braiding in the
monoidal opposite of the category of representations of `H`.

See more: egno-tensor-categories p.181 -/
def halfBraiding : HalfBraiding (mop ((restriction k H).obj V)) where
  β X := (halfBraidingIso V X.unmop).mop
  monoidal X Y := Quiver.Hom.unmop_inj <| FDRep.hom_ext <|
    TensorProduct.ext_threefold fun y x v => halfMap_tensor (X := Y.unmop) (Y := X.unmop) y x v
  naturality f := Quiver.Hom.unmop_inj <| FDRep.hom_ext <| TensorProduct.ext' fun x v =>
    halfMap_naturality f.unmop x v

end Published.DrinfeldDouble
