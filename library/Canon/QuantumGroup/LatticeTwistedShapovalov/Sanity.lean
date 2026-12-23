/-
Tests for the Shapovalov form of a tensor product of integrable highest weight modules.
-/
import Canon.QuantumGroup.LatticeTwistedShapovalov
import Canon.Lemmas.Supplements.TwistedShapovalov.Invariance
import Canon.Lemmas.Supplements.TwistedShapovalov.TwoFactors
import Canon.Lemmas.FurtherNotions.TensorBar.FactorwiseForm
import Canon.Lemmas.FurtherNotions.TensorBar.Hermitian
import Canon.Lemmas.FurtherNotions.TensorBar.Integrality
import Canon.Lemmas.FurtherNotions.TensorBar.TwoFactors
import Canon.Lemmas.QuantumGroup.TensorLatticeForm
import Canon.Lemmas.QuantumGroup.TensorShapovalovIntegral
import Canon.Lemmas.Crystal.WeightLatticeSl2

/-!
# Tests for the Shapovalov form of a tensor product

Throughout, `W` is a weight lattice, `λ₁, …, λ_ℓ` are dominant weights, `v` stands for the highest
weight vectors of the modules `V(λ_m)`, and `V_λ^ℤ` is the integral form of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`.
The generators of the quantum group act on the tensor product through the coproduct
`F_i ⊗ K_i + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, by `FurtherNotions.TensorBar.actF`, `actE` and `actK`,
and `τ` is the antiautomorphism with `τ(F_i) = q_i⁻¹ K_i E_i`, `τ(E_i) = q_i⁻¹ K_i⁻¹ F_i` and
`τ(K_i) = K_i⁻¹`.

The form `⟨-, -⟩ = IntegrableModule.twistedShapovalov W λ _` over `ℚ(q)`:

* `twistedShapovalov_actF`, `twistedShapovalov_actE`, `twistedShapovalov_actK`: the form is
  invariant, `⟨u x, y⟩ = ⟨x, τ(u) y⟩`.
* `twistedShapovalov_nondegenerate`: it is nondegenerate.
* `twistedShapovalov_snocTensor_vector`: the map `x ↦ x ⊗ v` into the tensor product with a new last
  factor is an isometry.
* `eq_twistedShapovalov_of_hermitian`: these properties determine the forms.
* `twistedShapovalov_two`, `twistedShapovalov_sl2`: the Gram matrix of `F_i v ⊗ v` and `v ⊗ F_i v`
  on two factors.
* `eq_twistedShapovalov_of_eqOn_piTensorIntegralForm`: it is the only extension of the form on
  `V_λ^ℤ`.

The form `⟨-, -⟩ = IntegrableModule.latticeTwistedShapovalov W λ _` on `V_λ^ℤ`:

* `latticeTwistedShapovalov_smul_add_left`, `latticeTwistedShapovalov_smul_add_right`: it is
  antilinear in the first variable and linear in the second over `ℤ[q, q⁻¹]`.
* `latticeTwistedShapovalov_mem_laurentSubalgebra`: its values lie in `ℤ[q, q⁻¹]`.
* `latticeTwistedShapovalov_vector`, `latticeTwistedShapovalov_X_smul_vector`: for
  `x = v ⊗ ⋯ ⊗ v`, `⟨x, x⟩ = 1`, `⟨q x, x⟩ = q⁻¹` and `⟨x, q x⟩ = q`.
* `latticeTwistedShapovalov_of_le_one`, `latticeTwistedShapovalov_one`,
  `latticeTwistedShapovalov_zero`: the form for one factor is the q-Shapovalov form, and for no
  factor it is `ā b`.
* `latticeTwistedShapovalov_two`, `latticeTwistedShapovalov_sl2`,
  `latticeTwistedShapovalov_sl2_norm`: two factors.
* `latticeTwistedShapovalov_actF`, `latticeTwistedShapovalov_actE`, `latticeTwistedShapovalov_actK`,
  `latticeTwistedShapovalov_eq_zero_left`, `latticeTwistedShapovalov_eq_zero_right`,
  `latticeTwistedShapovalov_snocTensor_vector`: the form on `V_λ^ℤ` is invariant and nondegenerate,
  and `x ↦ x ⊗ v` is an isometry.
* `latticeTwistedShapovalov_apply_uq`: it is invariant for all elements of the quantum group.
* `latticeTwistedShapovalov_integralQuasiR_symm_apply_uq`, `latticeTwistedShapovalov_sl2_piTensorF`,
  `eq_latticeTwistedShapovalov_integralQuasiR_symm`: for the action by `piTensorE` and `piTensorF`,
  through the bar-conjugate coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i ⊗ E_i`, the invariant
  form is `⟨Θ⁻¹ v, Θ⁻¹ w⟩`, and `⟨v, w⟩` is not invariant.
-/

namespace QuantumGroup.LatticeTwistedShapovalovSanity

open IntegrableModule FurtherNotions.TensorBar

open scoped TensorProduct

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-! ### The form over `ℚ(q)` -/

/-- `⟨F_i x, y⟩ = ⟨x, q_i⁻¹ K_i E_i y⟩`. -/
theorem twistedShapovalov_actF (i : I)
    (x y : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    twistedShapovalov W lam hlam (actF W lam hlam i x) y =
      twistedShapovalov W lam hlam x
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • actK W lam hlam i (actE W lam hlam i y)) :=
  piTensorShapovalov_quasiR_actF W lam hlam i x y

/-- `⟨E_i x, y⟩ = ⟨x, q_i⁻¹ K_i⁻¹ F_i y⟩`. -/
theorem twistedShapovalov_actE (i : I)
    (x y : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    twistedShapovalov W lam hlam (actE W lam hlam i x) y =
      twistedShapovalov W lam hlam x
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • actKInv W lam hlam i (actF W lam hlam i y)) :=
  piTensorShapovalov_quasiR_actE W lam hlam i x y

/-- `⟨K_i x, y⟩ = ⟨x, K_i⁻¹ y⟩`. -/
theorem twistedShapovalov_actK (i : I)
    (x y : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    twistedShapovalov W lam hlam (actK W lam hlam i x) y =
      twistedShapovalov W lam hlam x (actKInv W lam hlam i y) :=
  piTensorShapovalov_quasiR_actK W lam hlam i x y

/-- The form is nondegenerate. -/
theorem twistedShapovalov_nondegenerate : (twistedShapovalov W lam hlam).Nondegenerate := by
  have hf := RootForm.piTensorShapovalovFlip_nondegenerate C fun m => labels W (lam m)
  have hR := (Module.End.isUnit_iff _).1 (isUnit_quasiR C fun m => labels W (lam m))
  refine ⟨fun x h => ?_, fun y h => ?_⟩
  · exact hR.injective ((hf.2 _ h).trans (map_zero _).symm)
  · refine hf.1 _ fun x => ?_
    obtain ⟨x, rfl⟩ := hR.surjective x
    exact h x

/-- Tensoring with the highest weight vector of a new last factor is an isometry:
`⟨x ⊗ v, y ⊗ v⟩ = ⟨x, y⟩`. -/
theorem twistedShapovalov_snocTensor_vector (lam : Fin (l + 1) → P)
    (hlam : ∀ m, W.IsDominant (lam m))
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m.castSucc) (hlam m.castSucc)) :
    twistedShapovalov W lam hlam
        (PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) x
          (vector W (lam (Fin.last l)) (hlam (Fin.last l))))
        (PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) y
          (vector W (lam (Fin.last l)) (hlam (Fin.last l)))) =
      twistedShapovalov W (fun m => lam m.castSucc) (fun m => hlam m.castSucc) x y := by
  have h := RootForm.piTensorShapovalovFlip_snocTensor C (fun m => labels W (lam m)) y
    (Carrier.quasiR C (fun m => labels W (lam m.castSucc)) x) (RootForm.vector C _)
    (RootForm.vector C _)
  rw [← quasiR_snocTensor_vector C (fun m => labels W (lam m)) x, RootForm.shapovalov_vector,
    mul_one] at h
  exact h

/-- Uniqueness: a form of `l + 1` factors, antilinear in the first variable and linear in the
second, that satisfies `⟨u x, y⟩ = ⟨x, τ(u) y⟩` for `u = K_i`, `E_i`, `F_i` and extends the
Shapovalov form of the first `l` factors along `x ↦ x ⊗ v` is the Shapovalov form. -/
theorem eq_twistedShapovalov_of_hermitian (lam : Fin (l + 1) → P) (hlam : ∀ m, W.IsDominant (lam m))
    (B : (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) →ₗ[RatFunc ℚ] RatFunc ℚ)
    (hK : ∀ i x y, B (actK W lam hlam i x) y = B x (actKInv W lam hlam i y))
    (hE : ∀ i x y, B (actE W lam hlam i x) y = B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
      actKInv W lam hlam i (actF W lam hlam i y)))
    (hF : ∀ i x y, B (actF W lam hlam i x) y = B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
      actK W lam hlam i (actE W lam hlam i y)))
    (hv : ∀ x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m.castSucc) (hlam m.castSucc),
      B (PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) x
          (vector W (lam (Fin.last l)) (hlam (Fin.last l))))
        (PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) y
          (vector W (lam (Fin.last l)) (hlam (Fin.last l)))) =
      twistedShapovalov W (fun m => lam m.castSucc) (fun m => hlam m.castSucc) x y) :
    B = twistedShapovalov W lam hlam := by
  refine LinearMap.ext fun x => LinearMap.ext fun y =>
    eq_piTensorShapovalov_quasiR_of_hermitian C (fun m => labels W (lam m)) B (fun i x y => ?_)
      (fun i x y => ?_) (fun i x y => ?_) hv x y
  · have h := hK i x y
    rwa [actK_eq, actKInv_eq] at h
  · have h := hE i x y
    rwa [actE_eq, actF_eq, actKInv_eq] at h
  · have h := hF i x y
    rwa [actE_eq, actF_eq, actK_eq] at h

/-- On two factors, for `a = F_i v ⊗ v` and `b = v ⊗ F_i v`: the Gram matrix of `a` and `b` is
triangular, with the entry `⟨b, a⟩ = (q_i - q_i⁻¹) [⟨h_i, λ₂⟩]_i ⟨a, a⟩` from the twist. -/
theorem twistedShapovalov_two (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m)) (i : I)
    {a b : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (ha : a = ⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector W (lam m) (hlam m)) 0
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
        vector W (lam 0) (hlam 0)) m)
    (hb : b = ⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector W (lam m) (hlam m)) 1
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
        vector W (lam 1) (hlam 1)) m) :
    twistedShapovalov W lam hlam a a = ∑ j ∈ Finset.range (W.coroot i (lam 0)).toNat,
        ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * j) ∧
      twistedShapovalov W lam hlam a b = 0 ∧
      twistedShapovalov W lam hlam b a =
        ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹) *
            qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (W.coroot i (lam 1)).toNat * twistedShapovalov W lam hlam a a ∧
      twistedShapovalov W lam hlam b b = ∑ j ∈ Finset.range (W.coroot i (lam 1)).toNat,
        ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * j) := by
  have hq : ratFuncBar (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (W.coroot i (lam 1)).toNat) =
        qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (W.coroot i (lam 1)).toNat := Udot.ratFuncBar_qInt (C.d i) _
  have h : ∀ x y, twistedShapovalov W lam hlam x y =
      piTensorShapovalov W lam hlam (quasiR W lam hlam x) y := fun _ _ => rfl
  rw [h, h, h, h, quasiR_two_left W lam hlam i ha, quasiR_two_right W lam hlam i ha hb,
    piTensorShapovalov_two_left_right W lam hlam i ha hb, map_sub, LinearMap.map_smulₛₗ,
    LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    piTensorShapovalov_two_left_right W lam hlam i ha hb,
    piTensorShapovalov_two_right_left W lam hlam i ha hb,
    piTensorShapovalov_two_left_left W lam hlam i ha,
    piTensorShapovalov_two_right_right W lam hlam i hb, map_mul, hq, map_sub, map_inv₀, map_pow,
    ratFuncBar_X]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [smul_eq_mul, inv_pow, inv_inv]
    ring
  · rw [smul_zero, sub_zero]

/-- The weight `1` of the weight lattice `ℤ` of `𝔰𝔩₂` is dominant. -/
theorem sl2_isDominant_one : WeightLattice.sl2.IsDominant (1 : ℤ) := fun _ => zero_le_one

/-- For `𝔰𝔩₂` with its weight lattice `ℤ` and `V(1) ⊗ V(1)`, the Gram matrix of `a = F v ⊗ v` and
`b = v ⊗ F v` has the entries `1`, `0`, `q - q⁻¹`, `1`. -/
theorem twistedShapovalov_sl2
    {a b : ⨂[RatFunc ℚ] _ : Fin 2, IntegrableModule WeightLattice.sl2 1 sl2_isDominant_one}
    (ha : a = ⨂ₜ[RatFunc ℚ] m, Function.update (fun _ => vector WeightLattice.sl2 1
      sl2_isDominant_one) 0 (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        WeightLattice.sl2.torusDatum 0 • vector WeightLattice.sl2 1 sl2_isDominant_one) m)
    (hb : b = ⨂ₜ[RatFunc ℚ] m, Function.update (fun _ => vector WeightLattice.sl2 1
      sl2_isDominant_one) 1 (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        WeightLattice.sl2.torusDatum 0 • vector WeightLattice.sl2 1 sl2_isDominant_one) m) :
    twistedShapovalov WeightLattice.sl2 (fun _ => 1) (fun _ => sl2_isDominant_one) a a = 1 ∧
      twistedShapovalov WeightLattice.sl2 (fun _ => 1) (fun _ => sl2_isDominant_one) a b = 0 ∧
      twistedShapovalov WeightLattice.sl2 (fun _ => 1) (fun _ => sl2_isDominant_one) b a =
        (RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹ ∧
      twistedShapovalov WeightLattice.sl2 (fun _ => 1) (fun _ => sl2_isDominant_one) b b = 1 :=
  (two_sl2_twist sl2_isDominant_one ha hb).1

/-- The form over `ℚ(q)` is the only one, antilinear in the first variable and linear in the second,
that restricts to the form on `V_λ^ℤ`. -/
theorem eq_twistedShapovalov_of_eqOn_piTensorIntegralForm
    (B : (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) →ₗ[RatFunc ℚ] RatFunc ℚ)
    (hB : ∀ v w : piTensorIntegralForm W lam hlam,
      B v w = latticeTwistedShapovalov W lam hlam v w) : B = twistedShapovalov W lam hlam :=
  LinearMap.ext_on (span_piTensorIntegralForm W lam hlam) fun v hv =>
    LinearMap.ext_on (span_piTensorIntegralForm W lam hlam) fun w hw => hB ⟨v, hv⟩ ⟨w, hw⟩

/-! ### The form on `V_λ^ℤ`: sesquilinearity and normalisation -/

/-- The form is antilinear in the first variable, `⟨a v + v', w⟩ = ā ⟨v, w⟩ + ⟨v', w⟩` for `a` in
`ℤ[q, q⁻¹]`. -/
theorem latticeTwistedShapovalov_smul_add_left (a : laurentSubalgebra ℤ ℚ)
    (v v' w : piTensorIntegralForm W lam hlam) :
    latticeTwistedShapovalov W lam hlam (a • v + v') w =
      ratFuncBar (a : RatFunc ℚ) * latticeTwistedShapovalov W lam hlam v w +
        latticeTwistedShapovalov W lam hlam v' w := by
  change twistedShapovalov W lam hlam _ _ = _
  rw [Submodule.coe_add, Submodule.coe_smul, laurent_smul_eq W lam hlam, map_add,
    LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- The form is linear in the second variable, `⟨v, a w + w'⟩ = a ⟨v, w⟩ + ⟨v, w'⟩` for `a` in
`ℤ[q, q⁻¹]`. -/
theorem latticeTwistedShapovalov_smul_add_right (a : laurentSubalgebra ℤ ℚ)
    (v w w' : piTensorIntegralForm W lam hlam) :
    latticeTwistedShapovalov W lam hlam v (a • w + w') =
      (a : RatFunc ℚ) * latticeTwistedShapovalov W lam hlam v w +
        latticeTwistedShapovalov W lam hlam v w' := by
  change twistedShapovalov W lam hlam _ _ = _
  rw [Submodule.coe_add, Submodule.coe_smul, laurent_smul_eq W lam hlam, map_add, map_smul,
    smul_eq_mul]
  rfl

/-- The tensor product of the highest weight vectors has norm `1`. -/
theorem latticeTwistedShapovalov_vector {v : piTensorIntegralForm W lam hlam}
    (hv : (v : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
      ⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m)) :
    latticeTwistedShapovalov W lam hlam v v = 1 := by
  rw [latticeTwistedShapovalov, hv]
  exact piTensorShapovalov_quasiR_tprod_vector W lam hlam

/-- `⟨q x, x⟩ = q⁻¹` and `⟨x, q x⟩ = q` for the tensor product `x` of the highest weight vectors. -/
theorem latticeTwistedShapovalov_X_smul_vector {v w : piTensorIntegralForm W lam hlam}
    (hv : (v : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
      ⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m))
    (hw : (w : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
      (RatFunc.X : RatFunc ℚ) • ⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m)) :
    latticeTwistedShapovalov W lam hlam w v = (RatFunc.X : RatFunc ℚ)⁻¹ ∧
      latticeTwistedShapovalov W lam hlam v w = RatFunc.X := by
  have h := piTensorShapovalov_quasiR_tprod_vector W lam hlam
  rw [latticeTwistedShapovalov, latticeTwistedShapovalov, hv, hw]
  constructor
  · rw [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, h, smul_eq_mul, mul_one, ratFuncBar_X]
  · rw [map_smul, h, smul_eq_mul, mul_one]

/-- The values of the form on `V_λ^ℤ` lie in `ℤ[q, q⁻¹]`. -/
theorem latticeTwistedShapovalov_mem_laurentSubalgebra (v w : piTensorIntegralForm W lam hlam) :
    latticeTwistedShapovalov W lam hlam v w ∈ laurentSubalgebra ℤ ℚ :=
  FurtherNotions.TensorBar.latticeTwistedShapovalov_mem_laurentSubalgebra W lam hlam v w

/-! ### One factor, and no factor -/

/-- With at most one factor there is no twist: the form is the factor-wise q-Shapovalov form. -/
theorem latticeTwistedShapovalov_of_le_one (hl : l ≤ 1) (v w : piTensorIntegralForm W lam hlam) :
    latticeTwistedShapovalov W lam hlam v w = piTensorShapovalov W lam hlam v w := by
  have h : quasiR W lam hlam = 1 := quasiR_eq_one_of_le_one C (fun m => labels W (lam m)) hl
  rw [latticeTwistedShapovalov, h, Module.End.one_apply]

/-- With one factor the form is the q-Shapovalov form of `V(λ₁)`. -/
theorem latticeTwistedShapovalov_one (lam : Fin 1 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (x y : ∀ m, IntegrableModule W (lam m) (hlam m)) {v w : piTensorIntegralForm W lam hlam}
    (hv : (v : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) = ⨂ₜ[RatFunc ℚ] m, x m)
    (hw : (w : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) = ⨂ₜ[RatFunc ℚ] m, y m) :
    latticeTwistedShapovalov W lam hlam v w = shapovalov W (lam 0) (hlam 0) (x 0) (y 0) := by
  rw [latticeTwistedShapovalov_of_le_one W lam hlam le_rfl, hv, hw]
  exact (RootForm.piTensorShapovalov_tprod C (fun m => labels W (lam m)) x y).trans
    (Fin.prod_univ_one _)

/-- With no factor `V_λ^ℤ` is `ℤ[q, q⁻¹]`, and the form is `⟨a, b⟩ = ā b`. -/
theorem latticeTwistedShapovalov_zero (lam : Fin 0 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (v w : piTensorIntegralForm W lam hlam) :
    latticeTwistedShapovalov W lam hlam v w =
      ratFuncBar (PiTensorProduct.isEmptyEquiv (Fin 0)
          (v : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m))) *
        PiTensorProduct.isEmptyEquiv (Fin 0)
          (w : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) := by
  have key : ∀ x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m),
      x = PiTensorProduct.isEmptyEquiv (Fin 0) x •
        ⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m) := fun x => by
    apply (PiTensorProduct.isEmptyEquiv (Fin 0)).injective
    rw [map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one]
  have h : piTensorShapovalov W lam hlam (⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m))
      (⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m)) = 1 :=
    (RootForm.piTensorShapovalov_tprod C (fun m => labels W (lam m)) _ _).trans
      Finset.prod_empty
  rw [latticeTwistedShapovalov_of_le_one W lam hlam zero_le_one]
  nth_rewrite 1 [key v]
  nth_rewrite 1 [key w]
  rw [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, h, smul_eq_mul, smul_eq_mul, mul_one,
    mul_comm]

/-! ### Two factors -/

/-- On two factors, for `a = F_i v ⊗ v` and `b = v ⊗ F_i v`: the Gram matrix of `a` and `b` is
triangular, with the entry `⟨b, a⟩ = (q_i - q_i⁻¹) [⟨h_i, λ₂⟩]_i ⟨a, a⟩` from the twist. -/
theorem latticeTwistedShapovalov_two (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m)) (i : I)
    {a b : piTensorIntegralForm W lam hlam}
    (ha : (a : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
      ⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector W (lam m) (hlam m)) 0
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
          vector W (lam 0) (hlam 0)) m)
    (hb : (b : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
      ⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector W (lam m) (hlam m)) 1
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
          vector W (lam 1) (hlam 1)) m) :
    latticeTwistedShapovalov W lam hlam a a = ∑ j ∈ Finset.range (W.coroot i (lam 0)).toNat,
        ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * j) ∧
      latticeTwistedShapovalov W lam hlam a b = 0 ∧
      latticeTwistedShapovalov W lam hlam b a =
        ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹) *
            qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (W.coroot i (lam 1)).toNat * latticeTwistedShapovalov W lam hlam a a ∧
      latticeTwistedShapovalov W lam hlam b b = ∑ j ∈ Finset.range (W.coroot i (lam 1)).toNat,
        ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * j) :=
  twistedShapovalov_two W lam hlam i ha hb

/-- For `𝔰𝔩₂` with its weight lattice `ℤ` and `V(1) ⊗ V(1)`, the Gram matrix of `a = F v ⊗ v` and
`b = v ⊗ F v` has the entries `1`, `0`, `q - q⁻¹`, `1`. -/
theorem latticeTwistedShapovalov_sl2
    {a b : piTensorIntegralForm WeightLattice.sl2 (fun _ : Fin 2 => 1) fun _ => sl2_isDominant_one}
    (ha : (a : ⨂[RatFunc ℚ] _ : Fin 2, IntegrableModule WeightLattice.sl2 1 sl2_isDominant_one) =
      ⨂ₜ[RatFunc ℚ] m, Function.update (fun _ => vector WeightLattice.sl2 1 sl2_isDominant_one) 0
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          WeightLattice.sl2.torusDatum 0 • vector WeightLattice.sl2 1 sl2_isDominant_one) m)
    (hb : (b : ⨂[RatFunc ℚ] _ : Fin 2, IntegrableModule WeightLattice.sl2 1 sl2_isDominant_one) =
      ⨂ₜ[RatFunc ℚ] m, Function.update (fun _ => vector WeightLattice.sl2 1 sl2_isDominant_one) 1
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          WeightLattice.sl2.torusDatum 0 • vector WeightLattice.sl2 1 sl2_isDominant_one) m) :
    latticeTwistedShapovalov WeightLattice.sl2 _ _ a a = 1 ∧
      latticeTwistedShapovalov WeightLattice.sl2 _ _ a b = 0 ∧
      latticeTwistedShapovalov WeightLattice.sl2 _ _ b a =
        (RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹ ∧
      latticeTwistedShapovalov WeightLattice.sl2 _ _ b b = 1 :=
  twistedShapovalov_sl2 ha hb

/-- For `𝔰𝔩₂` with its weight lattice `ℤ` and `V(1) ⊗ V(1)`: the vector `F (v ⊗ v)` has the norm
`1 + q²` of `F v` in `V(2)`.  Through the coproduct `F ⊗ K⁻¹ + 1 ⊗ F` it would be `3 - q⁻²`. -/
theorem latticeTwistedShapovalov_sl2_norm
    {v w : piTensorIntegralForm WeightLattice.sl2 (fun _ : Fin 2 => 1) fun _ => sl2_isDominant_one}
    (hv : (v : ⨂[RatFunc ℚ] _ : Fin 2, IntegrableModule WeightLattice.sl2 1 sl2_isDominant_one) =
      actF WeightLattice.sl2 (fun _ => 1) (fun _ => sl2_isDominant_one) 0
        (⨂ₜ[RatFunc ℚ] _, vector WeightLattice.sl2 1 sl2_isDominant_one))
    (hw : (w : ⨂[RatFunc ℚ] _ : Fin 2, IntegrableModule WeightLattice.sl2 1 sl2_isDominant_one) =
      piTensorF WeightLattice.sl2 (fun _ => 1) (fun _ => sl2_isDominant_one) 0
        (⨂ₜ[RatFunc ℚ] _, vector WeightLattice.sl2 1 sl2_isDominant_one)) :
    latticeTwistedShapovalov WeightLattice.sl2 _ _ v v = 1 + (RatFunc.X : RatFunc ℚ) ^ 2 ∧
      latticeTwistedShapovalov WeightLattice.sl2 _ _ w w =
        3 - ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ := by
  obtain ⟨a, ha⟩ : ∃ a : ⨂[RatFunc ℚ] _ : Fin 2,
      IntegrableModule WeightLattice.sl2 1 sl2_isDominant_one, a = _ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ⨂[RatFunc ℚ] _ : Fin 2,
      IntegrableModule WeightLattice.sl2 1 sl2_isDominant_one, b = _ := ⟨_, rfl⟩
  obtain ⟨haa, hab, hba, hbb⟩ := twistedShapovalov_sl2 ha hb
  have hc : (WeightLattice.sl2.coroot 0 (1 : ℤ)).toNat = 1 := rfl
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [actF_two WeightLattice.sl2 _ _ 0 ha hb, hc, hd, mul_one, pow_one] at hv
  rw [piTensorF_two WeightLattice.sl2 _ _ 0 ha hb, hc, hd, mul_one, pow_one] at hw
  have key : ∀ r : RatFunc ℚ,
      twistedShapovalov WeightLattice.sl2 (fun _ => 1) (fun _ => sl2_isDominant_one) (r • a + b)
          (r • a + b) =
        ratFuncBar r * r + r * ((RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹) + 1 := by
    intro r
    simp only [map_add, LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, haa, hab,
      hba, hbb, smul_eq_mul, RingHom.id_apply]
    ring
  constructor
  · refine (congrArg₂ (fun x y => twistedShapovalov _ _ _ x y) hv hv).trans ((key _).trans ?_)
    rw [ratFuncBar_X]
    field_simp
    ring
  · refine (congrArg₂ (fun x y => twistedShapovalov _ _ _ x y) hw hw).trans ((key _).trans ?_)
    rw [map_inv₀, ratFuncBar_X]
    field_simp
    ring

/-! ### The properties of the system of forms -/

/-- `⟨F_i v, w⟩ = ⟨v, q_i⁻¹ K_i E_i w⟩`. -/
theorem latticeTwistedShapovalov_actF (i : I) (v w : piTensorIntegralForm W lam hlam) :
    latticeTwistedShapovalov W lam hlam
        ⟨actF W lam hlam i v, actF_mem_piTensorIntegralForm W lam hlam i v.2⟩ w =
      latticeTwistedShapovalov W lam hlam v
        ⟨((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • actK W lam hlam i (actE W lam hlam i w),
          tau_F_mem_piTensorIntegralForm W lam hlam i w.2⟩ :=
  twistedShapovalov_actF W lam hlam i v w

/-- `⟨E_i v, w⟩ = ⟨v, q_i⁻¹ K_i⁻¹ F_i w⟩`. -/
theorem latticeTwistedShapovalov_actE (i : I) (v w : piTensorIntegralForm W lam hlam) :
    latticeTwistedShapovalov W lam hlam
        ⟨actE W lam hlam i v, actE_mem_piTensorIntegralForm W lam hlam i v.2⟩ w =
      latticeTwistedShapovalov W lam hlam v
        ⟨((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • actKInv W lam hlam i (actF W lam hlam i w),
          tau_E_mem_piTensorIntegralForm W lam hlam i w.2⟩ :=
  twistedShapovalov_actE W lam hlam i v w

/-- `⟨K_i v, w⟩ = ⟨v, K_i⁻¹ w⟩`. -/
theorem latticeTwistedShapovalov_actK (i : I) (v w : piTensorIntegralForm W lam hlam) :
    latticeTwistedShapovalov W lam hlam
        ⟨actK W lam hlam i v, map_K_root_mem_piTensorIntegralForm W lam hlam i v.2⟩ w =
      latticeTwistedShapovalov W lam hlam v
        ⟨actKInv W lam hlam i w, map_K_neg_root_mem_piTensorIntegralForm W lam hlam i w.2⟩ :=
  twistedShapovalov_actK W lam hlam i v w

/-- The form is nondegenerate on the left: a vector of `V_λ^ℤ` with `⟨v, w⟩ = 0` for all `w` in
`V_λ^ℤ` is zero. -/
theorem latticeTwistedShapovalov_eq_zero_left {v : piTensorIntegralForm W lam hlam}
    (h : ∀ w, latticeTwistedShapovalov W lam hlam v w = 0) : v = 0 := by
  have hv : twistedShapovalov W lam hlam v = 0 :=
    LinearMap.ext_on (span_piTensorIntegralForm W lam hlam) fun w hw => h ⟨w, hw⟩
  exact Subtype.ext ((twistedShapovalov_nondegenerate W lam hlam).1 _ fun y => by
    rw [hv, LinearMap.zero_apply])

/-- The form is nondegenerate on the right. -/
theorem latticeTwistedShapovalov_eq_zero_right {w : piTensorIntegralForm W lam hlam}
    (h : ∀ v, latticeTwistedShapovalov W lam hlam v w = 0) : w = 0 := by
  have hw : (twistedShapovalov W lam hlam).flip w = 0 :=
    LinearMap.ext_on (span_piTensorIntegralForm W lam hlam) fun v hv => h ⟨v, hv⟩
  exact Subtype.ext ((twistedShapovalov_nondegenerate W lam hlam).2 _ fun x =>
    LinearMap.congr_fun hw x)

/-- Tensoring with the highest weight vector of a new last factor is an isometry from the lattice of
the first `l` factors: `⟨x ⊗ v, y ⊗ v⟩ = ⟨x, y⟩`. -/
theorem latticeTwistedShapovalov_snocTensor_vector (lam : Fin (l + 1) → P)
    (hlam : ∀ m, W.IsDominant (lam m))
    (x y : piTensorIntegralForm W (fun m : Fin l => lam m.castSucc) fun m => hlam m.castSucc) :
    latticeTwistedShapovalov W lam hlam
        ⟨PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) x
            (vector W (lam (Fin.last l)) (hlam (Fin.last l))),
          snocTensor_vector_mem_piTensorIntegralForm W lam hlam x.2⟩
        ⟨PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) y
            (vector W (lam (Fin.last l)) (hlam (Fin.last l))),
          snocTensor_vector_mem_piTensorIntegralForm W lam hlam y.2⟩ =
      latticeTwistedShapovalov W _ _ x y :=
  twistedShapovalov_snocTensor_vector W lam hlam x y

end QuantumGroup.LatticeTwistedShapovalovSanity

/-! ### The coproduct -/

namespace Supplements.LatticeTwistedShapovalovSanity

open Supplements.TwistedShapovalov FurtherNotions.TensorBar QuantumGroup
  QuantumGroup.IntegrableModule QuantumGroup.LatticeTwistedShapovalovSanity

open scoped TensorProduct

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The form is invariant: the tensor product is a module over the quantum group through the
coproduct `F_i ⊗ K_i + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, and `⟨u v, w⟩ = ⟨v, τ(u) w⟩` for every
element `u` of the quantum group.  Here `v' = u v`, `w' = τ(u) w`, and `τ` is the antiinvolution
with `E_i ↦ q_i K_i F_i`, `F_i ↦ q_i K_i⁻¹ E_i`, followed by the bar involution. -/
theorem latticeTwistedShapovalov_apply_uq :
    ∃! ρ : Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum →ₐ[RatFunc ℚ]
        Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)),
      ((∀ i, ρ (Uq.E _ _ _ i) = actE W lam hlam i) ∧
        (∀ i, ρ (Uq.F _ _ _ i) = actF W lam hlam i) ∧
        ∀ h, ρ (Uq.K _ _ _ h) = PiTensorProduct.map fun m =>
          Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
            (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h)) ∧
      ∀ u, ∀ v v' w w' : piTensorIntegralForm W lam hlam, v' = ρ u v →
        w' = ρ (Uq.barInvolution W.torusDatum (Uq.antiInvolution _ _ W.torusDatum u)) w →
        latticeTwistedShapovalov W lam hlam v' w = latticeTwistedShapovalov W lam hlam v w' := by
  obtain ⟨ρ, ⟨hE, hF, hK⟩, h⟩ := existsUnique_algHom_act W lam hlam
  refine ⟨ρ, ⟨⟨hE, hF, hK⟩, fun u v v' w w' hv hw => ?_⟩, fun ρ' h' => h ρ' h'.1⟩
  rw [latticeTwistedShapovalov, latticeTwistedShapovalov, hv, hw]
  exact piTensorShapovalov_quasiR_apply_uq W lam hlam hE hF hK u v w

/-- On `V_λ^ℤ` the form at the preimages under `Θ` is `⟨v, Θ⁻¹ w⟩_Ш`. -/
theorem latticeTwistedShapovalov_integralQuasiR_symm (v w : piTensorIntegralForm W lam hlam) :
    latticeTwistedShapovalov W lam hlam ((integralQuasiR W lam hlam).symm v)
        ((integralQuasiR W lam hlam).symm w) =
      piTensorShapovalov W lam hlam v (Ring.inverse (quasiR W lam hlam) w) :=
  congrArg (fun x => piTensorShapovalov W lam hlam x (Ring.inverse (quasiR W lam hlam) w))
    (quasiR_inverse_quasiR W lam hlam v)

/-- The operators `piTensorE` and `piTensorF` make the tensor product a module over the quantum
group through the bar-conjugate coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i ⊗ E_i`.  For this
module the form carried over by `Θ` is invariant: `⟨Θ⁻¹ u v, Θ⁻¹ w⟩ = ⟨Θ⁻¹ v, Θ⁻¹ τ(u) w⟩`. -/
theorem latticeTwistedShapovalov_integralQuasiR_symm_apply_uq :
    ∃! ρ : Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum →ₐ[RatFunc ℚ]
        Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)),
      ((∀ i, ρ (Uq.E _ _ _ i) = piTensorE W lam hlam i) ∧
        (∀ i, ρ (Uq.F _ _ _ i) = piTensorF W lam hlam i) ∧
        ∀ h, ρ (Uq.K _ _ _ h) = PiTensorProduct.map fun m =>
          Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
            (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h)) ∧
      ∀ u, ∀ v v' w w' : piTensorIntegralForm W lam hlam, v' = ρ u v →
        w' = ρ (Uq.barInvolution W.torusDatum (Uq.antiInvolution _ _ W.torusDatum u)) w →
        latticeTwistedShapovalov W lam hlam ((integralQuasiR W lam hlam).symm v')
            ((integralQuasiR W lam hlam).symm w) =
          latticeTwistedShapovalov W lam hlam ((integralQuasiR W lam hlam).symm v)
            ((integralQuasiR W lam hlam).symm w') := by
  obtain ⟨ρ, ⟨hE, hF, hK⟩, h⟩ := existsUnique_algHom_piTensor W lam hlam
  refine ⟨ρ, ⟨⟨hE, hF, hK⟩, fun u v v' w w' hv hw => ?_⟩, fun ρ' h' => h ρ' h'.1⟩
  rw [latticeTwistedShapovalov_integralQuasiR_symm, latticeTwistedShapovalov_integralQuasiR_symm,
    hv, hw]
  exact piTensorShapovalov_inverse_apply_uq W lam hlam hE hF hK u v w

/-- For the action by `piTensorE` and `piTensorF` there is no other choice: the forms
`⟨Θ⁻¹ v, Θ⁻¹ w⟩`, for all lists of dominant weights, are the only system whose members are
antilinear in the first variable and linear in the second, satisfy `⟨u x, y⟩ = ⟨x, τ(u) y⟩` for
`u = K_i`, `E_i`, `F_i` acting in this way, and make `x ↦ x ⊗ v` an isometry, with `⟨1, 1⟩ = 1` for
the empty list. -/
theorem eq_latticeTwistedShapovalov_integralQuasiR_symm
    (B : ∀ (l : ℕ) (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m)),
      (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) →ₛₗ[ratFuncBar]
        (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) →ₗ[RatFunc ℚ] RatFunc ℚ)
    (h1 : ∀ lam hlam, B 0 lam hlam (⨂ₜ[RatFunc ℚ] m, IntegrableModule.vector W (lam m) (hlam m))
      (⨂ₜ[RatFunc ℚ] m, IntegrableModule.vector W (lam m) (hlam m)) = 1)
    (hK : ∀ l lam hlam i x y, B l lam hlam (actK W lam hlam i x) y =
      B l lam hlam x (actKInv W lam hlam i y))
    (hE : ∀ l lam hlam i x y, B l lam hlam (piTensorE W lam hlam i x) y =
      B l lam hlam x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        actKInv W lam hlam i (piTensorF W lam hlam i y)))
    (hF : ∀ l lam hlam i x y, B l lam hlam (piTensorF W lam hlam i x) y =
      B l lam hlam x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        actK W lam hlam i (piTensorE W lam hlam i y)))
    (hv : ∀ l (lam : Fin (l + 1) → P) (hlam : ∀ m, W.IsDominant (lam m)) x y,
      B (l + 1) lam hlam
          (PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) x
            (IntegrableModule.vector W (lam (Fin.last l)) (hlam (Fin.last l))))
          (PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) y
            (IntegrableModule.vector W (lam (Fin.last l)) (hlam (Fin.last l)))) =
        B l (fun m => lam m.castSucc) (fun m => hlam m.castSucc) x y) :
    ∀ (l : ℕ) (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))
      (v w : piTensorIntegralForm W lam hlam),
      B l lam hlam v w = latticeTwistedShapovalov W lam hlam
        ((integralQuasiR W lam hlam).symm v) ((integralQuasiR W lam hlam).symm w) := by
  suffices h : ∀ (l : ℕ) (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m)) x y,
      B l lam hlam x y =
        piTensorShapovalov W lam hlam x (Ring.inverse (quasiR W lam hlam) y) from
    fun l lam hlam v w => (h l lam hlam v w).trans
      (latticeTwistedShapovalov_integralQuasiR_symm W lam hlam v w).symm
  intro l
  induction l with
  | zero =>
    intro lam hlam x y
    have key : ∀ x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m),
        ∃ c : RatFunc ℚ, x = c • ⨂ₜ[RatFunc ℚ] m, IntegrableModule.vector W (lam m) (hlam m) :=
      fun x => ⟨PiTensorProduct.isEmptyEquiv (Fin 0) x,
        (PiTensorProduct.isEmptyEquiv (Fin 0)).injective (by
          rw [map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one])⟩
    have h := piTensorShapovalov_quasiR_tprod_vector W lam hlam
    have hR : quasiR W lam hlam = 1 :=
      quasiR_eq_one_of_le_one C (fun m => labels W (lam m)) zero_le_one
    rw [hR, Module.End.one_apply] at h
    obtain ⟨c, rfl⟩ := key x
    obtain ⟨d, rfl⟩ := key y
    rw [hR, Ring.inverse_one, Module.End.one_apply]
    simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, h1, h]
  | succ l ih =>
    intro lam hlam x y
    exact eq_piTensorShapovalov_inverse_of_hermitian W lam hlam _ (hK _ _ _) (hE _ _ _) (hF _ _ _)
      (fun x y => (hv l lam hlam x y).trans (ih _ _ x y)) x y

/-- For `𝔰𝔩₂` and the vector `x = v ⊗ v` of `V(1) ⊗ V(1)`: `q⁻¹ K E F x = (1 + q²) x`, for the
generators that act by `piTensorF` and `piTensorE`. -/
theorem inv_X_smul_actK_piTensorE_piTensorF_sl2 :
    (RatFunc.X : RatFunc ℚ)⁻¹ •
        actK WeightLattice.sl2 (fun _ : Fin 2 => 1) (fun _ => sl2_isDominant_one) 0
          (piTensorE WeightLattice.sl2 (fun _ => 1) (fun _ => sl2_isDominant_one) 0
            (piTensorF WeightLattice.sl2 (fun _ => 1) (fun _ => sl2_isDominant_one) 0
              (⨂ₜ[RatFunc ℚ] _, IntegrableModule.vector WeightLattice.sl2 1 sl2_isDominant_one))) =
      (1 + (RatFunc.X : RatFunc ℚ) ^ 2) •
        ⨂ₜ[RatFunc ℚ] _, IntegrableModule.vector WeightLattice.sl2 1 sl2_isDominant_one := by
  have h1 := RootForm.piTensorE_piTensorF_tprod_vector (CartanDatum.typeA 1)
    (fun _ : Fin 2 => labels WeightLattice.sl2 1) 0
  have h2 := RootForm.map_opK_tprod_vector (CartanDatum.typeA 1)
    (fun _ : Fin 2 => labels WeightLattice.sl2 1) 0
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hs : ∑ _ : Fin 2, labels WeightLattice.sl2 1 0 = 2 := rfl
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hq := RootForm.X_pow_sub_inv_ne_zero one_ne_zero
  rw [hs, hd, one_mul, pow_one] at h1
  rw [hs, hd, one_mul] at h2
  rw [pow_one] at hq
  rw [piTensorE_eq, piTensorF_eq, actK_eq]
  refine (congrArg (fun t => (RatFunc.X : RatFunc ℚ)⁻¹ • PiTensorProduct.map _ t) h1).trans ?_
  refine (congrArg (fun t => (RatFunc.X : RatFunc ℚ)⁻¹ • t)
    ((map_smul _ _ _).trans (congrArg _ h2))).trans ?_
  rw [smul_smul, smul_smul]
  refine congrArg (· • _) ?_
  rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ hX, inv_mul_eq_div, div_mul_eq_mul_div, div_eq_iff hq]
  field_simp
  ring

/-- For `𝔰𝔩₂` with its weight lattice `ℤ` and `V(1) ⊗ V(1)`, let `x = v ⊗ v`, and let `F` and `E`
act by `piTensorF` and `piTensorE`.  The form is not invariant for this action: `⟨F x, F x⟩` is
`3 - q⁻²`, and `⟨x, q⁻¹ K E F x⟩` is `1 + q²`.  The form carried over by `Θ` has
`⟨Θ⁻¹ F x, Θ⁻¹ F x⟩ = 1 + q²`, the norm of `F v` in `V(2)`. -/
theorem latticeTwistedShapovalov_sl2_piTensorF
    {x y z : piTensorIntegralForm WeightLattice.sl2 (fun _ : Fin 2 => 1)
      fun _ => sl2_isDominant_one}
    (hx : (x : ⨂[RatFunc ℚ] _ : Fin 2, IntegrableModule WeightLattice.sl2 1 sl2_isDominant_one) =
      ⨂ₜ[RatFunc ℚ] _, IntegrableModule.vector WeightLattice.sl2 1 sl2_isDominant_one)
    (hy : (y : ⨂[RatFunc ℚ] _ : Fin 2, IntegrableModule WeightLattice.sl2 1 sl2_isDominant_one) =
      piTensorF WeightLattice.sl2 (fun _ => 1) (fun _ => sl2_isDominant_one) 0 x)
    (hz : (z : ⨂[RatFunc ℚ] _ : Fin 2, IntegrableModule WeightLattice.sl2 1 sl2_isDominant_one) =
      (RatFunc.X : RatFunc ℚ)⁻¹ •
        actK WeightLattice.sl2 (fun _ => 1) (fun _ => sl2_isDominant_one) 0
          (piTensorE WeightLattice.sl2 (fun _ => 1) (fun _ => sl2_isDominant_one) 0 y)) :
    latticeTwistedShapovalov WeightLattice.sl2 _ _ y y = 3 - ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ ∧
      latticeTwistedShapovalov WeightLattice.sl2 _ _ x z = 1 + (RatFunc.X : RatFunc ℚ) ^ 2 ∧
      latticeTwistedShapovalov WeightLattice.sl2 _ _ ((integralQuasiR WeightLattice.sl2 _ _).symm y)
        ((integralQuasiR WeightLattice.sl2 _ _).symm y) = 1 + (RatFunc.X : RatFunc ℚ) ^ 2 := by
  have hF := piTensorShapovalov_piTensorF_inverse WeightLattice.sl2 (fun _ : Fin 2 => 1)
    (fun _ => sl2_isDominant_one) 0 x y
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hR := quasiR_tprod_vector WeightLattice.sl2 (fun _ : Fin 2 => 1) fun _ => sl2_isDominant_one
  have h1 := piTensorShapovalov_quasiR_tprod_vector WeightLattice.sl2 (fun _ : Fin 2 => 1)
    fun _ => sl2_isDominant_one
  rw [hR] at h1
  rw [hd, pow_one, ← hy, ← hz] at hF
  rw [hx] at hy
  have hz' := hz.trans (by rw [hy, inv_X_smul_actK_piTensorE_piTensorF_sl2])
  refine ⟨(latticeTwistedShapovalov_sl2_norm (v := ⟨_, actF_mem_piTensorIntegralForm _ _ _ _
    (tprod_vector_mem_piTensorIntegralForm _ _ _)⟩) rfl hy).2, ?_, ?_⟩
  · rw [latticeTwistedShapovalov, hx, hz', map_smul, hR, h1, smul_eq_mul, mul_one]
  · rw [latticeTwistedShapovalov_integralQuasiR_symm, hF, hx, hz', map_smul, map_smul,
      inverse_quasiR_eq WeightLattice.sl2 _ _ hR, h1, smul_eq_mul, mul_one]

end Supplements.LatticeTwistedShapovalovSanity
