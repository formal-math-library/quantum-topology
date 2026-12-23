/-
The Hopf algebra structure of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.Unrolled
import Canon.Lemmas.QuantumGroup.UnrolledPresentation
import Canon.Lemmas.Hopf.AntipodeOfAntiHom
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The Hopf algebra structure of `U_q^H sl(2)`

The unrolled quantum group `QuantumGroup.UnrolledSl2 k q` is a Hopf algebra in which `K` is
group-like, `H` is primitive and `Δ E = 1 ⊗ E + E ⊗ K`, `Δ F = K⁻¹ ⊗ F + F ⊗ 1`. The coproduct,
the counit and the antipode are first built as algebra maps on the generators
(`comulAlgHom`, `counitAlgHom`, `antipodeAlgHom`, the last one into the opposite algebra).

## Main definitions

* `QuantumGroup.UnrolledSl2.instHopfAlgebra`: the Hopf algebra structure.
-/

open TensorProduct

namespace QuantumGroup

universe u

namespace UnrolledSl2

variable {k : Type u} [Field k] {q : kˣ}

/-- The images of `K`, `E`, `K⁻¹` under the coproduct satisfy `K E K⁻¹ = q² E`. -/
theorem comul_rel_KE :
    ((K ⊗ₜ[k] K) * (1 ⊗ₜ[k] E + E ⊗ₜ[k] K) * (Kinv ⊗ₜ[k] Kinv) :
      UnrolledSl2 k q ⊗[k] UnrolledSl2 k q) = ((q : k) ^ 2) • (1 ⊗ₜ[k] E + E ⊗ₜ[k] K) := by
  simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_add, mul_one,
    K_mul_Kinv, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    mul_assoc, K_mul_E_mul_Kinv']

/-- The images of `K`, `F`, `K⁻¹` under the coproduct satisfy `K F K⁻¹ = q⁻² F`. -/
theorem comul_rel_KF :
    ((K ⊗ₜ[k] K) * (Kinv ⊗ₜ[k] F + F ⊗ₜ[k] 1) * (Kinv ⊗ₜ[k] Kinv) :
      UnrolledSl2 k q ⊗[k] UnrolledSl2 k q) = ((q : k)⁻¹ ^ 2) • (Kinv ⊗ₜ[k] F + F ⊗ₜ[k] 1) := by
  simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_add, one_mul, mul_one,
    K_mul_Kinv, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    mul_assoc, K_mul_F_mul_Kinv']

/-- The images of `E`, `F` under the coproduct satisfy `[E, F] = (q - q⁻¹)⁻¹ (K - K⁻¹)`. -/
theorem comul_rel_EF :
    ((1 ⊗ₜ[k] E + E ⊗ₜ[k] K) * (Kinv ⊗ₜ[k] F + F ⊗ₜ[k] 1) -
      (Kinv ⊗ₜ[k] F + F ⊗ₜ[k] 1) * (1 ⊗ₜ[k] E + E ⊗ₜ[k] K) :
      UnrolledSl2 k q ⊗[k] UnrolledSl2 k q) =
      ((q : k) - (q : k)⁻¹)⁻¹ • (K ⊗ₜ[k] K - Kinv ⊗ₜ[k] Kinv) := by
  simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_add, one_mul, mul_one,
    E_mul_Kinv, K_mul_F, E_mul_F, TensorProduct.tmul_add, TensorProduct.add_tmul,
    TensorProduct.tmul_sub, TensorProduct.sub_tmul, smul_sub,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, inv_sq_mul_sq, one_smul]
  abel

/-- The coproduct of the unrolled quantum group, as an algebra map: `Δ E = 1 ⊗ E + E ⊗ K`,
`Δ F = K⁻¹ ⊗ F + F ⊗ 1`, `Δ K = K ⊗ K`, `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`, `Δ H = H ⊗ 1 + 1 ⊗ H`. -/
noncomputable def comulAlgHom : UnrolledSl2 k q →ₐ[k] UnrolledSl2 k q ⊗[k] UnrolledSl2 k q :=
  lift (1 ⊗ₜ E + E ⊗ₜ K) (Kinv ⊗ₜ F + F ⊗ₜ 1) (K ⊗ₜ K) (Kinv ⊗ₜ Kinv) (H ⊗ₜ 1 + 1 ⊗ₜ H)
    (by simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_add, one_mul, mul_one,
          H_mul_K])
    (by simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_add, one_mul, mul_one,
          H_mul_Kinv])
    (by
      simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_add, one_mul, mul_one,
        H_mul_K, H_mul_E, TensorProduct.tmul_add, TensorProduct.add_tmul, smul_add,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      abel)
    (by
      simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_add, one_mul, mul_one,
        H_mul_Kinv, H_mul_F, TensorProduct.tmul_add, TensorProduct.add_tmul, smul_add,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      abel)
    (by simp [K_mul_Kinv, Algebra.TensorProduct.one_def])
    (by simp [Kinv_mul_K, Algebra.TensorProduct.one_def])
    comul_rel_KE comul_rel_KF comul_rel_EF

/-- The counit of the unrolled quantum group, as an algebra map: `ε E = ε F = ε H = 0` and
`ε K = ε K⁻¹ = 1`. -/
noncomputable def counitAlgHom : UnrolledSl2 k q →ₐ[k] k :=
  lift 0 0 1 1 0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp)

/-- The images of `H`, `E` under the antipode satisfy `[H, E] = 2 E` in the opposite algebra. -/
theorem antipode_rel_HE :
    (E * Kinv * H - H * (E * Kinv) : UnrolledSl2 k q) = (2 : k) • (-(E * Kinv)) := by
  rw [mul_assoc E Kinv H, ← H_mul_Kinv, ← mul_assoc, ← mul_assoc, ← sub_mul, ← neg_sub,
    H_mul_E_sub, neg_mul, smul_mul_assoc, smul_neg]

/-- The images of `H`, `F` under the antipode satisfy `[H, F] = -2 F` in the opposite algebra. -/
theorem antipode_rel_HF :
    (K * F * H - H * (K * F) : UnrolledSl2 k q) = (-2 : k) • (-(K * F)) := by
  rw [← mul_assoc H K F, H_mul_K, mul_assoc, mul_assoc, ← mul_sub, ← neg_sub, H_mul_F_sub,
    mul_neg, mul_smul_comm, smul_neg, neg_smul, neg_neg]

/-- The images of `K`, `E` under the antipode satisfy `K E K⁻¹ = q² E` in the opposite algebra. -/
theorem antipode_rel_KE :
    (K * (-(E * Kinv)) * Kinv : UnrolledSl2 k q) = ((q : k) ^ 2) • (-(E * Kinv)) := by
  rw [mul_neg, neg_mul, ← mul_assoc, K_mul_E_mul_Kinv, smul_mul_assoc, smul_neg]

/-- The images of `K`, `F` under the antipode satisfy `K F K⁻¹ = q⁻² F` in the opposite
algebra. -/
theorem antipode_rel_KF :
    (K * (-(K * F)) * Kinv : UnrolledSl2 k q) = ((q : k)⁻¹ ^ 2) • (-(K * F)) := by
  rw [mul_neg, neg_mul, mul_assoc, mul_assoc, K_mul_F_mul_Kinv', mul_smul_comm, smul_neg]

/-- The images of `E`, `F` under the antipode satisfy `[E, F] = (q - q⁻¹)⁻¹ (K - K⁻¹)` in the
opposite algebra. -/
theorem antipode_rel_EF :
    (K * F * (E * Kinv) - E * Kinv * (K * F) : UnrolledSl2 k q) =
      ((q : k) - (q : k)⁻¹)⁻¹ • (Kinv - K) := by
  have h1 : (K * F * (E * Kinv) : UnrolledSl2 k q) = F * E := by
    have : (K * F * (E * Kinv) : UnrolledSl2 k q) = (K * F * Kinv) * (K * E * Kinv) := by
      simp only [mul_assoc, Kinv_mul_K_mul]
    rw [this, K_mul_F_mul_Kinv, K_mul_E_mul_Kinv, smul_mul_smul_comm, inv_sq_mul_sq, one_smul]
  have h2 : (E * Kinv * (K * F) : UnrolledSl2 k q) = E * F := by
    simp only [mul_assoc, Kinv_mul_K_mul]
  rw [h1, h2, ← neg_sub, E_mul_F_sub, ← smul_neg, neg_sub]

/-- The antipode of the unrolled quantum group, as an algebra map to the opposite algebra:
`S E = -E K⁻¹`, `S F = -K F`, `S K = K⁻¹`, `S K⁻¹ = K`, `S H = -H`. -/
noncomputable def antipodeAlgHom : UnrolledSl2 k q →ₐ[k] (UnrolledSl2 k q)ᵐᵒᵖ :=
  lift (MulOpposite.op (-(E * Kinv))) (MulOpposite.op (-(K * F))) (MulOpposite.op Kinv)
    (MulOpposite.op K) (MulOpposite.op (-H))
    (by simp only [← MulOpposite.op_mul, mul_neg, neg_mul, H_mul_Kinv])
    (by simp only [← MulOpposite.op_mul, mul_neg, neg_mul, H_mul_K])
    (by
      simp only [← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_smul, mul_neg,
        neg_mul, neg_neg]
      rw [antipode_rel_HE])
    (by
      simp only [← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_smul, mul_neg,
        neg_mul, neg_neg]
      rw [antipode_rel_HF])
    (by simp only [← MulOpposite.op_mul, K_mul_Kinv, MulOpposite.op_one])
    (by simp only [← MulOpposite.op_mul, Kinv_mul_K, MulOpposite.op_one])
    (by
      simp only [← MulOpposite.op_mul, ← MulOpposite.op_smul, ← mul_assoc]
      rw [antipode_rel_KE])
    (by
      simp only [← MulOpposite.op_mul, ← MulOpposite.op_smul, ← mul_assoc]
      rw [antipode_rel_KF])
    (by
      simp only [← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_smul, mul_neg,
        neg_mul, neg_neg]
      rw [antipode_rel_EF])

/-- `Δ E = 1 ⊗ E + E ⊗ K`. -/
@[simp] theorem comulAlgHom_E :
    comulAlgHom (E : UnrolledSl2 k q) = 1 ⊗ₜ E + E ⊗ₜ K := lift_E ..

/-- `Δ F = K⁻¹ ⊗ F + F ⊗ 1`. -/
@[simp] theorem comulAlgHom_F :
    comulAlgHom (F : UnrolledSl2 k q) = Kinv ⊗ₜ F + F ⊗ₜ 1 := lift_F ..

/-- `Δ K = K ⊗ K`. -/
@[simp] theorem comulAlgHom_K :
    comulAlgHom (K : UnrolledSl2 k q) = K ⊗ₜ K := lift_K ..

/-- `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`. -/
@[simp] theorem comulAlgHom_Kinv :
    comulAlgHom (Kinv : UnrolledSl2 k q) = Kinv ⊗ₜ Kinv := lift_Kinv ..

/-- `Δ H = H ⊗ 1 + 1 ⊗ H`. -/
@[simp] theorem comulAlgHom_H :
    comulAlgHom (H : UnrolledSl2 k q) = H ⊗ₜ 1 + 1 ⊗ₜ H := lift_H ..

/-- `ε E = 0`. -/
@[simp] theorem counitAlgHom_E : counitAlgHom (E : UnrolledSl2 k q) = 0 := lift_E ..

/-- `ε F = 0`. -/
@[simp] theorem counitAlgHom_F : counitAlgHom (F : UnrolledSl2 k q) = 0 := lift_F ..

/-- `ε K = 1`. -/
@[simp] theorem counitAlgHom_K : counitAlgHom (K : UnrolledSl2 k q) = 1 := lift_K ..

/-- `ε K⁻¹ = 1`. -/
@[simp] theorem counitAlgHom_Kinv : counitAlgHom (Kinv : UnrolledSl2 k q) = 1 := lift_Kinv ..

/-- `ε H = 0`. -/
@[simp] theorem counitAlgHom_H : counitAlgHom (H : UnrolledSl2 k q) = 0 := lift_H ..

/-- `S E = -E K⁻¹`. -/
@[simp] theorem antipodeAlgHom_E :
    antipodeAlgHom (E : UnrolledSl2 k q) = MulOpposite.op (-(E * Kinv)) := lift_E ..

/-- `S F = -K F`. -/
@[simp] theorem antipodeAlgHom_F :
    antipodeAlgHom (F : UnrolledSl2 k q) = MulOpposite.op (-(K * F)) := lift_F ..

/-- `S K = K⁻¹`. -/
@[simp] theorem antipodeAlgHom_K :
    antipodeAlgHom (K : UnrolledSl2 k q) = MulOpposite.op Kinv := lift_K ..

/-- `S K⁻¹ = K`. -/
@[simp] theorem antipodeAlgHom_Kinv :
    antipodeAlgHom (Kinv : UnrolledSl2 k q) = MulOpposite.op K := lift_Kinv ..

/-- `S H = -H`. -/
@[simp] theorem antipodeAlgHom_H :
    antipodeAlgHom (H : UnrolledSl2 k q) = MulOpposite.op (-H) := lift_H ..

/-- The coproduct is coassociative. -/
theorem comul_coassoc :
    (Algebra.TensorProduct.assoc k k k (UnrolledSl2 k q) (UnrolledSl2 k q)
        (UnrolledSl2 k q)).toAlgHom.comp
      ((Algebra.TensorProduct.map comulAlgHom (.id k (UnrolledSl2 k q))).comp comulAlgHom) =
      (Algebra.TensorProduct.map (.id k (UnrolledSl2 k q)) comulAlgHom).comp comulAlgHom := by
  apply hom_ext <;>
    simp [TensorProduct.tmul_add, TensorProduct.add_tmul, Algebra.TensorProduct.one_def, add_assoc]

/-- The counit is a left unit for the coproduct. -/
theorem counit_rTensor :
    (Algebra.TensorProduct.map counitAlgHom (.id k (UnrolledSl2 k q))).comp comulAlgHom =
      (Algebra.TensorProduct.lid k (UnrolledSl2 k q)).symm := by
  apply hom_ext <;> simp

/-- The counit is a right unit for the coproduct. -/
theorem counit_lTensor :
    (Algebra.TensorProduct.map (.id k (UnrolledSl2 k q)) counitAlgHom).comp comulAlgHom =
      (Algebra.TensorProduct.rid k k (UnrolledSl2 k q)).symm := by
  apply hom_ext <;> simp

/-- The identity `∑ S(a₁) a₂ = ε(a)` on the five generators. -/
theorem antipode_left_gen (i : Fin 5) :
    LinearMap.mul' k (UnrolledSl2 k q)
        ((Hopf.antiHomLinear antipodeAlgHom).rTensor _ (comulAlgHom (mk (FreeAlgebra.ι k i)))) =
      algebraMap k (UnrolledSl2 k q)
        (counitAlgHom (mk (FreeAlgebra.ι k i) : UnrolledSl2 k q)) := by
  fin_cases i
  · change LinearMap.mul' k _ ((Hopf.antiHomLinear antipodeAlgHom).rTensor _ (comulAlgHom E)) =
      algebraMap k _ (counitAlgHom E)
    simp [mul_assoc, Kinv_mul_K]
  · change LinearMap.mul' k _ ((Hopf.antiHomLinear antipodeAlgHom).rTensor _ (comulAlgHom F)) =
      algebraMap k _ (counitAlgHom F)
    simp
  · change LinearMap.mul' k _ ((Hopf.antiHomLinear antipodeAlgHom).rTensor _ (comulAlgHom K)) =
      algebraMap k _ (counitAlgHom K)
    simp [Kinv_mul_K]
  · change LinearMap.mul' k _
      ((Hopf.antiHomLinear antipodeAlgHom).rTensor _ (comulAlgHom Kinv)) =
      algebraMap k _ (counitAlgHom Kinv)
    simp [K_mul_Kinv]
  · change LinearMap.mul' k _ ((Hopf.antiHomLinear antipodeAlgHom).rTensor _ (comulAlgHom H)) =
      algebraMap k _ (counitAlgHom H)
    simp

/-- The identity `∑ a₁ S(a₂) = ε(a)` on the five generators. -/
theorem antipode_right_gen (i : Fin 5) :
    LinearMap.mul' k (UnrolledSl2 k q)
        ((Hopf.antiHomLinear antipodeAlgHom).lTensor _ (comulAlgHom (mk (FreeAlgebra.ι k i)))) =
      algebraMap k (UnrolledSl2 k q)
        (counitAlgHom (mk (FreeAlgebra.ι k i) : UnrolledSl2 k q)) := by
  fin_cases i
  · change LinearMap.mul' k _ ((Hopf.antiHomLinear antipodeAlgHom).lTensor _ (comulAlgHom E)) =
      algebraMap k _ (counitAlgHom E)
    simp
  · change LinearMap.mul' k _ ((Hopf.antiHomLinear antipodeAlgHom).lTensor _ (comulAlgHom F)) =
      algebraMap k _ (counitAlgHom F)
    simp [← mul_assoc, Kinv_mul_K]
  · change LinearMap.mul' k _ ((Hopf.antiHomLinear antipodeAlgHom).lTensor _ (comulAlgHom K)) =
      algebraMap k _ (counitAlgHom K)
    simp [K_mul_Kinv]
  · change LinearMap.mul' k _
      ((Hopf.antiHomLinear antipodeAlgHom).lTensor _ (comulAlgHom Kinv)) =
      algebraMap k _ (counitAlgHom Kinv)
    simp [Kinv_mul_K]
  · change LinearMap.mul' k _ ((Hopf.antiHomLinear antipodeAlgHom).lTensor _ (comulAlgHom H)) =
      algebraMap k _ (counitAlgHom H)
    simp

/-- The identity `∑ S(a₁) a₂ = ε(a)` for every element. -/
theorem antipode_left (a : UnrolledSl2 k q) :
    LinearMap.mul' k (UnrolledSl2 k q)
        ((Hopf.antiHomLinear antipodeAlgHom).rTensor _ (comulAlgHom a)) =
      algebraMap k (UnrolledSl2 k q) (counitAlgHom a) := by
  obtain ⟨x, rfl⟩ := mk_surjective a
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Hopf.antipode_left_algebraMap _ _ _ r
  | grade1 i => exact antipode_left_gen i
  | mul a b ha hb =>
    rw [map_mul]
    exact Hopf.antipode_left_mul _ _ _ ha hb
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The identity `∑ a₁ S(a₂) = ε(a)` for every element. -/
theorem antipode_right (a : UnrolledSl2 k q) :
    LinearMap.mul' k (UnrolledSl2 k q)
        ((Hopf.antiHomLinear antipodeAlgHom).lTensor _ (comulAlgHom a)) =
      algebraMap k (UnrolledSl2 k q) (counitAlgHom a) := by
  obtain ⟨x, rfl⟩ := mk_surjective a
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Hopf.antipode_right_algebraMap _ _ _ r
  | grade1 i => exact antipode_right_gen i
  | mul a b ha hb =>
    rw [map_mul]
    exact Hopf.antipode_right_mul _ _ _ ha hb
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The Hopf algebra structure of the unrolled quantum group `U_q^H sl(2)`. The coproduct `Δ`,
the counit `ε` and the antipode `S` are given on the generators by

* `Δ E = 1 ⊗ E + E ⊗ K`, `ε E = 0`, `S E = -E K⁻¹`;
* `Δ F = K⁻¹ ⊗ F + F ⊗ 1`, `ε F = 0`, `S F = -K F`;
* `Δ H = H ⊗ 1 + 1 ⊗ H`, `ε H = 0`, `S H = -H`;
* `Δ K = K ⊗ K`, `ε K = 1`, `S K = K⁻¹`;
* `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`, `ε K⁻¹ = 1`, `S K⁻¹ = K`;

`Δ` and `ε` are algebra maps and `S` reverses products.

See more: costantino-geer-patureau-surgery-non-semisimple p.38 -/
noncomputable instance instHopfAlgebra : HopfAlgebra k (UnrolledSl2 k q) :=
  { Bialgebra.ofAlgHom comulAlgHom counitAlgHom comul_coassoc counit_rTensor counit_lTensor with
    antipode := Hopf.antiHomLinear antipodeAlgHom
    mul_antipode_rTensor_comul := LinearMap.ext antipode_left
    mul_antipode_lTensor_comul := LinearMap.ext antipode_right }

end UnrolledSl2

end QuantumGroup
