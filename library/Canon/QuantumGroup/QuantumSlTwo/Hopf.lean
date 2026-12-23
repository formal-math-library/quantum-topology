/-
The Hopf algebra structure of the quantum group of `sl₂` given by generators and relations.
-/
import Canon.QuantumGroup.QuantumSlTwo
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation
import Canon.Lemmas.Hopf.AntipodeOfAntiHom
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The Hopf algebra structure of `U_q(sl₂)`

The algebra `QuantumGroup.QuantumSlTwo q` is a Hopf algebra in which `K` is group-like and
`Δ E = 1 ⊗ E + E ⊗ K`, `Δ F = K⁻¹ ⊗ F + F ⊗ 1`. The three structure maps are first built as
algebra maps on the generators, the antipode into the opposite algebra.

## Main definitions

* `QuantumGroup.QuantumSlTwo.instHopfAlgebra`: the Hopf algebra structure.
-/

open TensorProduct

namespace QuantumGroup

namespace QuantumSlTwo

universe u

variable {k : Type u} [Field k] (q : kˣ)

/-- `q⁻² q² = 1`, with the exponents of the defining relations. -/
theorem zpow_neg_two_mul_sq : (q : k) ^ (-2 : ℤ) * (q : k) ^ 2 = 1 := by
  rw [zpow_neg, zpow_ofNat, inv_mul_cancel₀ (pow_ne_zero 2 q.ne_zero)]

/-- `E K⁻¹ = q² K⁻¹ E`. -/
theorem E_mul_Kinv_eq : E q * Kinv q = (q : k) ^ 2 • (Kinv q * E q) := by
  have h := congrArg (Kinv q * ·) (K_mul_E_mul_Kinv q)
  simpa only [← mul_assoc, Kinv_mul_K, one_mul, mul_smul_comm] using h

/-- The images of `E` and `F` under the coproduct satisfy the commutator relation. -/
theorem comul_rel_EF :
    ((1 ⊗ₜ[k] E q + E q ⊗ₜ[k] K q) * (Kinv q ⊗ₜ[k] F q + F q ⊗ₜ[k] 1) -
      (Kinv q ⊗ₜ[k] F q + F q ⊗ₜ[k] 1) * (1 ⊗ₜ[k] E q + E q ⊗ₜ[k] K q) :
      QuantumSlTwo q ⊗[k] QuantumSlTwo q) =
      ((q : k) - (q : k)⁻¹)⁻¹ • (K q ⊗ₜ[k] K q - Kinv q ⊗ₜ[k] Kinv q) := by
  have hEF : E q * F q = F q * E q + ((q : k) - (q : k)⁻¹)⁻¹ • (K q - Kinv q) := by
    rw [← E_mul_F_sub_F_mul_E]; abel
  simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_add, one_mul, mul_one,
    E_mul_Kinv_eq, K_mul_F, hEF, TensorProduct.tmul_add, TensorProduct.add_tmul,
    TensorProduct.tmul_sub, TensorProduct.sub_tmul, smul_sub,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
    zpow_neg_two_mul_sq, one_smul]
  abel

/-- The coproduct of the quantum group of `sl₂`, as an algebra map: `Δ E = 1 ⊗ E + E ⊗ K`,
`Δ F = K⁻¹ ⊗ F + F ⊗ 1`, `Δ K = K ⊗ K`, `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`. -/
noncomputable def comulAlgHom : QuantumSlTwo q →ₐ[k] QuantumSlTwo q ⊗[k] QuantumSlTwo q :=
  lift q (1 ⊗ₜ E q + E q ⊗ₜ K q) (Kinv q ⊗ₜ F q + F q ⊗ₜ 1) (K q ⊗ₜ K q) (Kinv q ⊗ₜ Kinv q)
    (by simp [K_mul_Kinv, Algebra.TensorProduct.one_def])
    (by simp [Kinv_mul_K, Algebra.TensorProduct.one_def])
    (by simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_add, mul_one, K_mul_Kinv,
      smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul, K_mul_E_mul_Kinv, mul_assoc (K q) (K q)])
    (by simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_add, one_mul, mul_one,
      K_mul_Kinv, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      K_mul_F_mul_Kinv])
    (comul_rel_EF q)

/-- The counit of the quantum group of `sl₂`, as an algebra map: `ε E = ε F = 0`,
`ε K = ε K⁻¹ = 1`. -/
noncomputable def counitAlgHom : QuantumSlTwo q →ₐ[k] k :=
  lift q 0 0 1 1 (by simp) (by simp) (by simp) (by simp) (by simp)

/-- The images of `E` and `F` under the antipode satisfy the commutator relation in the opposite
algebra. -/
theorem antipode_rel_EF :
    K q * F q * (E q * Kinv q) - E q * Kinv q * (K q * F q) =
      ((q : k) - (q : k)⁻¹)⁻¹ • (Kinv q - K q) := by
  have h1 : K q * F q * (E q * Kinv q) = F q * E q := by
    calc K q * F q * (E q * Kinv q)
        = K q * F q * (Kinv q * K q) * E q * Kinv q := by
          rw [Kinv_mul_K, mul_one, ← mul_assoc]
      _ = (K q * F q * Kinv q) * (K q * E q * Kinv q) := by simp only [mul_assoc]
      _ = F q * E q := by
          rw [K_mul_F_mul_Kinv, K_mul_E_mul_Kinv, smul_mul_smul_comm, zpow_neg_two_mul_sq,
            one_smul]
  have h2 : E q * Kinv q * (K q * F q) = E q * F q := by
    rw [mul_assoc, ← mul_assoc (Kinv q), Kinv_mul_K, one_mul]
  rw [h1, h2, ← neg_sub, E_mul_F_sub_F_mul_E, ← smul_neg, neg_sub]

/-- The antipode of the quantum group of `sl₂`, as an algebra map to the opposite algebra:
`S E = -E K⁻¹`, `S F = -K F`, `S K = K⁻¹`, `S K⁻¹ = K`. -/
noncomputable def antipodeAlgHom : QuantumSlTwo q →ₐ[k] (QuantumSlTwo q)ᵐᵒᵖ :=
  lift q (MulOpposite.op (-(E q * Kinv q))) (MulOpposite.op (-(K q * F q)))
    (MulOpposite.op (Kinv q)) (MulOpposite.op (K q))
    (by simp only [← MulOpposite.op_mul, K_mul_Kinv, MulOpposite.op_one])
    (by simp only [← MulOpposite.op_mul, Kinv_mul_K, MulOpposite.op_one])
    (by
      simp only [← MulOpposite.op_mul, ← MulOpposite.op_smul]
      rw [← mul_assoc, mul_neg, neg_mul, ← mul_assoc, K_mul_E_mul_Kinv, smul_mul_assoc,
        smul_neg])
    (by
      simp only [← MulOpposite.op_mul, ← MulOpposite.op_smul]
      rw [← mul_assoc, mul_neg, neg_mul, mul_assoc, mul_assoc, ← mul_assoc (K q) (F q),
        K_mul_F_mul_Kinv, mul_smul_comm, smul_neg])
    (by
      simp only [← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_smul, mul_neg,
        neg_mul, neg_neg]
      rw [antipode_rel_EF])

/-- `Δ E = 1 ⊗ E + E ⊗ K`. -/
@[simp] theorem comulAlgHom_E : comulAlgHom q (E q) = 1 ⊗ₜ E q + E q ⊗ₜ K q := lift_E ..

/-- `Δ F = K⁻¹ ⊗ F + F ⊗ 1`. -/
@[simp] theorem comulAlgHom_F : comulAlgHom q (F q) = Kinv q ⊗ₜ F q + F q ⊗ₜ 1 := lift_F ..

/-- `Δ K = K ⊗ K`. -/
@[simp] theorem comulAlgHom_K : comulAlgHom q (K q) = K q ⊗ₜ K q := lift_K ..

/-- `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`. -/
@[simp] theorem comulAlgHom_Kinv : comulAlgHom q (Kinv q) = Kinv q ⊗ₜ Kinv q := lift_Kinv ..

/-- `ε E = 0`. -/
@[simp] theorem counitAlgHom_E : counitAlgHom q (E q) = 0 := lift_E ..

/-- `ε F = 0`. -/
@[simp] theorem counitAlgHom_F : counitAlgHom q (F q) = 0 := lift_F ..

/-- `ε K = 1`. -/
@[simp] theorem counitAlgHom_K : counitAlgHom q (K q) = 1 := lift_K ..

/-- `ε K⁻¹ = 1`. -/
@[simp] theorem counitAlgHom_Kinv : counitAlgHom q (Kinv q) = 1 := lift_Kinv ..

/-- `S E = -E K⁻¹`. -/
@[simp] theorem antipodeAlgHom_E :
    antipodeAlgHom q (E q) = MulOpposite.op (-(E q * Kinv q)) := lift_E ..

/-- `S F = -K F`. -/
@[simp] theorem antipodeAlgHom_F :
    antipodeAlgHom q (F q) = MulOpposite.op (-(K q * F q)) := lift_F ..

/-- `S K = K⁻¹`. -/
@[simp] theorem antipodeAlgHom_K : antipodeAlgHom q (K q) = MulOpposite.op (Kinv q) := lift_K ..

/-- `S K⁻¹ = K`. -/
@[simp] theorem antipodeAlgHom_Kinv :
    antipodeAlgHom q (Kinv q) = MulOpposite.op (K q) := lift_Kinv ..

/-- The coproduct is coassociative. -/
theorem comul_coassoc :
    (Algebra.TensorProduct.assoc k k k (QuantumSlTwo q) (QuantumSlTwo q)
        (QuantumSlTwo q)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulAlgHom q) (.id k (QuantumSlTwo q))).comp
        (comulAlgHom q)) =
      (Algebra.TensorProduct.map (.id k (QuantumSlTwo q)) (comulAlgHom q)).comp
        (comulAlgHom q) := by
  apply algHom_ext <;>
    simp [TensorProduct.tmul_add, TensorProduct.add_tmul, Algebra.TensorProduct.one_def, add_assoc]

/-- The counit is a left unit for the coproduct. -/
theorem counit_rTensor :
    (Algebra.TensorProduct.map (counitAlgHom q) (.id k (QuantumSlTwo q))).comp (comulAlgHom q) =
      (Algebra.TensorProduct.lid k (QuantumSlTwo q)).symm := by
  apply algHom_ext <;> simp

/-- The counit is a right unit for the coproduct. -/
theorem counit_lTensor :
    (Algebra.TensorProduct.map (.id k (QuantumSlTwo q)) (counitAlgHom q)).comp (comulAlgHom q) =
      (Algebra.TensorProduct.rid k k (QuantumSlTwo q)).symm := by
  apply algHom_ext <;> simp

/-- The identity `∑ S(a₁) a₂ = ε(a)` for every element. -/
theorem antipode_left (a : QuantumSlTwo q) :
    LinearMap.mul' k (QuantumSlTwo q)
        ((Hopf.antiHomLinear (antipodeAlgHom q)).rTensor _ (comulAlgHom q a)) =
      algebraMap k (QuantumSlTwo q) (counitAlgHom q a) := by
  obtain ⟨x, rfl⟩ := mk_surjective q a
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Hopf.antipode_left_algebraMap _ _ _ r
  | grade1 i =>
    have hi : ∀ g ∈ [E q, F q, K q, Kinv q], LinearMap.mul' k (QuantumSlTwo q)
        ((Hopf.antiHomLinear (antipodeAlgHom q)).rTensor _ (comulAlgHom q g)) =
        algebraMap k (QuantumSlTwo q) (counitAlgHom q g) := by
      simp [mul_assoc, Kinv_mul_K, K_mul_Kinv]
    refine hi _ ?_
    fin_cases i <;> simp [E, F, K, Kinv]
  | mul a b ha hb =>
    rw [map_mul]
    exact Hopf.antipode_left_mul _ _ _ ha hb
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The identity `∑ a₁ S(a₂) = ε(a)` for every element. -/
theorem antipode_right (a : QuantumSlTwo q) :
    LinearMap.mul' k (QuantumSlTwo q)
        ((Hopf.antiHomLinear (antipodeAlgHom q)).lTensor _ (comulAlgHom q a)) =
      algebraMap k (QuantumSlTwo q) (counitAlgHom q a) := by
  obtain ⟨x, rfl⟩ := mk_surjective q a
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Hopf.antipode_right_algebraMap _ _ _ r
  | grade1 i =>
    have hi : ∀ g ∈ [E q, F q, K q, Kinv q], LinearMap.mul' k (QuantumSlTwo q)
        ((Hopf.antiHomLinear (antipodeAlgHom q)).lTensor _ (comulAlgHom q g)) =
        algebraMap k (QuantumSlTwo q) (counitAlgHom q g) := by
      simp [← mul_assoc, Kinv_mul_K, K_mul_Kinv]
    refine hi _ ?_
    fin_cases i <;> simp [E, F, K, Kinv]
  | mul a b ha hb =>
    rw [map_mul]
    exact Hopf.antipode_right_mul _ _ _ ha hb
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The Hopf algebra structure of the quantum group `U_q(sl₂)`. The coproduct `Δ`, the counit `ε`
and the antipode `S` are given on the generators by

* `Δ E = 1 ⊗ E + E ⊗ K`, `ε E = 0`, `S E = -E K⁻¹`;
* `Δ F = K⁻¹ ⊗ F + F ⊗ 1`, `ε F = 0`, `S F = -K F`;
* `Δ K = K ⊗ K`, `ε K = 1`, `S K = K⁻¹`;
* `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`, `ε K⁻¹ = 1`, `S K⁻¹ = K`;

`Δ` and `ε` are algebra maps and `S` reverses products.

See more: gpt-modified-6j-symbols p.17
Convention: the sources take `q` other than `1` and `-1`; the same formulas define a Hopf algebra for every unit `q`, also `q = 1` and `q = -1`, where the algebra is commutative. -/
noncomputable instance instHopfAlgebra : HopfAlgebra k (QuantumSlTwo q) :=
  { Bialgebra.ofAlgHom (comulAlgHom q) (counitAlgHom q) (comul_coassoc q) (counit_rTensor q)
      (counit_lTensor q) with
    antipode := Hopf.antiHomLinear (antipodeAlgHom q)
    mul_antipode_rTensor_comul := LinearMap.ext (antipode_left q)
    mul_antipode_lTensor_comul := LinearMap.ext (antipode_right q) }

/-- `Δ E = 1 ⊗ E + E ⊗ K`. -/
@[simp] theorem comul_E :
    CoalgebraStruct.comul (R := k) (E q) = 1 ⊗ₜ E q + E q ⊗ₜ K q :=
  comulAlgHom_E q

/-- `Δ F = K⁻¹ ⊗ F + F ⊗ 1`. -/
@[simp] theorem comul_F :
    CoalgebraStruct.comul (R := k) (F q) = Kinv q ⊗ₜ F q + F q ⊗ₜ 1 :=
  comulAlgHom_F q

/-- `Δ K = K ⊗ K`. -/
@[simp] theorem comul_K :
    CoalgebraStruct.comul (R := k) (K q) = K q ⊗ₜ K q :=
  comulAlgHom_K q

/-- `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`. -/
@[simp] theorem comul_Kinv :
    CoalgebraStruct.comul (R := k) (Kinv q) = Kinv q ⊗ₜ Kinv q :=
  comulAlgHom_Kinv q

/-- `ε E = 0`. -/
@[simp] theorem counit_E : CoalgebraStruct.counit (R := k) (E q) = 0 :=
  counitAlgHom_E q

/-- `ε F = 0`. -/
@[simp] theorem counit_F : CoalgebraStruct.counit (R := k) (F q) = 0 :=
  counitAlgHom_F q

/-- `ε K = 1`. -/
@[simp] theorem counit_K : CoalgebraStruct.counit (R := k) (K q) = 1 :=
  counitAlgHom_K q

/-- `ε K⁻¹ = 1`. -/
@[simp] theorem counit_Kinv : CoalgebraStruct.counit (R := k) (Kinv q) = 1 :=
  counitAlgHom_Kinv q

/-- `S E = -E K⁻¹`. -/
@[simp] theorem antipode_E : HopfAlgebra.antipode k (E q) = -(E q * Kinv q) :=
  congrArg MulOpposite.unop (antipodeAlgHom_E q)

/-- `S F = -K F`. -/
@[simp] theorem antipode_F : HopfAlgebra.antipode k (F q) = -(K q * F q) :=
  congrArg MulOpposite.unop (antipodeAlgHom_F q)

/-- `S K = K⁻¹`. -/
@[simp] theorem antipode_K : HopfAlgebra.antipode k (K q) = Kinv q :=
  congrArg MulOpposite.unop (antipodeAlgHom_K q)

/-- `S K⁻¹ = K`. -/
@[simp] theorem antipode_Kinv : HopfAlgebra.antipode k (Kinv q) = K q :=
  congrArg MulOpposite.unop (antipodeAlgHom_Kinv q)

end QuantumSlTwo

end QuantumGroup
