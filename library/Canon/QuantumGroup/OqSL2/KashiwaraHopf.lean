/-
The quantum group of `sl₂` with the coproduct of Kashiwara's papers on crystal bases.
-/
import Canon.QuantumGroup.QuantumSlTwo.Hopf

/-!
# Kashiwara's coproduct on the quantum group of `sl₂`

The algebra `QuantumGroup.QuantumSlTwo q` carries, next to the Hopf algebra structure
`QuantumGroup.QuantumSlTwo.instHopfAlgebra`, the one of Kashiwara's papers on crystal bases, in
which

`Δ E = E ⊗ K⁻¹ + 1 ⊗ E`, `Δ F = F ⊗ 1 + K ⊗ F`, `Δ K = K ⊗ K`.

The coproduct and the antipode are first built as algebra maps on the generators, the antipode into
the opposite algebra; the counit is the one of `QuantumGroup.QuantumSlTwo.instHopfAlgebra`.

## Main definitions

* `ComparisonTheorems.KashiwaraBasis.hopfAlgebra q`: Kashiwara's Hopf algebra structure on
  `QuantumGroup.QuantumSlTwo q`.
-/

noncomputable section

open QuantumGroup QuantumSlTwo

open scoped TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

universe u

variable {k : Type u} [Field k] (q : kˣ)

/-- `F K⁻¹ = q⁻² K⁻¹ F`. -/
theorem F_mul_Kinv : F q * Kinv q = (q : k) ^ (-2 : ℤ) • (Kinv q * F q) := by
  have h := congrArg (Kinv q * ·) (K_mul_F_mul_Kinv q)
  simpa only [← mul_assoc, Kinv_mul_K, one_mul, mul_smul_comm] using h

/-- The images of `E` and `F` under Kashiwara's coproduct satisfy the commutator relation. -/
theorem comul_commutator :
    ((E q ⊗ₜ[k] Kinv q + 1 ⊗ₜ[k] E q) * (F q ⊗ₜ[k] 1 + K q ⊗ₜ[k] F q) -
      (F q ⊗ₜ[k] 1 + K q ⊗ₜ[k] F q) * (E q ⊗ₜ[k] Kinv q + 1 ⊗ₜ[k] E q) :
      QuantumSlTwo q ⊗[k] QuantumSlTwo q) =
      ((q : k) - (q : k)⁻¹)⁻¹ • (K q ⊗ₜ[k] K q - Kinv q ⊗ₜ[k] Kinv q) := by
  have hEF : E q * F q = F q * E q + ((q : k) - (q : k)⁻¹)⁻¹ • (K q - Kinv q) := by
    rw [← E_mul_F_sub_F_mul_E]; abel
  simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_add, one_mul, mul_one, F_mul_Kinv,
    K_mul_E, hEF, TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_sub,
    TensorProduct.sub_tmul, smul_sub, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    smul_smul, zpow_neg_two_mul_sq, one_smul]
  abel

/-- Kashiwara's coproduct of the quantum group of `sl₂`, as an algebra map:
`Δ E = E ⊗ K⁻¹ + 1 ⊗ E`, `Δ F = F ⊗ 1 + K ⊗ F`, `Δ K = K ⊗ K`, `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`. -/
def comulHom : QuantumSlTwo q →ₐ[k] QuantumSlTwo q ⊗[k] QuantumSlTwo q :=
  lift q (E q ⊗ₜ Kinv q + 1 ⊗ₜ E q) (F q ⊗ₜ 1 + K q ⊗ₜ F q) (K q ⊗ₜ K q) (Kinv q ⊗ₜ Kinv q)
    (by simp [K_mul_Kinv, Algebra.TensorProduct.one_def])
    (by simp [Kinv_mul_K, Algebra.TensorProduct.one_def])
    (by simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_add, one_mul, mul_one,
      K_mul_Kinv, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul, K_mul_E_mul_Kinv])
    (by simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_add, mul_one, K_mul_Kinv,
      smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul, K_mul_F_mul_Kinv,
      mul_assoc (K q) (K q)])
    (comul_commutator q)

/-- The images of `E` and `F` under the antipode satisfy the commutator relation in the opposite
algebra. -/
theorem antipode_commutator :
    Kinv q * F q * (E q * K q) - E q * K q * (Kinv q * F q) =
      ((q : k) - (q : k)⁻¹)⁻¹ • (Kinv q - K q) := by
  have h : K q * (F q * E q) = F q * E q * K q := by
    rw [← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc, K_mul_E, mul_smul_comm, smul_smul,
      zpow_neg_two_mul_sq, one_smul, mul_assoc]
  have h1 : Kinv q * F q * (E q * K q) = F q * E q := by
    rw [mul_assoc, ← mul_assoc (F q), ← h, ← mul_assoc, Kinv_mul_K, one_mul]
  have h2 : E q * K q * (Kinv q * F q) = E q * F q := by
    rw [mul_assoc, ← mul_assoc (K q), K_mul_Kinv, one_mul]
  rw [h1, h2, ← neg_sub, E_mul_F_sub_F_mul_E, ← smul_neg, neg_sub]

/-- The antipode for Kashiwara's coproduct, as an algebra map to the opposite algebra:
`S E = -E K`, `S F = -K⁻¹ F`, `S K = K⁻¹`, `S K⁻¹ = K`. -/
def antipodeHom : QuantumSlTwo q →ₐ[k] (QuantumSlTwo q)ᵐᵒᵖ :=
  lift q (MulOpposite.op (-(E q * K q))) (MulOpposite.op (-(Kinv q * F q)))
    (MulOpposite.op (Kinv q)) (MulOpposite.op (K q))
    (by simp only [← MulOpposite.op_mul, K_mul_Kinv, MulOpposite.op_one])
    (by simp only [← MulOpposite.op_mul, Kinv_mul_K, MulOpposite.op_one])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul, neg_mul,
        mul_assoc (E q), K_mul_Kinv, mul_one, mul_neg, K_mul_E, smul_neg])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul, neg_mul, mul_neg,
        ← mul_assoc, ← mul_assoc, K_mul_Kinv, one_mul, F_mul_Kinv, smul_neg])
    (by
      simp only [← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_smul, mul_neg,
        neg_mul, neg_neg]
      rw [antipode_commutator])

/-- `Δ E = E ⊗ K⁻¹ + 1 ⊗ E`. -/
@[simp] theorem comulHom_E : comulHom q (E q) = E q ⊗ₜ Kinv q + 1 ⊗ₜ E q := lift_E ..

/-- `Δ F = F ⊗ 1 + K ⊗ F`. -/
@[simp] theorem comulHom_F : comulHom q (F q) = F q ⊗ₜ 1 + K q ⊗ₜ F q := lift_F ..

/-- `Δ K = K ⊗ K`. -/
@[simp] theorem comulHom_K : comulHom q (K q) = K q ⊗ₜ K q := lift_K ..

/-- `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`. -/
@[simp] theorem comulHom_Kinv : comulHom q (Kinv q) = Kinv q ⊗ₜ Kinv q := lift_Kinv ..

/-- `S E = -E K`. -/
@[simp] theorem antipodeHom_E :
    antipodeHom q (E q) = MulOpposite.op (-(E q * K q)) := lift_E ..

/-- `S F = -K⁻¹ F`. -/
@[simp] theorem antipodeHom_F :
    antipodeHom q (F q) = MulOpposite.op (-(Kinv q * F q)) := lift_F ..

/-- `S K = K⁻¹`. -/
@[simp] theorem antipodeHom_K :
    antipodeHom q (K q) = MulOpposite.op (Kinv q) := lift_K ..

/-- `S K⁻¹ = K`. -/
@[simp] theorem antipodeHom_Kinv :
    antipodeHom q (Kinv q) = MulOpposite.op (K q) := lift_Kinv ..

/-- Kashiwara's coproduct is coassociative. -/
theorem comulHom_coassoc :
    (Algebra.TensorProduct.assoc k k k (QuantumSlTwo q) (QuantumSlTwo q)
        (QuantumSlTwo q)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulHom q) (.id k (QuantumSlTwo q))).comp
        (comulHom q)) =
      (Algebra.TensorProduct.map (.id k (QuantumSlTwo q)) (comulHom q)).comp
        (comulHom q) := by
  apply algHom_ext <;>
    simp [TensorProduct.tmul_add, TensorProduct.add_tmul, Algebra.TensorProduct.one_def, add_assoc]

/-- The counit is a left unit for Kashiwara's coproduct. -/
theorem counit_rTensor_comulHom :
    (Algebra.TensorProduct.map (counitAlgHom q) (.id k (QuantumSlTwo q))).comp (comulHom q) =
      (Algebra.TensorProduct.lid k (QuantumSlTwo q)).symm := by
  apply algHom_ext <;> simp

/-- The counit is a right unit for Kashiwara's coproduct. -/
theorem counit_lTensor_comulHom :
    (Algebra.TensorProduct.map (.id k (QuantumSlTwo q)) (counitAlgHom q)).comp (comulHom q) =
      (Algebra.TensorProduct.rid k k (QuantumSlTwo q)).symm := by
  apply algHom_ext <;> simp

/-- The identity `∑ S(a₁) a₂ = ε(a)` for Kashiwara's coproduct. -/
theorem antipodeHom_left (a : QuantumSlTwo q) :
    LinearMap.mul' k (QuantumSlTwo q)
        ((Hopf.antiHomLinear (antipodeHom q)).rTensor _ (comulHom q a)) =
      algebraMap k (QuantumSlTwo q) (counitAlgHom q a) := by
  obtain ⟨x, rfl⟩ := mk_surjective q a
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Hopf.antipode_left_algebraMap _ _ _ r
  | grade1 i =>
    have hi : ∀ g ∈ [E q, F q, K q, Kinv q], LinearMap.mul' k (QuantumSlTwo q)
        ((Hopf.antiHomLinear (antipodeHom q)).rTensor _ (comulHom q g)) =
        algebraMap k (QuantumSlTwo q) (counitAlgHom q g) := by
      simp [mul_assoc, Kinv_mul_K, K_mul_Kinv]
    refine hi _ ?_
    fin_cases i <;> simp [E, F, K, Kinv]
  | mul a b ha hb =>
    rw [map_mul]
    exact Hopf.antipode_left_mul _ _ _ ha hb
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The identity `∑ a₁ S(a₂) = ε(a)` for Kashiwara's coproduct. -/
theorem antipodeHom_right (a : QuantumSlTwo q) :
    LinearMap.mul' k (QuantumSlTwo q)
        ((Hopf.antiHomLinear (antipodeHom q)).lTensor _ (comulHom q a)) =
      algebraMap k (QuantumSlTwo q) (counitAlgHom q a) := by
  obtain ⟨x, rfl⟩ := mk_surjective q a
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Hopf.antipode_right_algebraMap _ _ _ r
  | grade1 i =>
    have hi : ∀ g ∈ [E q, F q, K q, Kinv q], LinearMap.mul' k (QuantumSlTwo q)
        ((Hopf.antiHomLinear (antipodeHom q)).lTensor _ (comulHom q g)) =
        algebraMap k (QuantumSlTwo q) (counitAlgHom q g) := by
      simp [← mul_assoc, Kinv_mul_K, K_mul_Kinv]
    refine hi _ ?_
    fin_cases i <;> simp [E, F, K, Kinv]
  | mul a b ha hb =>
    rw [map_mul]
    exact Hopf.antipode_right_mul _ _ _ ha hb
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Kashiwara's Hopf algebra structure on the quantum group of `sl₂`. The coproduct `Δ`, the counit
`ε` and the antipode `S` are given on the generators by

* `Δ E = E ⊗ K⁻¹ + 1 ⊗ E`, `ε E = 0`, `S E = -E K`;
* `Δ F = F ⊗ 1 + K ⊗ F`, `ε F = 0`, `S F = -K⁻¹ F`;
* `Δ K = K ⊗ K`, `ε K = 1`, `S K = K⁻¹`;

`Δ` and `ε` are algebra maps and `S` reverses products. -/
@[reducible]
def hopfAlgebra : HopfAlgebra k (QuantumSlTwo q) :=
  { Bialgebra.ofAlgHom (comulHom q) (counitAlgHom q) (comulHom_coassoc q)
      (counit_rTensor_comulHom q) (counit_lTensor_comulHom q) with
    antipode := Hopf.antiHomLinear (antipodeHom q)
    mul_antipode_rTensor_comul := LinearMap.ext (antipodeHom_left q)
    mul_antipode_lTensor_comul := LinearMap.ext (antipodeHom_right q) }

end ComparisonTheorems.KashiwaraBasis
