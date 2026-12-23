import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.SlTwoRMatrix

noncomputable section

namespace SlTwoRMatrixSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo Finsupp TensorProduct

attribute [local instance 2000] Semiring.toNatAlgebra Ring.toIntAlgebra

/-- The form `(a, b) ↦ c · a · b` on `ℤ[Unit]`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def unitForm (c : ℤ) : LinearMap.BilinForm ℤ (Unit →₀ ℤ) :=
  linearCombination ℤ fun _ => linearCombination ℤ fun _ => c

/-- The form on basis vectors.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem unitForm_single (c a b : ℤ) :
    unitForm c (single () a) (single () b) = a * b * c := by
  simp only [unitForm, linearCombination_single, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The Cartan datum of `sl₂` on one vertex, `i · i = 2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def sl2 : CartanDatum Unit where
  finite := inferInstance
  form := unitForm 2
  isSymm := by
    refine LinearMap.BilinForm.isSymm_def.2 fun x y => ?_
    have h : LinearMap.flip (unitForm 2) = unitForm 2 := by
      refine lhom_ext fun i a => lhom_ext fun j b => ?_
      rw [LinearMap.flip_apply, Subsingleton.elim i (), Subsingleton.elim j (), unitForm_single,
        unitForm_single]
      ring
    simpa only [LinearMap.flip_apply] using LinearMap.congr_fun₂ h y x
  exists_form_single_self i := ⟨1, one_pos, by rw [Subsingleton.elim i (), unitForm_single]; ring⟩
  exists_d i j h := (h (Subsingleton.elim i j)).elim

/-- The parameter of `sl₂` is `v`: the parameter `SlTwoModule.param sl2` equals `ratParam ℚ`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem param_sl2 : (SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) = ratParam ℚ := by
  have h : (Matrix.of sl2.pairing) () () = 2 := by
    simp [CartanDatum.pairing, sl2, unitForm_single]
  rw [SlTwoModule.param, h]
  norm_num

/-- At `N = 2` the braiding `Ř_2 = P D_2 Θ_2` is the operator `SlTwoBraiding.rLin`:
`e₀₀ ↦ w e₀₀`, `e₀₁ ↦ (w - w⁻¹) e₀₁ + e₁₀`, `e₁₀ ↦ e₀₁`, `e₁₁ ↦ w e₁₁`, for every rank-one
datum. It pins `c_1 = w - w⁻¹`, the exponents `cartanExp 2` and the order `P ∘ D ∘ Θ`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem braiding_two (D : CartanDatum Unit) :
    SlTwoRMatrix.braiding ℚ D 2 = SlTwoBraiding.rLin (SlTwoModule.param D) := by
  have hx := SlTwoModule.param_sub_inv_ne_zero (k := ℚ) D
  have hw : ((SlTwoModule.param (k := ℚ) D : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 :=
    (SlTwoModule.param (k := ℚ) D).ne_zero
  simp only [Units.val_inv_eq_inv_val] at hx
  obtain ⟨h00, h01, h10, h11⟩ := SlTwoBraiding.rLin_single (k := ℚ) (SlTwoModule.param D)
  obtain ⟨e0, e1⟩ := SlTwoBraiding.rep_E_single (k := ℚ) D ()
  obtain ⟨f0, f1⟩ := SlTwoBraiding.rep_F_single (k := ℚ) D ()
  have c1 : SlTwoRMatrix.thetaCoeff ((SlTwoModule.param (k := ℚ) D : (RatFunc ℚ)ˣ) : RatFunc ℚ) 1
      = (SlTwoModule.param (k := ℚ) D : RatFunc ℚ) -
        (SlTwoModule.param (k := ℚ) D : RatFunc ℚ)⁻¹ := by
    rw [SlTwoRMatrix.thetaCoeff, SlTwoRMatrix.thetaCoeff]
    simp only [zero_add, pow_one, pow_zero, one_mul, mul_one]
    rw [pow_two, mul_div_assoc, div_self hx, mul_one]
  have c0 : SlTwoRMatrix.thetaCoeff
      ((SlTwoModule.param (k := ℚ) D : (RatFunc ℚ)ˣ) : RatFunc ℚ) 0 = 1 := rfl
  have x00 : SlTwoRMatrix.cartanExp 2 0 0 = 1 := by decide
  have x01 : SlTwoRMatrix.cartanExp 2 0 1 = 0 := by decide
  have x10 : SlTwoRMatrix.cartanExp 2 1 0 = 0 := by decide
  have x11 : SlTwoRMatrix.cartanExp 2 1 1 = 1 := by decide
  refine ((Pi.basisFun (RatFunc ℚ) (Fin 2)).tensorProduct
    (Pi.basisFun (RatFunc ℚ) (Fin 2))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [SlTwoBraiding.basis_tensor_apply]
  fin_cases a <;> fin_cases b <;>
    simp only [SlTwoRMatrix.braiding, SlTwoRMatrix.theta, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Module.End.mul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, TensorProduct.map_tmul, pow_zero, pow_one, Module.End.one_apply,
      e0, e1, f0, f1, tmul_zero, zero_tmul, smul_zero, add_zero, c0, c1, map_add, map_smul,
      SlTwoRMatrix.cartanPart_single, x00, x01, x10, x11, zpow_zero, zpow_one, Units.val_one,
      one_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul, h00, h01, h10, h11,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Units.val_inv_eq_inv_val]
  abel

/-- The coefficient `c_2 = w (w - w⁻¹)² / (w + w⁻¹)` at `w = v` (`c_n = w^{n(n-1)/2} {1}^n/[n]!`;
the reading without `w^{n(n-1)/2}` gives `(v - v⁻¹)²/(v + v⁻¹)`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem thetaCoeff_two :
    SlTwoRMatrix.thetaCoeff (RatFunc.X : RatFunc ℚ) 2 * (RatFunc.X + RatFunc.X⁻¹) =
      RatFunc.X * (RatFunc.X - RatFunc.X⁻¹) ^ 2 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hs := SlTwoRMatrix.param_pow_sub_inv_ne_zero (k := ℚ) sl2 0
  have hs2 := SlTwoRMatrix.param_pow_sub_inv_ne_zero (k := ℚ) sl2 1
  rw [param_sl2] at hs hs2
  simp only [ratParam, Units.val_mk0, zero_add, pow_one] at hs hs2
  have hfac : (RatFunc.X : RatFunc ℚ) ^ 2 - (RatFunc.X ^ 2)⁻¹ =
      (RatFunc.X - RatFunc.X⁻¹) * (RatFunc.X + RatFunc.X⁻¹) := by
    field_simp
    ring
  have hp : (RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹ ≠ 0 := by
    intro h
    apply hs2
    rw [hfac, h, mul_zero]
  have e1 : SlTwoRMatrix.thetaCoeff (RatFunc.X : RatFunc ℚ) 1 = RatFunc.X - RatFunc.X⁻¹ := by
    rw [SlTwoRMatrix.thetaCoeff, SlTwoRMatrix.thetaCoeff]
    simp only [zero_add, pow_one, pow_zero, one_mul, mul_one]
    rw [pow_two, mul_div_assoc, div_self hs, mul_one]
  have e2 : SlTwoRMatrix.thetaCoeff (RatFunc.X : RatFunc ℚ) 2 =
      SlTwoRMatrix.thetaCoeff (RatFunc.X : RatFunc ℚ) 1 * (RatFunc.X - RatFunc.X⁻¹) ^ 2 *
        RatFunc.X ^ 1 / (RatFunc.X ^ 2 - (RatFunc.X ^ 2)⁻¹) := rfl
  rw [e2, e1, hfac, pow_one]
  generalize (RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹ = s at hs ⊢
  generalize (RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹ = p at hp ⊢
  field_simp

/-- `E e_0 = 0` on `V_3` at `sl₂` (`e_0` is the highest weight vector).

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_E_zero_three : SlTwoModule.rep ℚ sl2 3 (E ()) (Pi.single 0 1) = 0 := by
  ext i
  rw [SlTwoRMatrix.rep_single_apply, SlTwoModule.matRep_E]
  simp [SlTwoModule.eMat]

/-- `Ř_3 (e_0 ⊗ e_0) = v⁴ e_0 ⊗ e_0` at `sl₂`: on the highest weight vector `Θ_3` is the
identity and the Cartan part is `w^{(λ_0² + (N-1)²)/2} = w^4` (the reading `w^{λ_0²/2}` without
the unit gives `v²`; the flip alone gives `1`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem braiding_three_highest :
    SlTwoRMatrix.braiding ℚ sl2 3 (Pi.single 0 1 ⊗ₜ Pi.single 0 1) =
      ((RatFunc.X : RatFunc ℚ) ^ 4) • (Pi.single 0 1 ⊗ₜ Pi.single 0 1) := by
  have x00 : SlTwoRMatrix.cartanExp 3 0 0 = 4 := by decide
  simp only [SlTwoRMatrix.braiding, SlTwoRMatrix.theta, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, TensorProduct.map_tmul, pow_zero, Module.End.one_apply, pow_succ,
    rep_E_zero_three, map_zero, tmul_zero, smul_zero, add_zero,
    SlTwoRMatrix.cartanPart_single, x00, map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    param_sl2]
  simp [ratParam, SlTwoRMatrix.thetaCoeff, pow_succ]

/-- `Ř_3` is invertible at `sl₂` (the main theorem at a closed instance).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem braiding_three_isUnit : IsUnit (SlTwoRMatrix.braiding ℚ sl2 3) :=
  SlTwoRMatrix.isUnit_braiding sl2 (by norm_num)

/-- The automorphism `Ř_2⁻¹` at `sl₂` sends `e_0 ⊗ e_1` to `e_1 ⊗ e_0` (the reading `Ř⁻¹ = Ř`
gives `(v - v⁻¹) e_0 ⊗ e_1 + e_1 ⊗ e_0`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem braidingEquiv_two_symm :
    (SlTwoRMatrix.braidingEquiv ℚ sl2 two_pos).symm (Pi.single 0 1 ⊗ₜ Pi.single 1 1) =
      Pi.single 1 1 ⊗ₜ Pi.single 0 1 := by
  obtain ⟨-, -, h10, -⟩ := SlTwoBraiding.rLin_single (k := ℚ) (SlTwoModule.param sl2)
  rw [LinearEquiv.symm_apply_eq]
  show _ = SlTwoRMatrix.braiding ℚ sl2 2 (Pi.single 1 1 ⊗ₜ Pi.single 0 1)
  rw [braiding_two, h10]

/-- `Θ_3 Δ(E) = (E ⊗ 1 + K⁻¹ ⊗ E) Θ_3` on `V_3 ⊗ V_3` at `sl₂` (a closed instance).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem theta_three_E :
    SlTwoRMatrix.theta ((SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) 3
        (SlTwoModule.rep ℚ sl2 3 (E ())) (SlTwoModule.rep ℚ sl2 3 (F ())) *
        (TensorProduct.map (SlTwoModule.rep ℚ sl2 3 (E ())) 1 +
          TensorProduct.map (SlTwoModule.rep ℚ sl2 3 (K ((1 : Matrix Unit Unit ℤ) ())))
            (SlTwoModule.rep ℚ sl2 3 (E ()))) =
      (TensorProduct.map (SlTwoModule.rep ℚ sl2 3 (E ())) 1 +
          TensorProduct.map (SlTwoModule.rep ℚ sl2 3 (K (-(1 : Matrix Unit Unit ℤ) ())))
            (SlTwoModule.rep ℚ sl2 3 (E ()))) *
        SlTwoRMatrix.theta ((SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) 3
          (SlTwoModule.rep ℚ sl2 3 (E ())) (SlTwoModule.rep ℚ sl2 3 (F ())) :=
  SlTwoRMatrix.theta_mul_E _ (SlTwoModule.param (k := ℚ) sl2).ne_zero
    (SlTwoRMatrix.param_pow_sub_inv_ne_zero sl2) 3 _ _ _ _ (SlTwoRMatrix.rep_Kp_mul_F sl2 3)
    (SlTwoRMatrix.rep_Km_mul_F sl2 3) (SlTwoRMatrix.rep_E_F_comm sl2 3)
    (SlTwoRMatrix.rep_E_pow sl2 3)

/-- `Θ_3 Δ(F) = (F ⊗ K + 1 ⊗ F) Θ_3` on `V_3 ⊗ V_3` at `sl₂` (a closed instance).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem theta_three_F :
    SlTwoRMatrix.theta ((SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) 3
        (SlTwoModule.rep ℚ sl2 3 (E ())) (SlTwoModule.rep ℚ sl2 3 (F ())) *
        (TensorProduct.map (SlTwoModule.rep ℚ sl2 3 (F ()))
            (SlTwoModule.rep ℚ sl2 3 (K (-(1 : Matrix Unit Unit ℤ) ()))) +
          TensorProduct.map 1 (SlTwoModule.rep ℚ sl2 3 (F ()))) =
      (TensorProduct.map (SlTwoModule.rep ℚ sl2 3 (F ()))
            (SlTwoModule.rep ℚ sl2 3 (K ((1 : Matrix Unit Unit ℤ) ()))) +
          TensorProduct.map 1 (SlTwoModule.rep ℚ sl2 3 (F ()))) *
        SlTwoRMatrix.theta ((SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) 3
          (SlTwoModule.rep ℚ sl2 3 (E ())) (SlTwoModule.rep ℚ sl2 3 (F ())) :=
  SlTwoRMatrix.theta_mul_F _ (SlTwoModule.param (k := ℚ) sl2).ne_zero
    (SlTwoRMatrix.param_pow_sub_inv_ne_zero sl2) 3 _ _ _ _ (SlTwoRMatrix.rep_Kp_mul_E sl2 3)
    (SlTwoRMatrix.rep_Km_mul_E sl2 3) (SlTwoRMatrix.rep_E_F_comm sl2 3)
    (SlTwoRMatrix.rep_F_pow sl2 3)

end SlTwoRMatrixSanity
