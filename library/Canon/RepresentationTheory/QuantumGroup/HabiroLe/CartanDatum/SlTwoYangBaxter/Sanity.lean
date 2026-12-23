import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.SlTwoYangBaxter

noncomputable section

namespace SlTwoYangBaxterSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo Finsupp TensorProduct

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
def sl2 : _root_.CartanDatum Unit where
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
    simp [_root_.CartanDatum.pairing, sl2, unitForm_single]
  rw [SlTwoModule.param, h]
  norm_num

/-- `v = X` in `ℚ(v)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem val_param_sl2 : ((SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X := by
  rw [param_sl2]
  rfl

/-- The weighted `q`-binomial formula at `V_3`, `n = 2`, for `X = F ⊗ K⁻¹`, `Y = 1 ⊗ F`
(`Y X = v^{-2} X Y`, and `X`, `Y` do not commute): `c_2 (X + Y)² = Σ_{i+j=2} c_i c_j X^i Y^j`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem qbinomial_three_two :
    SlTwoRMatrix.thetaCoeff (SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ) 2 •
        (TensorProduct.map (SlTwoModule.rep ℚ sl2 3 (F ()))
            (SlTwoModule.rep ℚ sl2 3 (K (-(1 : Matrix Unit Unit ℤ) ()))) +
          TensorProduct.map (1 : Module.End (RatFunc ℚ) (Fin 3 → RatFunc ℚ))
            (SlTwoModule.rep ℚ sl2 3 (F ()))) ^ 2 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 2,
        (SlTwoRMatrix.thetaCoeff (SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ) p.1 *
            SlTwoRMatrix.thetaCoeff (SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ) p.2) •
          (TensorProduct.map (SlTwoModule.rep ℚ sl2 3 (F ()))
              (SlTwoModule.rep ℚ sl2 3 (K (-(1 : Matrix Unit Unit ℤ) ()))) ^ p.1 *
            TensorProduct.map (1 : Module.End (RatFunc ℚ) (Fin 3 → RatFunc ℚ))
              (SlTwoModule.rep ℚ sl2 3 (F ())) ^ p.2) :=
  SlTwoYangBaxter.thetaCoeff_smul_add_pow
    (A := Module.End (RatFunc ℚ) ((Fin 3 → RatFunc ℚ) ⊗[RatFunc ℚ] (Fin 3 → RatFunc ℚ))) _
    (SlTwoModule.param (k := ℚ) sl2).ne_zero (SlTwoRMatrix.param_pow_sub_inv_ne_zero sl2)
    (TensorProduct.map (SlTwoModule.rep ℚ sl2 3 (F ()))
      (SlTwoModule.rep ℚ sl2 3 (K (-(1 : Matrix Unit Unit ℤ) ()))))
    (TensorProduct.map (1 : Module.End (RatFunc ℚ) (Fin 3 → RatFunc ℚ))
      (SlTwoModule.rep ℚ sl2 3 (F ())))
    (SlTwoYangBaxter.comulF_parts_comm sl2 3) 2

/-- The first coefficient of the quasi-R-matrix: `c_1 = v - v⁻¹`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem thetaCoeff_one :
    SlTwoRMatrix.thetaCoeff (RatFunc.X : RatFunc ℚ) 1 = RatFunc.X - RatFunc.X⁻¹ := by
  have hd := SlTwoRMatrix.param_pow_sub_inv_ne_zero (k := ℚ) sl2 0
  rw [val_param_sl2, zero_add, pow_one] at hd
  rw [SlTwoYangBaxter.thetaCoeff_succ]
  simp only [SlTwoRMatrix.thetaCoeff, pow_zero, mul_one, zero_add, pow_one, one_mul]
  rw [pow_two, mul_div_assoc, div_self hd, mul_one]

/-- The `q`-Pascal rule of the coefficients at `s = t = 0`:
`c_1 c_1 = r_1 (c_0 c_1 + v^{-2} c_1 c_0)`, `r_1 = (v - v⁻¹)² v / (v² - v⁻²)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem thetaCoeff_pascal_zero :
    SlTwoRMatrix.thetaCoeff (SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ) 1 *
        SlTwoRMatrix.thetaCoeff (SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ) 1 =
      ((SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ) -
          (SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ)⁻¹) ^ 2 *
          (SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ) ^ (0 + 0 + 1) /
          ((SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ) ^ (0 + 0 + 1 + 1) -
            ((SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ) ^ (0 + 0 + 1 + 1))⁻¹) *
        (SlTwoRMatrix.thetaCoeff (SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ) 0 *
            SlTwoRMatrix.thetaCoeff (SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ) (0 + 1) +
          (((SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ) ^ 2)⁻¹) ^ (0 + 1) *
            (SlTwoRMatrix.thetaCoeff (SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ) (0 + 1) *
              SlTwoRMatrix.thetaCoeff (SlTwoModule.param (k := ℚ) sl2 : RatFunc ℚ) 0)) :=
  SlTwoYangBaxter.thetaCoeff_pascal _ (SlTwoModule.param (k := ℚ) sl2).ne_zero
    (SlTwoRMatrix.param_pow_sub_inv_ne_zero sl2) 0 0

end SlTwoYangBaxterSanity
