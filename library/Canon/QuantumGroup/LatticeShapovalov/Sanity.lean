/-
Tests for the q-Shapovalov form on Lusztig's integral form of an integrable module.
-/
import Canon.QuantumGroup.LatticeShapovalov
import Canon.Lemmas.QuantumGroup.LatticeShapovalov
import Canon.Lemmas.QuantumGroup.RatFuncInv
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.Crystal.WeightLatticeSl2
import Canon.Lemmas.Crystal.LusztigString

/-!
# Tests for `IntegrableModule.latticeShapovalov`

Throughout, `W` is a weight lattice, `λ` a dominant weight, `v_λ` the highest weight vector of
`V(λ)`, `V_λ^ℤ = IntegrableModule.lusztigLattice W λ _` the lattice generated from `v_λ` by the
divided powers over `ℤ[q, q⁻¹]`, and `⟨ , ⟩ = IntegrableModule.latticeShapovalov W λ _` the
q-Shapovalov form on `V_λ^ℤ`.

* `⟨v_λ, v_λ⟩ = 1`, and the form is the q-Shapovalov form of `V(λ)` on the vectors of the
  lattice.
* It is additive in each variable, antilinear in the first variable for `q ↦ q⁻¹` and linear in
  the second over `ℤ[q, q⁻¹]`: `⟨q v_λ, v_λ⟩ = q⁻¹` and `⟨v_λ, q v_λ⟩ = q`.  So it is neither
  symmetric nor bilinear, and it is not the zero form.
* `⟨F_i x, y⟩ = ⟨x, q_i⁻¹ K_i E_i y⟩`, `⟨E_i x, y⟩ = ⟨x, q_i⁻¹ K_i⁻¹ F_i y⟩` and
  `⟨q ^ h x, y⟩ = ⟨x, q ^ (-h) y⟩` for `x`, `y` in the lattice, which is stable under these
  elements.
* Its values are Laurent polynomials in `q` with integer coefficients.
* `⟨F_i v_λ, F_i v_λ⟩ = 1 + q_i² + ⋯ + q_i^(2 (⟨h_i, λ⟩ - 1))` and `⟨v_λ, F_i v_λ⟩ = 0`; for
  `𝔰𝔩₂` and the weight `2`, `⟨F v_λ, F v_λ⟩ = 1 + q²` and `⟨F^(2) v_λ, F^(2) v_λ⟩ = 1`.
* It is nondegenerate on the lattice, on both sides.
-/

namespace QuantumGroup.LatticeShapovalovSanity

variable {I : Type*} {C : CartanDatum I} {L : Type*} [AddCommGroup L] (W : WeightLattice C L)
  (lam : L) (hlam : W.IsDominant lam)

/-! ### The normalisation and the form of `V(λ)` -/

/-- `⟨v_λ, v_λ⟩ = 1`. -/
theorem latticeShapovalov_vector :
    IntegrableModule.latticeShapovalov W lam hlam
        ⟨IntegrableModule.vector W lam hlam,
          IntegrableModule.vector_mem_lusztigLattice W lam hlam⟩
        ⟨IntegrableModule.vector W lam hlam,
          IntegrableModule.vector_mem_lusztigLattice W lam hlam⟩ = 1 :=
  IntegrableModule.RootForm.shapovalov_vector C (IntegrableModule.labels W lam)

/-- The form on `V_λ^ℤ` is the q-Shapovalov form of `V(λ)` on the vectors of the lattice. -/
theorem latticeShapovalov_eq_shapovalov (x y : IntegrableModule.lusztigLattice W lam hlam) :
    IntegrableModule.latticeShapovalov W lam hlam x y =
      IntegrableModule.shapovalov W lam hlam (x : IntegrableModule W lam hlam)
        (y : IntegrableModule W lam hlam) :=
  rfl

/-- The form is not the zero form. -/
theorem latticeShapovalov_ne_zero : IntegrableModule.latticeShapovalov W lam hlam ≠ 0 := by
  intro h
  have h1 := latticeShapovalov_vector W lam hlam
  rw [h] at h1
  exact zero_ne_one h1

/-! ### Additivity and sesquilinearity over `ℤ[q, q⁻¹]` -/

/-- The form is additive in the first variable. -/
theorem latticeShapovalov_add_left (x x' y : IntegrableModule.lusztigLattice W lam hlam) :
    IntegrableModule.latticeShapovalov W lam hlam (x + x') y =
      IntegrableModule.latticeShapovalov W lam hlam x y +
        IntegrableModule.latticeShapovalov W lam hlam x' y :=
  IntegrableModule.latticeShapovalov_add_left W lam hlam x x' y

/-- The form is additive in the second variable. -/
theorem latticeShapovalov_add_right (x y y' : IntegrableModule.lusztigLattice W lam hlam) :
    IntegrableModule.latticeShapovalov W lam hlam x (y + y') =
      IntegrableModule.latticeShapovalov W lam hlam x y +
        IntegrableModule.latticeShapovalov W lam hlam x y' :=
  IntegrableModule.latticeShapovalov_add_right W lam hlam x y y'

/-- The form is antilinear in the first variable: `⟨a x, y⟩ = bar a * ⟨x, y⟩` for `a` in
`ℤ[q, q⁻¹]`, with `bar` the involution `q ↦ q⁻¹`. -/
theorem latticeShapovalov_smul_left (a : laurentSubalgebra ℤ ℚ)
    (x y : IntegrableModule.lusztigLattice W lam hlam) :
    IntegrableModule.latticeShapovalov W lam hlam (a • x) y =
      ratFuncBar (a : RatFunc ℚ) * IntegrableModule.latticeShapovalov W lam hlam x y :=
  IntegrableModule.latticeShapovalov_smul_left W lam hlam a x y

/-- The form is linear in the second variable: `⟨x, a y⟩ = a * ⟨x, y⟩` for `a` in
`ℤ[q, q⁻¹]`. -/
theorem latticeShapovalov_smul_right (a : laurentSubalgebra ℤ ℚ)
    (x y : IntegrableModule.lusztigLattice W lam hlam) :
    IntegrableModule.latticeShapovalov W lam hlam x (a • y) =
      (a : RatFunc ℚ) * IntegrableModule.latticeShapovalov W lam hlam x y :=
  IntegrableModule.latticeShapovalov_smul_right W lam hlam a x y

/-- `⟨q v_λ, v_λ⟩ = q⁻¹` and `⟨v_λ, q v_λ⟩ = q`. -/
theorem latticeShapovalov_X_smul_vector :
    IntegrableModule.latticeShapovalov W lam hlam
        ((⟨RatFunc.X, X_mem_laurentSubalgebra ℤ⟩ : laurentSubalgebra ℤ ℚ) •
          ⟨IntegrableModule.vector W lam hlam,
            IntegrableModule.vector_mem_lusztigLattice W lam hlam⟩)
        ⟨IntegrableModule.vector W lam hlam,
          IntegrableModule.vector_mem_lusztigLattice W lam hlam⟩ = (RatFunc.X : RatFunc ℚ)⁻¹ ∧
      IntegrableModule.latticeShapovalov W lam hlam
        ⟨IntegrableModule.vector W lam hlam,
          IntegrableModule.vector_mem_lusztigLattice W lam hlam⟩
        ((⟨RatFunc.X, X_mem_laurentSubalgebra ℤ⟩ : laurentSubalgebra ℤ ℚ) •
          ⟨IntegrableModule.vector W lam hlam,
            IntegrableModule.vector_mem_lusztigLattice W lam hlam⟩) = RatFunc.X := by
  constructor
  · rw [IntegrableModule.latticeShapovalov_smul_left, latticeShapovalov_vector, mul_one,
      ratFuncBar_X]
  · rw [IntegrableModule.latticeShapovalov_smul_right, latticeShapovalov_vector, mul_one]

/-- The form is not symmetric: `⟨q v_λ, v_λ⟩ ≠ ⟨v_λ, q v_λ⟩`. -/
theorem latticeShapovalov_X_smul_vector_ne_flip :
    IntegrableModule.latticeShapovalov W lam hlam
        ((⟨RatFunc.X, X_mem_laurentSubalgebra ℤ⟩ : laurentSubalgebra ℤ ℚ) •
          ⟨IntegrableModule.vector W lam hlam,
            IntegrableModule.vector_mem_lusztigLattice W lam hlam⟩)
        ⟨IntegrableModule.vector W lam hlam,
          IntegrableModule.vector_mem_lusztigLattice W lam hlam⟩ ≠
      IntegrableModule.latticeShapovalov W lam hlam
        ⟨IntegrableModule.vector W lam hlam,
          IntegrableModule.vector_mem_lusztigLattice W lam hlam⟩
        ((⟨RatFunc.X, X_mem_laurentSubalgebra ℤ⟩ : laurentSubalgebra ℤ ℚ) •
          ⟨IntegrableModule.vector W lam hlam,
            IntegrableModule.vector_mem_lusztigLattice W lam hlam⟩) := by
  rw [(latticeShapovalov_X_smul_vector W lam hlam).1,
    (latticeShapovalov_X_smul_vector W lam hlam).2]
  intro h
  have h2 : (RatFunc.X : RatFunc ℚ) ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 1 [← h]
    exact inv_mul_cancel₀ RatFunc.X_ne_zero
  exact ratFunc_X_pow_ne_one two_ne_zero h2

/-! ### Integrality -/

/-- The values of the form on `V_λ^ℤ` are Laurent polynomials in `q` with integer
coefficients. -/
theorem latticeShapovalov_mem_laurentSubalgebra
    (x y : IntegrableModule.lusztigLattice W lam hlam) :
    IntegrableModule.latticeShapovalov W lam hlam x y ∈ laurentSubalgebra ℤ ℚ :=
  IntegrableModule.latticeShapovalov_mem_laurentSubalgebra W lam hlam x y

/-! ### The adjoints of the generators -/

/-- `⟨F_i x, y⟩ = ⟨x, τ(F_i) y⟩` for `x`, `y` in `V_λ^ℤ`, with `τ(F_i) = q_i⁻¹ K_i E_i` and
`K_i = q ^ (d_i h_i)`; the lattice is stable under `F_i` and under `τ(F_i)`. -/
theorem latticeShapovalov_F_smul (i : I) (x y : IntegrableModule.lusztigLattice W lam hlam) :
    IntegrableModule.latticeShapovalov W lam hlam
        ⟨Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i • (x : IntegrableModule W lam hlam),
          IntegrableModule.smul_mem_lusztigLattice W lam hlam
            (IntegrableModule.F_mem_dividedPowerForm W i) x.2⟩ y =
      IntegrableModule.latticeShapovalov W lam hlam x
        ⟨(((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
            (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (W.torusDatum.root i) *
              Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i)) •
            (y : IntegrableModule W lam hlam),
          IntegrableModule.tau_F_smul_mem_lusztigLattice W lam hlam i y.2⟩ :=
  IntegrableModule.shapovalov_uq_F_smul W lam hlam i x y

/-- `⟨E_i x, y⟩ = ⟨x, τ(E_i) y⟩` for `x`, `y` in `V_λ^ℤ`, with `τ(E_i) = q_i⁻¹ K_i⁻¹ F_i`; the
lattice is stable under `E_i` and under `τ(E_i)`. -/
theorem latticeShapovalov_E_smul (i : I) (x y : IntegrableModule.lusztigLattice W lam hlam) :
    IntegrableModule.latticeShapovalov W lam hlam
        ⟨Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i • (x : IntegrableModule W lam hlam),
          IntegrableModule.smul_mem_lusztigLattice W lam hlam
            (IntegrableModule.E_mem_dividedPowerForm W i) x.2⟩ y =
      IntegrableModule.latticeShapovalov W lam hlam x
        ⟨(((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
            (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (-W.torusDatum.root i) *
              Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i)) •
            (y : IntegrableModule W lam hlam),
          IntegrableModule.tau_E_smul_mem_lusztigLattice W lam hlam i y.2⟩ :=
  IntegrableModule.shapovalov_uq_E_smul W lam hlam i x y

/-- `⟨q ^ h x, y⟩ = ⟨x, q ^ (-h) y⟩` for `x`, `y` in `V_λ^ℤ` and `h` in `P*`: `τ(q ^ h)` is
`q ^ (-h)`; the lattice is stable under the torus. -/
theorem latticeShapovalov_K_smul (h : L →+ ℤ)
    (x y : IntegrableModule.lusztigLattice W lam hlam) :
    IntegrableModule.latticeShapovalov W lam hlam
        ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h • (x : IntegrableModule W lam hlam),
          IntegrableModule.K_smul_mem_lusztigLattice W lam hlam h x.2⟩ y =
      IntegrableModule.latticeShapovalov W lam hlam x
        ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (-h) •
            (y : IntegrableModule W lam hlam),
          IntegrableModule.K_smul_mem_lusztigLattice W lam hlam (-h) y.2⟩ :=
  IntegrableModule.shapovalov_uq_K_smul W lam hlam h x y

/-! ### Values on the strings of the generators -/

/-- `⟨F_i v_λ, F_i v_λ⟩ = 1 + q_i² + ⋯ + q_i^(2 (⟨h_i, λ⟩ - 1))`, with `q_i = q ^ d_i`. -/
theorem latticeShapovalov_F_smul_vector (i : I) :
    IntegrableModule.latticeShapovalov W lam hlam
        ⟨Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i •
            IntegrableModule.vector W lam hlam,
          IntegrableModule.smul_mem_lusztigLattice W lam hlam
            (IntegrableModule.F_mem_dividedPowerForm W i)
            (IntegrableModule.vector_mem_lusztigLattice W lam hlam)⟩
        ⟨Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i •
            IntegrableModule.vector W lam hlam,
          IntegrableModule.smul_mem_lusztigLattice W lam hlam
            (IntegrableModule.F_mem_dividedPowerForm W i)
            (IntegrableModule.vector_mem_lusztigLattice W lam hlam)⟩ =
      ∑ k ∈ Finset.range (W.coroot i lam).toNat, ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * k) := by
  have h : IntegrableModule.shapovalov W lam hlam
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i • IntegrableModule.vector W lam hlam)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i • IntegrableModule.vector W lam hlam) =
      ∑ k ∈ Finset.range (W.coroot i lam).toNat, ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * k) := by
    rw [IntegrableModule.uq_F_smul_eq_opF]
    exact IntegrableModule.RootForm.shapovalov_opF_vector C (IntegrableModule.labels W lam) i
  exact h

/-- `⟨v_λ, F_i v_λ⟩ = 0`: vectors of different weights are orthogonal. -/
theorem latticeShapovalov_vector_F_smul_vector (i : I) :
    IntegrableModule.latticeShapovalov W lam hlam
        ⟨IntegrableModule.vector W lam hlam,
          IntegrableModule.vector_mem_lusztigLattice W lam hlam⟩
        ⟨Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i •
            IntegrableModule.vector W lam hlam,
          IntegrableModule.smul_mem_lusztigLattice W lam hlam
            (IntegrableModule.F_mem_dividedPowerForm W i)
            (IntegrableModule.vector_mem_lusztigLattice W lam hlam)⟩ = 0 := by
  have h : IntegrableModule.shapovalov W lam hlam (IntegrableModule.vector W lam hlam)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i •
        IntegrableModule.vector W lam hlam) = 0 := by
    rw [IntegrableModule.uq_F_smul_eq_opF]
    exact (IntegrableModule.RootForm.shapovalov_vector_left C (IntegrableModule.labels W lam)
      _).trans (IntegrableModule.counit_theta_smul C (IntegrableModule.labels W lam) i _)
  exact h

/-! ### The module `V(2)` of `𝔰𝔩₂` -/

/-- The weight `2` of `𝔰𝔩₂` is dominant. -/
theorem sl2_isDominant_two : WeightLattice.sl2.IsDominant (2 : ℤ) :=
  fun _ => zero_le_two

/-- For `𝔰𝔩₂` and the weight `2`: `⟨F v_λ, F v_λ⟩ = 1 + q²`. -/
theorem latticeShapovalov_F_smul_vector_sl2_two :
    IntegrableModule.latticeShapovalov WeightLattice.sl2 2 sl2_isDominant_two
        ⟨Uq.F (RatFunc ℚ) (genericParameter ℚ) WeightLattice.sl2.torusDatum 0 •
            IntegrableModule.vector WeightLattice.sl2 2 sl2_isDominant_two,
          IntegrableModule.smul_mem_lusztigLattice WeightLattice.sl2 2 sl2_isDominant_two
            (IntegrableModule.F_mem_dividedPowerForm WeightLattice.sl2 0)
            (IntegrableModule.vector_mem_lusztigLattice WeightLattice.sl2 2 sl2_isDominant_two)⟩
        ⟨Uq.F (RatFunc ℚ) (genericParameter ℚ) WeightLattice.sl2.torusDatum 0 •
            IntegrableModule.vector WeightLattice.sl2 2 sl2_isDominant_two,
          IntegrableModule.smul_mem_lusztigLattice WeightLattice.sl2 2 sl2_isDominant_two
            (IntegrableModule.F_mem_dividedPowerForm WeightLattice.sl2 0)
            (IntegrableModule.vector_mem_lusztigLattice WeightLattice.sl2 2 sl2_isDominant_two)⟩ =
      1 + (RatFunc.X : RatFunc ℚ) ^ 2 := by
  rw [latticeShapovalov_F_smul_vector]
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hc : (WeightLattice.sl2.coroot 0 (2 : ℤ)).toNat = 2 := rfl
  rw [hc, hd]
  simp [Finset.sum_range_succ]

/-- For `𝔰𝔩₂` and the weight `2`: `⟨F ^ 2 v_λ, F ^ 2 v_λ⟩ = (q + q⁻¹)²` in `V(2)`. -/
theorem shapovalov_F_sq_smul_vector_sl2_two :
    IntegrableModule.shapovalov WeightLattice.sl2 2 sl2_isDominant_two
        (LusztigAlgebraB.theta (CartanDatum.typeA 1) 0 ^ 2 •
          IntegrableModule.vector WeightLattice.sl2 2 sl2_isDominant_two)
        (LusztigAlgebraB.theta (CartanDatum.typeA 1) 0 ^ 2 •
          IntegrableModule.vector WeightLattice.sl2 2 sl2_isDominant_two) =
      ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) ^ 2 := by
  have hd1 : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have h2 : (2 : ℤ).sign = 1 := rfl
  have hx : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have key := IntegrableModule.RootForm.shapovalov_opF_pow_vector (CartanDatum.typeA 1)
    (fun _ => 2) 0 2
  rw [IntegrableModule.opF_pow_apply, hd1, pow_one] at key
  refine key.trans ?_
  simp only [Nat.cast_ofNat, Units.val_zpow_eq_zpow_val, Units.val_mk0, qInt,
    Int.sign_natCast_add_one, Int.cast_one, Nat.cast_natAbs, Int.cast_abs, Int.cast_add,
    Int.cast_natCast, one_mul, Int.cast_sub, Int.cast_ofNat, Finset.prod_range_succ,
    Finset.range_one, Finset.prod_singleton, CharP.cast_eq_zero, mul_zero, sub_zero,
    Int.reduceSub, zpow_ofNat, pow_one, zero_add, isUnit_one, Int.natAbs_of_isUnit, abs_one,
    sub_self, zero_sub, zpow_neg, Finset.sum_singleton, pow_zero, inv_one, h2, Int.reduceAbs,
    Nat.abs_ofNat, Finset.sum_range_succ, Nat.cast_one, mul_one, Int.reduceNeg, Int.reduceAdd,
    Int.sign_one]
  field_simp

/-- For `𝔰𝔩₂` and the weight `2`: `⟨F^(2) v_λ, F^(2) v_λ⟩ = 1` for the divided power
`F^(2) = F ^ 2 / (q + q⁻¹)`. -/
theorem latticeShapovalov_dividedPower_F_smul_vector_sl2_two :
    IntegrableModule.latticeShapovalov WeightLattice.sl2 2 sl2_isDominant_two
        ⟨dividedPowerB (genericParameter ℚ ^ (CartanDatum.typeA 1).d 0)
            (Uq.F (RatFunc ℚ) (genericParameter ℚ) WeightLattice.sl2.torusDatum 0) 2 •
            IntegrableModule.vector WeightLattice.sl2 2 sl2_isDominant_two,
          IntegrableModule.smul_mem_lusztigLattice WeightLattice.sl2 2 sl2_isDominant_two
            (IntegrableModule.dividedPower_F_mem_dividedPowerForm WeightLattice.sl2 0 2)
            (IntegrableModule.vector_mem_lusztigLattice WeightLattice.sl2 2 sl2_isDominant_two)⟩
        ⟨dividedPowerB (genericParameter ℚ ^ (CartanDatum.typeA 1).d 0)
            (Uq.F (RatFunc ℚ) (genericParameter ℚ) WeightLattice.sl2.torusDatum 0) 2 •
            IntegrableModule.vector WeightLattice.sl2 2 sl2_isDominant_two,
          IntegrableModule.smul_mem_lusztigLattice WeightLattice.sl2 2 sl2_isDominant_two
            (IntegrableModule.dividedPower_F_mem_dividedPowerForm WeightLattice.sl2 0 2)
            (IntegrableModule.vector_mem_lusztigLattice WeightLattice.sl2 2 sl2_isDominant_two)⟩ =
      1 := by
  have hd1 : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hne : (RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹ ≠ 0 := by
    have h := qFactorial_X_pow_ne_zero one_pos 2
    rwa [qFactorial_two, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0] at h
  have h : IntegrableModule.shapovalov WeightLattice.sl2 2 sl2_isDominant_two
      (dividedPowerB (genericParameter ℚ ^ (CartanDatum.typeA 1).d 0)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) WeightLattice.sl2.torusDatum 0) 2 •
        IntegrableModule.vector WeightLattice.sl2 2 sl2_isDominant_two)
      (dividedPowerB (genericParameter ℚ ^ (CartanDatum.typeA 1).d 0)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) WeightLattice.sl2.torusDatum 0) 2 •
        IntegrableModule.vector WeightLattice.sl2 2 sl2_isDominant_two) = 1 := by
    rw [IntegrableModule.dividedPower_F_smul, hd1, pow_one, dividedPower_two, smul_assoc,
      Units.val_inv_eq_inv_val, Units.val_mk0, IntegrableModule.shapovalov_smul_smul,
      shapovalov_F_sq_smul_vector_sl2_two, map_inv₀, map_add, map_inv₀, ratFuncBar_X, inv_inv,
      add_comm (RatFunc.X : RatFunc ℚ)⁻¹, pow_two, mul_mul_mul_comm, inv_mul_cancel₀ hne, mul_one]
  exact h

/-! ### Nondegeneracy -/

/-- The form is nondegenerate on the left: a vector `x` of `V_λ^ℤ` with `⟨x, y⟩ = 0` for all `y`
in `V_λ^ℤ` is zero. -/
theorem eq_zero_of_latticeShapovalov_left_eq_zero
    {x : IntegrableModule.lusztigLattice W lam hlam}
    (h : ∀ y, IntegrableModule.latticeShapovalov W lam hlam x y = 0) : x = 0 :=
  IntegrableModule.eq_zero_of_latticeShapovalov_left_eq_zero W lam hlam h

/-- The form is nondegenerate on the right: a vector `y` of `V_λ^ℤ` with `⟨x, y⟩ = 0` for all
`x` in `V_λ^ℤ` is zero. -/
theorem eq_zero_of_latticeShapovalov_right_eq_zero
    {y : IntegrableModule.lusztigLattice W lam hlam}
    (h : ∀ x, IntegrableModule.latticeShapovalov W lam hlam x y = 0) : y = 0 :=
  IntegrableModule.eq_zero_of_latticeShapovalov_right_eq_zero W lam hlam h

end QuantumGroup.LatticeShapovalovSanity
