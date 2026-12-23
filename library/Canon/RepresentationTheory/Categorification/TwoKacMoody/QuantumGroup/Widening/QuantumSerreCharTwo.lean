import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuantumGroup
import Mathlib.Algebra.Field.ZMod

noncomputable section

namespace QuantumSerreCharTwo

open QuantumGroup

/-- The Cartan matrix of `sl₃`. -/
abbrev cartanSl3 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- The symmetriser `d = 1` of the `sl₃` Cartan matrix. -/
abbrev dSl3 : cartanSl3.Symmetriser :=
  ⟨fun _ => 1, fun _ => Nat.one_pos, fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩

/-- The generator `e_i` of `'U⁺_v(sl₃)` over `𝔽₂(v)`. -/
abbrev eSl3 (i : Fin 2) : PositiveHalf (ZMod 2) cartanSl3 dSl3 :=
  RingQuot.mkAlgHom (RatFunc (ZMod 2)) _ (FreeAlgebra.ι (RatFunc (ZMod 2)) i)

/-- The parameter `v` of `𝔽₂(v)` is the variable `X`. -/
theorem ratParam_val : ((ratParam (ZMod 2) : (RatFunc (ZMod 2))ˣ) : RatFunc (ZMod 2)) =
    RatFunc.X := rfl

/-- In `𝔽₂(v)` the classical integer `2` is `0`. -/
theorem two_eq_zero_ratFunc : (2 : RatFunc (ZMod 2)) = 0 := by
  have h : algebraMap (ZMod 2) (RatFunc (ZMod 2)) 2 = 0 := by
    rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  rwa [map_ofNat] at h

/-- In `𝔽₂(v)` the quantum integer `[2]_v = v + v⁻¹` is not `0`. -/
theorem X_add_X_inv_ne_zero : (RatFunc.X + RatFunc.X⁻¹ : RatFunc (ZMod 2)) ≠ 0 := by
  intro h
  have hX : (RatFunc.X : RatFunc (ZMod 2)) ≠ 0 := RatFunc.X_ne_zero
  have h2 : (RatFunc.X : RatFunc (ZMod 2)) ^ 2 + 1 = 0 := by
    have := congrArg (· * (RatFunc.X : RatFunc (ZMod 2))) h
    simp only [add_mul, inv_mul_cancel₀ hX, zero_mul] at this
    linear_combination this
  have h3 : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (Polynomial.X ^ 2 + 1) = 0 := by
    simpa [RatFunc.algebraMap_X] using h2
  have h4 : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))).mp h3
  have := congrArg (Polynomial.eval 0) h4
  simp at this

/-- The instance: in `'U⁺_v(sl₃)` over `𝔽₂(v)`, `e₀² e₁ - (v + v⁻¹) e₀ e₁ e₀ + e₁ e₀² = 0`. -/
theorem quantumSerre_sl3 :
    eSl3 0 ^ 2 * eSl3 1 -
        (RatFunc.X + RatFunc.X⁻¹ : RatFunc (ZMod 2)) • (eSl3 0 * eSl3 1 * eSl3 0) +
      eSl3 1 * eSl3 0 ^ 2 = 0 := by
  have h := RingQuot.mkAlgHom_rel (RatFunc (ZMod 2))
    (PositiveHalf.Rel.serre (k := ZMod 2) (C := cartanSl3) (d := dSl3) 0 1 (by decide))
  have h2 : balancedFactorial (ratParam (ZMod 2) ^ (1 : ℤ)) 2 = RatFunc.X + RatFunc.X⁻¹ := by
    simp [balancedFactorial, balancedInt, Finset.prod_range_succ, Finset.sum_range_succ,
      ratParam_val]
  simp only [quantumSerre, balancedDividedPower, map_sum, map_smul, map_mul, map_pow, map_zero]
    at h
  simp only [show (2 - cartanSl3 0 1).toNat = 3 by decide,
    show (1 - cartanSl3 0 1).toNat = 2 by decide, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_one, h2] at h
  simp [balancedFactorial, balancedInt] at h
  have hne := X_add_X_inv_ne_zero
  have := congrArg ((RatFunc.X + RatFunc.X⁻¹ : RatFunc (ZMod 2)) • ·) h
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hne, one_smul, smul_zero] at this
  rw [← this]
  simp only [pow_two, mul_assoc, mul_neg, mul_one, neg_smul]
  abel

/-- The algebra map `'U⁺_v(sl₃) → 𝔽₂(v)` with `e₀ ↦ 1`, `e₁ ↦ 0`: it kills both quantum Serre
elements, since each of their terms holds `e₁` at least once. -/
def evalE0 : PositiveHalf (ZMod 2) cartanSl3 dSl3 →ₐ[RatFunc (ZMod 2)] RatFunc (ZMod 2) :=
  RingQuot.liftAlgHom (RatFunc (ZMod 2)) ⟨FreeAlgebra.lift (RatFunc (ZMod 2)) ![1, 0], by
    intro x y h
    cases h with
    | serre i j hij =>
      revert hij
      fin_cases i <;> fin_cases j <;> intro hij
      · exact absurd rfl hij
      · simp [quantumSerre, balancedDividedPower, map_sum]
      · simp only [quantumSerre, balancedDividedPower, map_sum, map_zero]
        refine Finset.sum_eq_zero fun x _ => ?_
        rcases Nat.eq_zero_or_pos x with rfl | hx
        · simp
        · simp [hx.ne']
      · exact absurd rfl hij⟩

/-- The relation does not make the algebra degenerate: `e₀ ≠ 0` in `'U⁺_v(sl₃)` over `𝔽₂(v)`. -/
theorem eSl3_zero_ne_zero : eSl3 0 ≠ 0 := by
  intro h
  have := congrArg evalE0 h
  simp [evalE0, eSl3] at this

/-- The divided power `e₀^{(2)} = e₀² / (v + v⁻¹)` lies in the integral form over `𝔽₂(v)`. -/
theorem dividedPower_mem_integralForm :
    balancedDividedPower (ratParam (ZMod 2)) (dSl3 0) (eSl3 0) 2 ∈
      PositiveHalf.integralForm (ZMod 2) cartanSl3 dSl3 :=
  Subring.subset_closure (Or.inr ⟨(0, 2), rfl⟩)

/-- In the integral form over `𝔽₂(v)` the integer `2` is `0`: it is an `𝔽₂[v^{±1}]`-form. -/
theorem two_eq_zero_integralForm :
    (2 : PositiveHalf.integralForm (ZMod 2) cartanSl3 dSl3) = 0 := by
  have h : (2 : PositiveHalf (ZMod 2) cartanSl3 dSl3) = 0 := by
    rw [← map_ofNat (algebraMap (RatFunc (ZMod 2)) (PositiveHalf (ZMod 2) cartanSl3 dSl3)) 2,
      two_eq_zero_ratFunc, map_zero]
  exact Subtype.ext h

/-- The assumption that the width drops fails at this instance: `ZMod 2` is not of characteristic
zero, as `ℚ` is. -/
theorem not_charZero : ¬ CharZero (ZMod 2) := by
  intro h
  have h2 : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := rfl
  exact absurd (Nat.cast_injective h2) (by norm_num)

/-- `ZMod 2` is not `ℚ`: there is no ring isomorphism between them (one is finite, one is not). -/
theorem isEmpty_ringEquiv_rat : IsEmpty (ZMod 2 ≃+* ℚ) :=
  ⟨fun e => by
    have := Finite.of_equiv (ZMod 2) e.toEquiv
    exact not_finite ℚ⟩

/-- The two facts together: over `𝔽₂(v)`, a base excluded by the source's `ℚ(v)`, the quantum
Serre relation of `sl₃` holds with `e₀ ≠ 0`. -/
theorem witness :
    (eSl3 0 ^ 2 * eSl3 1 -
        (RatFunc.X + RatFunc.X⁻¹ : RatFunc (ZMod 2)) • (eSl3 0 * eSl3 1 * eSl3 0) +
      eSl3 1 * eSl3 0 ^ 2 = 0 ∧ eSl3 0 ≠ 0) ∧ ¬ CharZero (ZMod 2) :=
  ⟨⟨quantumSerre_sl3, eSl3_zero_ne_zero⟩, not_charZero⟩

/-- A symmetric integer matrix with positive off-diagonal entries. -/
abbrev cPos : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 2]

/-- The symmetriser `d = 1` of the symmetric matrix `cPos`. -/
abbrev dPos : cPos.Symmetriser :=
  ⟨fun _ => 1, fun _ => Nat.one_pos, fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩

/-- The instance (degenerate by nature): over `ℚ(v)`, for `C = !![2, 1; 1, 2]` the Serre relation
at `(0, 1)` reads `e₁ = 0`, the number `1 - a₀₁` being `0`. -/
theorem e_one_eq_zero_cPos :
    RingQuot.mkAlgHom (RatFunc ℚ) (PositiveHalf.Rel ℚ cPos dPos) (FreeAlgebra.ι (RatFunc ℚ) 1) =
      0 := by
  have h := RingQuot.mkAlgHom_rel (RatFunc ℚ)
    (PositiveHalf.Rel.serre (k := ℚ) (C := cPos) (d := dPos) 0 1 (by decide))
  have h1 : (2 - cPos 0 1).toNat = 1 := by decide
  simpa [quantumSerre, h1, balancedDividedPower, balancedFactorial] using h

/-- The assumption that the width drops fails at this instance: `cPos` is not a generalized
Cartan matrix, its entry `a₀₁ = 1` being positive. -/
theorem cPos_not_isGeneralizedCartan : ¬ cPos.IsGeneralizedCartan := fun h => by
  have := h.nonpos 0 1 (by decide)
  simp at this

end QuantumSerreCharTwo
