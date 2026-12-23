/-
Tests for the coefficients of the exponent of the Cartan factor.
-/
import Canon.Lemmas.Links3.QuantumGroup.CartanExponent
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Published3.QuantumGroup.CartanExponent

/-!
# Tests for the coefficients of the exponent of the Cartan factor

* The coefficients for `A₁`, `A₂` and `B₂`; they are `d_i c_ij d_j` for the inverse `(c_ij)` of the
  symmetrized Cartan matrix, and the products of the fundamental weights in the invariant form.
* The Cartan factor `D` of the R-matrix of the `h`-adic quantum group is the exponential of the
  exponent.
* The rule for the exponent behind `D (E_j ⊗ 1) = (E_j ⊗ K_j) D`.
-/

namespace Published3.DrinfeldJimbo.CartanExponentSanity

open QuantumGroup Finset

/-- Value: for `A₁` the coefficient is `1/2`, so that `D = exp (h/4 • H ⊗ H)`. -/
theorem coefficient_typeA_one : cartanCoefficient (CartanDatum.typeA 1) 0 0 = 1 / 2 := by
  have h1 : (CartanDatum.typeA 1).cartan 0 0 = 2 := rfl
  have h2 : (CartanDatum.typeA 1).d 0 = 1 := rfl
  simp [cartanCoefficient_eq_mul, Matrix.inv_subsingleton, h1, h2]

/-- Value: the coefficients for `A₂` are `2/3` and `1/3`. -/
theorem coefficient_typeA_two (i j : Fin 2) :
    cartanCoefficient (CartanDatum.typeA 2) i j = if i = j then 2 / 3 else 1 / 3 := by
  have h : (corootGram (CartanDatum.typeA 2))⁻¹ =
      Matrix.of fun i j => if i = j then 2 / 3 else 1 / 3 := by
    refine Matrix.inv_eq_right_inv (Matrix.ext fun i j => ?_)
    have h1 : (CartanDatum.typeA 2).cartan = !![2, -1; -1, 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have h2 : ∀ j, (CartanDatum.typeA 2).d j = 1 := fun _ => rfl
    fin_cases i <;> fin_cases j <;>
      simp [corootGram, Matrix.mul_apply, Fin.sum_univ_two, h1, h2] <;> norm_num
  rw [cartanCoefficient, h, Matrix.of_apply]

/-- Value: the coefficients for `B₂` with the short root first. -/
theorem coefficient_typeB_two (i j : Fin 2) :
    cartanCoefficient CartanDatum.typeB2 i j = !![1, 1; 1, 2] i j := by
  have h : (corootGram CartanDatum.typeB2)⁻¹ = !![1, 1; 1, 2] := by
    refine Matrix.inv_eq_right_inv (Matrix.ext fun i j => ?_)
    have h1 : CartanDatum.typeB2.cartan = !![2, -2; -1, 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have h2 : ∀ j, CartanDatum.typeB2.d j = ![1, 2] j := fun _ => rfl
    fin_cases i <;> fin_cases j <;>
      simp [corootGram, Matrix.mul_apply, Fin.sum_univ_two, h1, h2] <;> norm_num
  rw [cartanCoefficient, h]

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- Link: the coefficients are `d_i c_ij d_j` for the inverse `(c_ij)` of the symmetrized Cartan
matrix. -/
theorem coefficient_eq (i j : I) : cartanCoefficient C i j =
    C.d i * (Matrix.of fun i j => (C.pairing i j : ℚ))⁻¹ i j * C.d j :=
  cartanCoefficient_eq C i j

/-- Link: the exponent at two weights of a simple Lie algebra is their product `(x, y)` in the
invariant form. -/
theorem sum_coefficient_weight (hC : C.IsSimple) (x y : I → ℤ) :
    ∑ i, ∑ j, cartanCoefficient C i j * (x i * y j) = C.weightForm x y := by
  obtain ⟨i, hi⟩ := hC.2.2
  have : Nonempty I := ⟨i⟩
  have h : ⨅ i, C.d i = 1 :=
    le_antisymm (hi ▸ ciInf_le (OrderBot.bddBelow _) i) (le_ciInf C.d_pos)
  rw [sum_cartanCoefficient_weight, CartanDatum.weightForm, h, Nat.cast_one, mul_one]

/-- Link: the coefficients are the products of the fundamental weights. -/
theorem coefficient_eq_weightForm (hC : C.IsSimple) (i j : I) :
    cartanCoefficient C i j = C.weightForm (Pi.single i 1) (Pi.single j 1) := by
  rw [← sum_coefficient_weight C hC, sum_eq_single i, sum_eq_single j]
  · simp
  · intro j' _ h
    simp [Pi.single_eq_of_ne h]
  · simp
  · intro i' _ h
    simp [Pi.single_eq_of_ne h]
  · simp

/-- Link: the Cartan factor `D` of the R-matrix of the `h`-adic quantum group at `q = e^{t h}` is
the exponential of `t h • ∑ b_ij H_i ⊗ H_j`. -/
theorem diagonalPart_eq_exp (k : Type*) [CommRing k] [Algebra ℚ k] (t : PowerSeries k)
    (hC : C.IsFiniteType) :
    (UhB.diagonalPart k C t hC : Hadic.completedTensor k (UhB k C t) (UhB k C t)) =
      Hadic.exp k ((PowerSeries.X * t : PowerSeries k) • ∑ i, ∑ j,
        algebraMap ℚ (PowerSeries k) (cartanCoefficient C i j) •
          Hadic.tmul k (UhB.H k C t i) (UhB.H k C t j)) :=
  val_diagonalPart C k t hC

/-- Property: in finite type the coefficients are dual to the Cartan matrix: `∑ i, b_il a_ij` is
`d_j` for `l = j` and `0` otherwise. -/
theorem sum_cartanCoefficient_mul (hC : C.IsFiniteType) (j l : I) :
    ∑ i, cartanCoefficient C i l * C.cartan i j = if j = l then (C.d j : ℚ) else 0 := by
  have hdet : IsUnit (C.cartan.map (Int.cast : ℤ → ℚ)).det := by
    have h : (C.cartan.map (Int.cast : ℤ → ℚ)).det = ((C.cartan.det : ℤ) : ℚ) :=
      ((Int.castRingHom ℚ).map_det C.cartan).symm
    rw [h]
    exact isUnit_iff_ne_zero.2 (by exact_mod_cast hC.det_cartan_pos.ne')
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ hdet) j) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have h1 : ∀ i, cartanCoefficient C i l * C.cartan i j =
      C.d j * ((C.cartan j i : ℚ) * (C.cartan.map (Int.cast : ℤ → ℚ))⁻¹ i l) := by
    intro i
    have h2 : (C.d i : ℚ) * C.cartan i j = C.d j * C.cartan j i := by exact_mod_cast C.symm i j
    rw [cartanCoefficient_eq_mul, mul_right_comm, h2, mul_assoc]
  rw [sum_congr rfl fun i _ => h1 i, ← mul_sum]
  simp only [Matrix.map_apply] at h
  rw [h, mul_ite, mul_one, mul_zero]

/-- Property: the rule behind `D (E_j ⊗ 1) = (E_j ⊗ K_j) D`. In an algebra let `e` have the weight
of the simple root `α_j` for the `x_i` and commute with the `y_i`. Then `e` carries the exponent to
the exponent plus `d_j y_j`. -/
theorem semiconjBy_sum_coefficient {B : Type*} [Ring B] [Algebra ℚ B] (hC : C.IsFiniteType)
    {x y : I → B} {e : B} {j : I} (hx : ∀ i, x i * e - e * x i = C.cartan i j • e)
    (hy : ∀ i, Commute (y i) e) :
    SemiconjBy e ((C.d j : B) * y j + ∑ i, ∑ l, cartanCoefficient C i l • (x i * y l))
      (∑ i, ∑ l, cartanCoefficient C i l • (x i * y l)) := by
  have h1 : ∀ i l, x i * y l * e = e * (x i * y l) + C.cartan i j • (e * y l) := by
    intro i l
    rw [mul_assoc, (hy l).eq, ← mul_assoc, sub_eq_iff_eq_add.1 (hx i), add_mul, smul_mul_assoc,
      mul_assoc, add_comm]
  have h2 : ∑ i, ∑ l, cartanCoefficient C i l • C.cartan i j • (e * y l) =
      C.d j • (e * y j) := by
    rw [sum_comm]
    have h3 : ∀ l, ∑ i, cartanCoefficient C i l • C.cartan i j • (e * y l) =
        (if j = l then (C.d j : ℚ) else 0) • (e * y l) := by
      intro l
      rw [← sum_cartanCoefficient_mul C hC j l, sum_smul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_smul, Int.cast_smul_eq_zsmul]
    rw [sum_congr rfl fun l _ => h3 l, sum_eq_single j]
    · rw [if_pos rfl, Nat.cast_smul_eq_nsmul]
    · intro l _ hl
      rw [if_neg hl.symm, zero_smul]
    · exact fun h => absurd (mem_univ j) h
  rw [SemiconjBy, mul_add, sum_mul, mul_sum]
  simp only [sum_mul, mul_sum, smul_mul_assoc, h1, smul_add, sum_add_distrib, mul_smul_comm, h2]
  rw [add_comm, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, Nat.cast_comm]

end Published3.DrinfeldJimbo.CartanExponentSanity
