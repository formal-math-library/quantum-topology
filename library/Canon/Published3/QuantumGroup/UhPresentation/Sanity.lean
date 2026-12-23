/-
Tests of the Cartan generators and of the relation between `E_i` and `F_i`.
-/
import Canon.Published3.QuantumGroup.UhPresentation
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.UhExp
import Canon.Lemmas.QuantumGroup.UhSl2Rep

/-!
# The relation between `E_i` and `F_i`, tested

* The parameters `q_i` are the exponentials `e^{d_i t h}` (`q_eq_exp`); at `t = 1/2` their
  coefficients are `(d_i / 2)^n / n!` (`coeff_q_half`).
* The Cartan generators satisfy their relations with `E_j` and `F_j`, and act by the weights in the
  vector representation of `𝔰𝔩₂`.
* The quotient multiplied by `q_i - q_i⁻¹` is `K_i - K_i⁻¹` (`smul_cartanQuotient`), it is the
  commutator of `E_i` and `F_i` (`E_mul_F_sub`), and its value at an integer is a quantum integer
  (`cartanQuotient_intCast`).
-/

namespace Published3.DrinfeldJimboSanity

open PowerSeries QuantumGroup DrinfeldJimbo

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-! ### The parameters -/

/-- The parameter `q_i` is the exponential of `d_i t h`. -/
theorem q_eq_exp (i : I) : (q k C t i : k⟦X⟧) = Hadic.exp k (X * (C.d i • t) : k⟦X⟧) := by
  have h := UhB.cartanEval_exp_eq_exp (B := k⟦X⟧) (1 : k⟦X⟧) (C.d i • t)
  have h1 := UhB.cartanEval_algebraMap_exp (s := C.d i • t) (B := k⟦X⟧) (1 : k)
  rw [map_one, map_one, one_mul, Algebra.algebraMap_self_apply] at h1
  rw [smul_eq_mul, mul_one, h1] at h
  rw [← h, q, UhB.q_pow_val]

/-- At `t = 1/2` the `n`-th coefficient of `q_i = e^{d_i h / 2}` is `(d_i / 2)^n / n!`. -/
theorem coeff_q_half (i : I) (n : ℕ) :
    coeff n (q ℚ C (PowerSeries.C (1 / 2)) i : ℚ⟦X⟧) = (C.d i / 2 : ℚ) ^ n / n.factorial := by
  have h := rescale_eq_subst (C.d i / 2 : ℚ) (exp ℚ)
  have hs : ((C.d i / 2 : ℚ) • X : ℚ⟦X⟧) = X * (C.d i • PowerSeries.C (1 / 2 : ℚ)) := by
    rw [smul_eq_C_mul, nsmul_eq_mul, ← map_natCast (PowerSeries.C (R := ℚ)), ← map_mul, mul_comm X]
    congr 2
    ring
  rw [hs] at h
  rw [q, UhB.q_pow_val, ← h, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

/-- In type `B₂`, whose second simple root is long, the two parameters are `q` and `q ^ 2`. -/
theorem q_typeB2 : q k CartanDatum.typeB2 t 1 = q k CartanDatum.typeB2 t 0 ^ 2 := by
  have h0 : CartanDatum.typeB2.d 0 = 1 := by decide
  have h1 : CartanDatum.typeB2.d 1 = 2 := by decide
  rw [q, q, h0, h1, pow_one]

/-! ### The Cartan generators -/

/-- The Cartan generators commute. -/
theorem H_mul_H (i j : I) : H k C t i * H k C t j = H k C t j * H k C t i :=
  UhB.H_mul_H k C t i j

/-- The relation `H_i E_j - E_j H_i = a i j E_j`. -/
theorem H_mul_E_sub (i j : I) : H k C t i * UhB.E k C t j - UhB.E k C t j * H k C t i =
    C.cartan i j • UhB.E k C t j :=
  UhB.H_mul_E_sub k C t i j

/-- The relation `H_i F_j - F_j H_i = -a i j F_j`. -/
theorem H_mul_F_sub (i j : I) : H k C t i * UhB.F k C t j - UhB.F k C t j * H k C t i =
    -(C.cartan i j • UhB.F k C t j) :=
  UhB.H_mul_F_sub k C t i j

/-- The element `K_i` is the exponential `e^{d_i t h H_i}`. -/
theorem K_eq_exp (i : I) :
    (UhB.K k C t i : UhB k C t) = Hadic.exp k ((X * (C.d i • t) : k⟦X⟧) • H k C t i) :=
  UhB.K_eq_exp k C t i

/-- In rank one the Cartan generator acts by the weights `1` and `-1` in a representation on `k⟦X⟧²`
in which `E` and `F` are the matrix units off the diagonal. -/
theorem exists_algHom_matrix (C : CartanDatum (Fin 1)) :
    ∃ ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧,
      ρ (UhB.E k C t 0) = !![0, 1; 0, 0] ∧ ρ (UhB.F k C t 0) = !![0, 0; 1, 0] ∧
        ρ (H k C t 0) = !![1, 0; 0, -1] :=
  ⟨UhB.rankOneRep k C t, UhB.rankOneRep_E k C t 0, UhB.rankOneRep_F k C t 0,
    UhB.rankOneRep_H k C t 0⟩

/-! ### The quotient -/

section Quotient

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- The quotient multiplied by `q_i - q_i⁻¹` is `K_i - K_i⁻¹`, for the exponentials
`K_i^{±1} = e^{± d_i t h b}`. -/
theorem smul_cartanQuotient (i : I) (b : B) :
    ((q k C t i : k⟦X⟧) - ((q k C t i)⁻¹ : k⟦X⟧ˣ)) • cartanQuotient k C t i b =
      Hadic.exp k ((X * (C.d i • t) : k⟦X⟧) • b) - Hadic.exp k (-((X * (C.d i • t) : k⟦X⟧) • b)) := by
  have e : -UhB.cartanArg k (C.d i • t) = UhB.cartanArg k (-(C.d i • t)) := by
    simp [UhB.cartanArg]
  rw [q, UhB.q_pow_val, UhB.q_pow_inv_val, cartanQuotient, UhB.smul_cartanEval_cartanSeries, e,
    UhB.cartanEval_exp_eq_exp, UhB.cartanEval_exp_eq_exp, mul_neg, neg_smul]

/-- The relation between `E_i` and `F_i`: their commutator is the quotient at `b = H_i`. -/
theorem E_mul_F_sub (i : I) :
    UhB.E k C t i * UhB.F k C t i - UhB.F k C t i * UhB.E k C t i =
      cartanQuotient k C t i (H k C t i) := by
  rw [UhB.E_mul_F_sub, UhB.cartan_eq_cartanEval]
  rfl

/-- At an integer `n` the quotient is the quantum integer `[n]` at `q_i`. -/
theorem cartanQuotient_intCast (i : I) (n : ℤ) :
    cartanQuotient k C t i (n : k⟦X⟧) = qInt (q k C t i) n := by
  have hcast : ∀ m : ℤ, (m : k⟦X⟧) = algebraMap k⟦X⟧ k⟦X⟧ (PowerSeries.C (m : k)) := fun m => by
    rw [Algebra.algebraMap_self_apply, map_intCast]
  have hone : cartanQuotient k C t i (1 : k⟦X⟧) = 1 := by
    have h := UhB.cartanEval_algebraMap (B := k⟦X⟧) (1 : k) (UhB.cartanSeries k (C.d i • t))
    rwa [map_one, map_one, UhB.map_eval_one_cartanSeries, map_one] at h
  have hexp : UhB.cartanEval k (1 : k⟦X⟧) ((exp (Polynomial k)).subst
      (UhB.cartanArg k (C.d i • t))) = (q k C t i : k⟦X⟧) := by
    rw [UhB.cartanEval_exp_eq_exp, smul_eq_mul, mul_one, q_eq_exp]
  have hneg : ∀ m : ℤ, UhB.cartanEval k (m : k⟦X⟧) ((exp (Polynomial k)).subst
      (-UhB.cartanArg k (C.d i • t))) = ((q k C t i ^ (-m) : k⟦X⟧ˣ) : k⟦X⟧) := fun m => by
    have e : -UhB.cartanArg k (C.d i • t) = UhB.cartanArg k (-(C.d i • t)) := by
      simp [UhB.cartanArg]
    rw [e, hcast, UhB.cartanEval_algebraMap_exp, Algebra.algebraMap_self_apply, q,
      UhB.q_pow_zpow_val]
    congr 1
    push_cast
    rw [map_neg]
    ring
  have hadd : ∀ m : ℤ, cartanQuotient k C t i ((m + 1 : ℤ) : k⟦X⟧) =
      q k C t i * cartanQuotient k C t i (m : k⟦X⟧) + ((q k C t i ^ (-m) : k⟦X⟧ˣ) : k⟦X⟧) := by
    intro m
    have h := UhB.cartanEval_add_cartanSeries (s := C.d i • t)
      (Commute.all (1 : k⟦X⟧) (m : k⟦X⟧))
    rw [hneg, hexp] at h
    rw [Int.cast_add, Int.cast_one, add_comm, cartanQuotient, h]
    change cartanQuotient k C t i (1 : k⟦X⟧) * _ + _ = _
    rw [hone, one_mul, add_comm]
    rfl
  induction n with
  | zero =>
    rw [Int.cast_zero, qInt_zero]
    exact UhB.cartanEval_zero_cartanSeries (B := k⟦X⟧) (s := C.d i • t)
  | succ n ih => rw [hadd, ih, qInt_add_one]
  | pred n ih =>
    have h1 := hadd (-(n : ℤ) - 1)
    have h2 := qInt_add_one (q k C t i) (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [ih, h2] at h1
    exact ((q k C t i).isUnit.mul_left_cancel (add_right_cancel h1)).symm

/-- The classical limit: for `t = 0` the quotient is `b`. -/
theorem cartanQuotient_zero (i : I) (b : B) : cartanQuotient k C 0 i b = b := by
  have h1 : invOfUnit (1 : k⟦X⟧) 1 = 1 := by
    have h := mul_invOfUnit (1 : k⟦X⟧) 1 (by simp)
    rwa [one_mul] at h
  rw [cartanQuotient, smul_zero, UhB.cartanSeries, UhB.cartanArg_zero, mul_zero,
    UhB.sinhc_subst_zero, UhB.sinhc_subst_zero, h1, map_one, mul_one, mul_one, UhB.cartanEval,
    Hadic.seriesEval_C, UhB.polyHom_X]

end Quotient

end Published3.DrinfeldJimboSanity
