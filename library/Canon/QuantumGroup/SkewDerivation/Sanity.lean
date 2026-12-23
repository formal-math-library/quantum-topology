/-
Tests for Lusztig's skew derivations of the two halves of a quantum group.
-/
import Canon.QuantumGroup.SkewDerivation
import Canon.Lemmas.QuantumGroup.SkewDerivation
import Canon.Lemmas.Crystal.UqCommutatorDer
import Canon.Lemmas.Crystal.Loop.Singular

/-!
# Tests for Lusztig's skew derivations `(r_i, r'_i)`

The indeterminate `v` of the source is `(RatFunc.X)⁻¹`, and `v_i = v ^ d_i`.  The tests prove
that the two conditions of the source have exactly one solution, the pair of the maps `_i r`
and `r_i` of Lusztig's algebra; that the product rules and the values on the generators alone
already determine the maps; the values on products of two generators, which tell `r_i` from
`r'_i`; the adjunction with Lusztig's form; the fact that an element of nonzero weight killed by
all `r_i` (or by all `r'_i`) is zero; and the commutator formula that ties `r_i` to the quantum
group.
-/

namespace QuantumGroup

namespace SkewDerivationSanity

open LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- Existence: the maps `_i r` and `r_i` of Lusztig's algebra satisfy the two conditions of the
source. -/
theorem nonempty_skewDerivations (i : I) : Nonempty (SkewDerivations C i) := by
  classical
  refine ⟨⟨der C i, derRight C i, fun μ x y hx => ?_, fun ν x y hy => ?_, fun j n _ => ?_,
    fun j n _ => ?_⟩⟩
  · rw [inv_zpow']
    exact der_mul_of_mem_weightSpace C i hx y
  · rw [inv_zpow']
    exact derRight_mul_of_mem_weightSpace C i x hy
  · split_ifs with h
    · rw [h]
      exact der_theta_pow_eq C i n
    · exact der_theta_pow_of_ne C h n
  · split_ifs with h
    · rw [h]
      exact derRight_theta_pow_eq C i n
    · exact derRight_theta_pow_of_ne C h n

/-- On the generators: `r_i (θ_j) = r'_i (θ_j) = δ_ij`. -/
theorem skewDerivations_theta [DecidableEq I] (i j : I) (D : SkewDerivations C i) :
    D.r (theta C j) = (if j = i then 1 else 0) ∧ D.r' (theta C j) = (if j = i then 1 else 0) := by
  have h := D.r_theta_pow j 1 one_ne_zero
  have h' := D.r'_theta_pow j 1 one_ne_zero
  rw [pow_one, mul_one, div_self (one_sub_inv_pow_sq_ne_zero C i), one_smul, Nat.sub_self,
    pow_zero] at h h'
  exact ⟨h.trans (by congr), h'.trans (by congr)⟩

/-- Uniqueness: the two maps are `_i r` and `r_i`, the maps of Lusztig's algebra that are
adjoint to the left and the right multiplication by `θ_i` for Lusztig's form. -/
theorem skewDerivations_eq (i : I) (D : SkewDerivations C i) :
    D.r = der C i ∧ D.r' = derRight C i := by
  classical
  refine ⟨eq_der_of_mul C i D.r (fun μ x y hx => ?_) fun j => ?_,
    eq_derRight_of_mul C i D.r' (fun ν x y hy => ?_) fun j => ?_⟩
  · rw [D.r_mul μ x y hx, inv_zpow']
  · exact ((skewDerivations_theta C i j D).1).trans (by congr)
  · rw [D.r'_mul ν x y hy, inv_zpow']
  · exact ((skewDerivations_theta C i j D).2).trans (by congr)

/-- The conditions of the source have only one solution. -/
theorem skewDerivations_subsingleton (i : I) : Subsingleton (SkewDerivations C i) := by
  refine ⟨fun D D' => ?_⟩
  obtain ⟨h1, h2⟩ := skewDerivations_eq C i D
  obtain ⟨h1', h2'⟩ := skewDerivations_eq C i D'
  cases D
  cases D'
  simp only at h1 h2 h1' h2'
  subst h1 h2 h1' h2'
  rfl

/-- The product rules and the values on the generators already determine the maps: linear maps
`D`, `D'` of `f` with the product rules of the source on homogeneous elements and with
`D (θ_j) = D' (θ_j) = δ_ij` are `r_i` and `r'_i`. -/
theorem skewDerivations_eq_of_mul [DecidableEq I] (i : I) (S : SkewDerivations C i)
    (D D' : Module.End (RatFunc ℚ) (LusztigAlgebraB C))
    (hD : ∀ (μ : I →₀ ℕ) (x y : LusztigAlgebraB C), x ∈ LusztigAlgebraB.weightSpace C μ →
      D (x * y) = D x * y +
        ((RatFunc.X : RatFunc ℚ)⁻¹ ^ (μ.sum fun j n => (n : ℤ) * C.pairing i j)) • (x * D y))
    (hD' : ∀ (ν : I →₀ ℕ) (x y : LusztigAlgebraB C), y ∈ LusztigAlgebraB.weightSpace C ν →
      D' (x * y) = x * D' y +
        ((RatFunc.X : RatFunc ℚ)⁻¹ ^ (ν.sum fun j n => (n : ℤ) * C.pairing i j)) • (D' x * y))
    (hθ : ∀ j, D (theta C j) = if j = i then 1 else 0)
    (hθ' : ∀ j, D' (theta C j) = if j = i then 1 else 0) :
    D = S.r ∧ D' = S.r' := by
  obtain ⟨h1, h2⟩ := skewDerivations_eq C i S
  rw [h1, h2]
  refine ⟨eq_der_of_mul C i D (fun μ x y hx => ?_) fun j => ?_,
    eq_derRight_of_mul C i D' (fun ν x y hy => ?_) fun j => ?_⟩
  · rw [hD μ x y hx, inv_zpow']
  · exact (hθ j).trans (by congr)
  · rw [hD' ν x y hy, inv_zpow']
  · exact (hθ' j).trans (by congr)

/-- Both maps kill `1`. -/
theorem skewDerivations_one (i : I) (D : SkewDerivations C i) : D.r 1 = 0 ∧ D.r' 1 = 0 := by
  obtain ⟨h1, h2⟩ := skewDerivations_eq C i D
  rw [h1, h2]
  exact ⟨der_one C i, derRight_one C i⟩

/-- On products of two generators, for `j ≠ i`: `r_i (θ_j θ_i) = v ^ (i·j) θ_j` and
`r_i (θ_i θ_j) = θ_j`, while `r'_i (θ_j θ_i) = θ_j` and `r'_i (θ_i θ_j) = v ^ (i·j) θ_j`. -/
theorem skewDerivations_theta_mul_theta (i j : I) (h : j ≠ i) (D : SkewDerivations C i) :
    D.r (theta C j * theta C i) = ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.pairing i j) • theta C j ∧
      D.r (theta C i * theta C j) = theta C j ∧
      D.r' (theta C j * theta C i) = theta C j ∧
      D.r' (theta C i * theta C j) = ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.pairing i j) • theta C j := by
  classical
  obtain ⟨h1, h2⟩ := skewDerivations_eq C i D
  rw [h1, h2, inv_zpow']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [der_theta_mul, if_neg h, der_theta, if_pos rfl, mul_one, zero_add]
  · rw [der_theta_mul, if_pos rfl, der_theta, if_neg h, mul_zero, smul_zero, add_zero]
  · rw [derRight_mul, derRight_theta, if_neg h, zero_mul, derRight_theta, if_pos rfl, mul_one,
      zero_add]
  · rw [derRight_mul, derRight_theta, if_pos rfl, one_mul, derRight_theta, if_neg h, mul_zero,
      add_zero, twist_theta]

/-- On the square of a generator: `r_i (θ_i ^ 2) = r'_i (θ_i ^ 2) = (1 + v_i ^ 2) θ_i`. -/
theorem skewDerivations_theta_sq (i : I) (D : SkewDerivations C i) :
    D.r (theta C i ^ 2) = (1 + ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ 2) • theta C i ∧
      D.r' (theta C i ^ 2) = (1 + ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ 2) • theta C i := by
  classical
  obtain ⟨h1, h2⟩ := skewDerivations_eq C i D
  rw [h1, h2, ← zpow_neg_pairing_self]
  refine ⟨?_, ?_⟩
  · rw [sq, der_theta_mul, if_pos rfl, der_theta, if_pos rfl, mul_one, add_smul, one_smul]
  · rw [sq, derRight_mul, derRight_theta, if_pos rfl, one_mul, mul_one, twist_theta, add_smul,
      one_smul, add_comm]

/-- The maps `r_i` and `r'_j` commute. -/
theorem skewDerivations_comm (i j : I) (D : SkewDerivations C i) (D' : SkewDerivations C j)
    (x : LusztigAlgebraB C) : D.r (D'.r' x) = D'.r' (D.r x) := by
  rw [(skewDerivations_eq C i D).1, (skewDerivations_eq C j D').2]
  exact der_derRight_comm C i j x

/-- Both maps lower the weight by `i`: they send `f_(ν+i)` into `f_ν`. -/
theorem skewDerivations_weight (i : I) (D : SkewDerivations C i) (ν : I →₀ ℕ)
    (x : LusztigAlgebraB C)
    (hx : x ∈ LusztigAlgebraB.weightSpace C (ν + Finsupp.single i 1)) :
    D.r x ∈ LusztigAlgebraB.weightSpace C ν ∧ D.r' x ∈ LusztigAlgebraB.weightSpace C ν := by
  obtain ⟨h1, h2⟩ := skewDerivations_eq C i D
  rw [h1, h2]
  exact ⟨der_mem_weightSpace C i hx, derRight_mem_weightSpace C i hx⟩

/-- The adjunction with Lusztig's form: `(θ_i x, y) = (θ_i, θ_i) (x, r_i (y))` and
`(x θ_i, y) = (θ_i, θ_i) (x, r'_i (y))`, where `(θ_i, θ_i) = (1 - v_i ^ (-2))⁻¹`. -/
theorem skewDerivations_form (i : I) (D : SkewDerivations C i) (x y : LusztigAlgebraB C) :
    form C (theta C i * x) y =
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * form C x (D.r y) ∧
      form C (x * theta C i) y =
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * form C x (D.r' y) := by
  obtain ⟨h1, h2⟩ := skewDerivations_eq C i D
  rw [h1, h2]
  exact ⟨form_theta_mul C i x y, form_mul_theta C i x y⟩

/-- A homogeneous element of nonzero weight that is killed by every `r_i`, or by every `r'_i`, is
zero. -/
theorem eq_zero_of_skewDerivations_eq_zero (D : ∀ i, SkewDerivations C i) (ν : I →₀ ℕ)
    (hν : ν ≠ 0) (x : LusztigAlgebraB C) (hx : x ∈ LusztigAlgebraB.weightSpace C ν) :
    ((∀ i, (D i).r x = 0) → x = 0) ∧ ((∀ i, (D i).r' x = 0) → x = 0) := by
  refine ⟨fun h => eq_zero_of_der_eq_zero C (form_one_eq_zero_of_mem_weightSpace C hν hx)
    fun i => ?_, fun h => eq_zero_of_derRight_eq_zero_of_mem_weightSpace C hν hx fun i => ?_⟩
  · rw [← (skewDerivations_eq C i (D i)).1]
    exact h i
  · rw [← (skewDerivations_eq C i (D i)).2]
    exact h i

/-- The map `r_i` computes commutators in the quantum group.  In `U_q(𝔤)` over `ℚ(q)`, for every
noncommutative polynomial `P` in the generators `F_j`,
`E_i P - P E_i = (K_i (bar r_i bar) (P) - K_i⁻¹ r_i (P)) / (q_i - q_i⁻¹)`, where `r_i` on the free
algebra is `LusztigFree.der C i`, whose class is the first of the two skew derivations. -/
theorem skewDerivations_commutator {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) (i : I)
    (D : SkewDerivations C i) (P : FreeAlgebra (RatFunc ℚ) I) :
    Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i *
          FreeAlgebra.lift (RatFunc ℚ)
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) P -
        FreeAlgebra.lift (RatFunc ℚ)
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) P *
          Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (R.root i) *
            FreeAlgebra.lift (RatFunc ℚ)
              (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R)
              (LusztigFree.bar (LusztigFree.der C i (LusztigFree.bar P))) -
          Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (-R.root i) *
            FreeAlgebra.lift (RatFunc ℚ)
              (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R)
              (LusztigFree.der C i P)) ∧
    D.r (mk C P) = mk C (LusztigFree.der C i P) := by
  rw [(skewDerivations_eq C i D).1]
  exact ⟨Uq.E_mul_lift_F_sub R i P, der_mk C i P⟩

/-- In type `A₂` (the quantum group of `𝔰𝔩₃`, where `0·1 = -1`): `r_0 (θ_1 θ_0) = v⁻¹ θ_1` and
`r'_0 (θ_1 θ_0) = θ_1`, so `r_0 ≠ r'_0`. -/
theorem typeA_two_skewDerivations (D : SkewDerivations (CartanDatum.typeA 2) 0) :
    D.r (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) =
      (RatFunc.X : RatFunc ℚ) • theta (CartanDatum.typeA 2) 1 ∧
    D.r' (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) =
      theta (CartanDatum.typeA 2) 1 ∧
    D.r ≠ D.r' := by
  have h := skewDerivations_theta_mul_theta (CartanDatum.typeA 2) 0 1 (by decide) D
  rw [typeA_two_pairing_zero_one, zpow_neg, zpow_one, inv_inv] at h
  refine ⟨h.1, h.2.2.1, fun he => ?_⟩
  have h1 := h.1
  rw [he, h.2.2.1] at h1
  have h2 : ((RatFunc.X : RatFunc ℚ) - 1) • theta (CartanDatum.typeA 2) 1 = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact LusztigFree.X_pow_ne_one one_ne_zero (by rw [pow_one]; exact sub_eq_zero.mp h3)
  · exact theta_ne_zero (CartanDatum.typeA 2) 1 h3

/-- In rank one (the quantum group of `𝔰𝔩₂`, where `v_0 = v`):
`r_0 (θ ^ 3) = r'_0 (θ ^ 3) = (1 + v ^ 2 + v ^ 4) θ ^ 2`. -/
theorem typeA_one_skewDerivations_theta_cube (D : SkewDerivations (CartanDatum.typeA 1) 0) :
    D.r (theta (CartanDatum.typeA 1) 0 ^ 3) =
        (1 + (RatFunc.X : RatFunc ℚ)⁻¹ ^ 2 + (RatFunc.X : RatFunc ℚ)⁻¹ ^ 4) •
          theta (CartanDatum.typeA 1) 0 ^ 2 ∧
      D.r' (theta (CartanDatum.typeA 1) 0 ^ 3) =
        (1 + (RatFunc.X : RatFunc ℚ)⁻¹ ^ 2 + (RatFunc.X : RatFunc ℚ)⁻¹ ^ 4) •
          theta (CartanDatum.typeA 1) 0 ^ 2 := by
  have hs : ∑ s ∈ Finset.range 3,
      ((RatFunc.X : RatFunc ℚ) ^ (-(CartanDatum.typeA 1).pairing 0 0)) ^ s =
      1 + (RatFunc.X : RatFunc ℚ)⁻¹ ^ 2 + (RatFunc.X : RatFunc ℚ)⁻¹ ^ 4 := by
    have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
    rw [zpow_neg_pairing_self, hd, pow_one, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, ← pow_mul]
  obtain ⟨h1, h2⟩ := skewDerivations_eq (CartanDatum.typeA 1) 0 D
  rw [h1, h2]
  refine ⟨?_, ?_⟩
  · rw [der_theta_pow, hs]
  · rw [derRight_theta_pow_self, hs]

end SkewDerivationSanity

end QuantumGroup
