/-
Tests for the q-Shapovalov form of the integrable highest weight modules of a quantum group.
-/
import Canon.QuantumGroup.Shapovalov
import Canon.Lemmas.FurtherTheory.Shapovalov.LatticeForm
import Canon.Lemmas.QuantumGroup.IntegrableLattice
import Canon.Lemmas.QuantumGroup.ShapovalovNondegenerate
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.ShapovalovIntegral
import Canon.Lemmas.QuantumGroup.TorusRep
import Canon.Lemmas.Crystal.WeightLatticeSl2

/-!
# Tests for `IntegrableModule.shapovalov`

The q-Shapovalov form `IntegrableModule.shapovalov W lam hlam` of `V(lam)` is the form
`IntegrableModule.Carrier.shapovalov C n` of the space of the module, for `n i = ⟨h_i, lam⟩`
(`lattice_shapovalov_eq`).  The tests of the first sections are stated for every family `n` of
exponents; the last section states the main ones for a weight lattice `W` and a dominant weight
`lam`, with the action of the quantum group with torus `P*`.

In the first sections, `v_λ = IntegrableModule.RootForm.vector C n` is the highest weight vector
of `V(λ) = IntegrableModule.RootForm C n`, the generators act by `E_i = opE C n i`,
`F_i = opF C n i`, `K_i = opK C n i`, `K_i⁻¹ = opKInv C n i`, and `q_i = q ^ d i`.

* The q-Shapovalov form has the defining properties, and a form that has them is the
  q-Shapovalov form; the zero form and twice the q-Shapovalov form do not have them.
* The form takes the value `1` at `(v_λ, v_λ)`, is antilinear in the first variable and linear
  in the second (`⟨q • v_λ, v_λ⟩ = q⁻¹` and `⟨v_λ, q • v_λ⟩ = q`), and the generators have the
  adjoints `F_i ↦ q_i⁻¹ K_i E_i`, `E_i ↦ q_i⁻¹ K_i⁻¹ F_i`, `K_i ↦ K_i⁻¹`, `K_i⁻¹ ↦ K_i`; the
  operator `K_i⁻¹` is the inverse of `K_i`.
* For the module structure of `V(λ)` over the quantum group, `⟨u x, y⟩ = ⟨x, τ(u) y⟩` for the
  generators `u = F_i`, `E_i`, `K_μ` with `μ` in the root lattice, where
  `τ(F_i) = q_i⁻¹ K_(α_i) E_i`, `τ(E_i) = q_i⁻¹ K_(-α_i) F_i` and `τ(K_μ) = K_(-μ)`.
* The generators, as the form sees them: `⟨x, E_i v_λ⟩ = 0`, `⟨v_λ, K_i v_λ⟩ = q_i ^ (n i)`,
  `K_i` multiplies the vectors of weight `λ - ν` by `q_i ^ ⟨h_i, λ - ν⟩`,
  `⟨v_λ, E_i F_i v_λ⟩ = [n i]_i`, and the commutator of `E_i` and `F_j` is
  `δ_ij (K_i - K_i⁻¹) / (q_i - q_i⁻¹)`.
* Values: `⟨v_λ, y⟩` is the coefficient of `v_λ` in `y`, `⟨x, v_λ⟩` is the bar of the coefficient
  of `v_λ` in `x`, weight spaces are orthogonal, and
  `⟨F_i v_λ, F_i v_λ⟩ = 1 + q_i² + ⋯ + q_i^(2 (n i - 1))`; for `𝔰𝔩₂` this is `1` on `V(1)` and
  `1 + q²` on `V(2)`.  For `λ = 0` the form is `⟨x, y⟩ = bar (c x) * c y` with `c` the
  coefficient of `v_λ`.  On the string of `α_i`,
  `⟨F_i ^ k v_λ, F_i ^ k v_λ⟩ = ∏_{s < k} q_i ^ (n i - 2 s - 1) [s + 1]_i [n i - s]_i`; for two
  simple roots `⟨F_i F_j v_λ, F_j F_i v_λ⟩ = q_i⁻¹ q ^ (d_i n_i - i·j) [n i]_i ⟨F_j v_λ, F_j v_λ⟩`,
  and on the adjoint module of `𝔰𝔩₃` the vectors `F_1 F_2 v`, `F_2 F_1 v` have the Gram matrix
  with entries `1 + q²` and `q`.
* A datum that is not simply laced: in type `B₂`, where the second simple root is long,
  `q_2 = q²` and `1 · 2 = -2`, `⟨F_2 v, F_2 v⟩ = 1 + q⁴` when `⟨h_2, λ⟩ = 2`, and
  `⟨F_1 F_2 v, F_2 F_1 v⟩ = q²` when `⟨h_1, λ⟩ = ⟨h_2, λ⟩ = 1`.
* Nondegeneracy, for every Cartan datum and every dominant weight: the form is nondegenerate on
  each weight space and on `V(λ)`, in both variables; `⟨F_i ^ k v_λ, F_i ^ k v_λ⟩ ≠ 0` for
  `k ≤ n i`, and on the module `V(2)` of `𝔰𝔩₂`, `⟨F² v, F² v⟩ = (q + q⁻¹)²`.
* The form is `⟨x, y⟩ = (bar x, y)` for the polarization `( , )` of `V(λ)`, and differs from the
  polarization, which is bilinear.
* On the vectors `F_{i_1} ⋯ F_{i_r} v_λ`, which span `V(λ)`, the form is symmetric:
  `⟨x, y⟩ = ⟨y, x⟩`; it is not symmetric on `V(λ)`, where `⟨q v_λ, v_λ⟩ ≠ ⟨v_λ, q v_λ⟩`.
* The antiautomorphism `τ` cannot change sides: `⟨x, F_i y⟩ = ⟨τ(F_i) x, y⟩` fails for
  `x = F_i v_λ`, `y = v_λ` when `n i ≥ 2`.
* On Lusztig's integral form `V_A(λ) = U_A⁻ • v_λ`, `A = ℤ[q, q⁻¹]`, the form takes values in
  `ℤ[q, q⁻¹]`.
* At `q = 1` the value `⟨F_i v_λ, F_i v_λ⟩` specializes to `n i = ⟨h_i, λ⟩`.
* For a weight lattice `W` and a dominant weight `lam`: `⟨v_λ, v_λ⟩ = 1` and
  `⟨u x, y⟩ = ⟨x, τ(u) y⟩` for the generators `u = F_i`, `E_i` and `q ^ h`, `h` in `P*`, of the
  quantum group with torus `P*`, and the form is the only one with these properties; it is
  antilinear in the first variable and linear in the second, nondegenerate, takes values in
  `ℤ[q, q⁻¹]` on Lusztig's integral form `V_λ^ℤ = U_q^ℤ(𝔤) v_λ`, its restriction to `V_λ^ℤ` is
  the only form there with these properties (`lattice_existsUnique_restriction`), and
  `⟨F_i v_λ, F_i v_λ⟩ = 1 + q_i² + ⋯ + q_i^(2 (⟨h_i, lam⟩ - 1))`; on `V(2)` for `𝔰𝔩₂` with the
  weight lattice `ℤ`, `⟨F v, F v⟩ = 1 + q²`.
-/

namespace QuantumGroup.ShapovalovSanity

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-! ### The forms with the defining properties -/

/-- The q-Shapovalov form has its defining properties. -/
theorem isShapovalov_shapovalov :
    IntegrableModule.Carrier.IsShapovalov C n (IntegrableModule.Carrier.shapovalov C n) :=
  IntegrableModule.RootForm.isShapovalov_shapovalov C n

/-- A form with the defining properties is the q-Shapovalov form. -/
theorem eq_shapovalov_of_isShapovalov
    {B : IntegrableModule.RootForm C n →ₛₗ[ratFuncBar] IntegrableModule.RootForm C n →ₗ[RatFunc ℚ]
        RatFunc ℚ}
    (h : IntegrableModule.Carrier.IsShapovalov C n B) : B = IntegrableModule.Carrier.shapovalov C n
        :=
  IntegrableModule.RootForm.eq_shapovalov C n h

/-- The zero form does not have the defining properties. -/
theorem not_isShapovalov_zero : ¬ IntegrableModule.Carrier.IsShapovalov C n 0 := by
  intro h
  have h1 := h.1
  rw [LinearMap.zero_apply, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- Twice the q-Shapovalov form does not have the defining properties. -/
theorem not_isShapovalov_two_smul :
    ¬ IntegrableModule.Carrier.IsShapovalov C n ((2 : RatFunc ℚ) •
        IntegrableModule.Carrier.shapovalov C n) := by
  intro h
  have h1 := h.1
  rw [LinearMap.smul_apply, LinearMap.smul_apply, IntegrableModule.RootForm.shapovalov_vector,
    smul_eq_mul, mul_one] at h1
  norm_num at h1

/-! ### The defining properties -/

/-- `⟨v_λ, v_λ⟩ = 1`. -/
theorem shapovalov_vector :
    IntegrableModule.Carrier.shapovalov C n (IntegrableModule.RootForm.vector C n)
        (IntegrableModule.RootForm.vector C n) =
      1 :=
  IntegrableModule.RootForm.shapovalov_vector C n

/-- `⟨F_i x, y⟩ = ⟨x, q_i⁻¹ K_i E_i y⟩`. -/
theorem shapovalov_opF (i : I) (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n (IntegrableModule.opF C n i x) y =
      IntegrableModule.Carrier.shapovalov C n x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        IntegrableModule.opK C n i (IntegrableModule.opE C n i y)) :=
  IntegrableModule.RootForm.shapovalov_opF C n i x y

/-- `⟨E_i x, y⟩ = ⟨x, q_i⁻¹ K_i⁻¹ F_i y⟩`. -/
theorem shapovalov_opE (i : I) (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n (IntegrableModule.opE C n i x) y =
      IntegrableModule.Carrier.shapovalov C n x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        IntegrableModule.opKInv C n i (IntegrableModule.opF C n i y)) :=
  IntegrableModule.RootForm.shapovalov_opE C n i x y

/-- `⟨K_i x, y⟩ = ⟨x, K_i⁻¹ y⟩`. -/
theorem shapovalov_opK (i : I) (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n (IntegrableModule.opK C n i x) y =
      IntegrableModule.Carrier.shapovalov C n x (IntegrableModule.opKInv C n i y) :=
  IntegrableModule.RootForm.shapovalov_opK C n i x y

/-- `⟨K_i⁻¹ x, y⟩ = ⟨x, K_i y⟩`. -/
theorem shapovalov_opKInv (i : I) (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n (IntegrableModule.opKInv C n i x) y =
      IntegrableModule.Carrier.shapovalov C n x (IntegrableModule.opK C n i y) :=
  IntegrableModule.RootForm.shapovalov_opKInv C n i x y

/-- The form is antilinear in the first variable: `⟨a • x, y⟩ = bar a * ⟨x, y⟩`. -/
theorem shapovalov_smul_left (a : RatFunc ℚ) (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n (a • x) y =
      ratFuncBar a * IntegrableModule.Carrier.shapovalov C n x y :=
  IntegrableModule.RootForm.shapovalov_smul_left C n a x y

/-- The form is linear in the second variable: `⟨x, a • y⟩ = a * ⟨x, y⟩`. -/
theorem shapovalov_smul_right (a : RatFunc ℚ) (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n x (a • y) = a * IntegrableModule.Carrier.shapovalov C n
        x y :=
  IntegrableModule.RootForm.shapovalov_smul_right C n a x y

/-- The operator `K_i⁻¹` of the adjoints is the inverse of `K_i`, as the form sees it:
`⟨K_i⁻¹ K_i x, y⟩ = ⟨x, y⟩`. -/
theorem shapovalov_opKInv_opK (i : I) (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n
        (IntegrableModule.opKInv C n i (IntegrableModule.opK C n i x)) y =
      IntegrableModule.Carrier.shapovalov C n x y := by
  rw [IntegrableModule.opKInv_opK]

/-- `⟨K_i K_i⁻¹ x, y⟩ = ⟨x, y⟩`. -/
theorem shapovalov_opK_opKInv (i : I) (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n
        (IntegrableModule.opK C n i (IntegrableModule.opKInv C n i x)) y =
      IntegrableModule.Carrier.shapovalov C n x y := by
  rw [IntegrableModule.RootForm.opK_opKInv]

/-! ### The generators of the quantum group -/

/-- For the action of the quantum group on `V(λ)`: `⟨F_i x, y⟩ = ⟨x, τ(F_i) y⟩` with
`τ(F_i) = q_i⁻¹ K_(α_i) E_i`. -/
theorem shapovalov_F_smul (i : I) (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i • x) y =
      IntegrableModule.Carrier.shapovalov C n x
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) *
            Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i)) • y) :=
  IntegrableModule.RootForm.shapovalov_F_smul C n i x y

/-- For the action of the quantum group on `V(λ)`: `⟨E_i x, y⟩ = ⟨x, τ(E_i) y⟩` with
`τ(E_i) = q_i⁻¹ K_(-α_i) F_i`. -/
theorem shapovalov_E_smul (i : I) (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n
        (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i • x) y =
      IntegrableModule.Carrier.shapovalov C n x
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) *
            Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i)) • y) :=
  IntegrableModule.RootForm.shapovalov_E_smul C n i x y

/-- For the action of the quantum group on `V(λ)`: `⟨K_μ x, y⟩ = ⟨x, τ(K_μ) y⟩` with
`τ(K_μ) = K_(-μ)`, for every `μ` in the root lattice. -/
theorem shapovalov_K_smul (μ : I →₀ ℤ) (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) μ • x) y =
      IntegrableModule.Carrier.shapovalov C n x
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (-μ) • y) :=
  IntegrableModule.RootForm.shapovalov_K_smul C n μ x y

/-! ### The generators, as the form sees them -/

/-- `E_i` kills the highest weight vector: `⟨x, E_i v_λ⟩ = 0`. -/
theorem shapovalov_opE_vector (i : I) (x : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n x
      (IntegrableModule.opE C n i (IntegrableModule.RootForm.vector C n)) = 0 := by
  rw [IntegrableModule.opE_vector, map_zero]

/-- `K_i v_λ = q_i ^ (n i) • v_λ`: `⟨v_λ, K_i v_λ⟩ = q_i ^ (n i)`. -/
theorem shapovalov_vector_opK (i : I) :
    IntegrableModule.Carrier.shapovalov C n (IntegrableModule.RootForm.vector C n)
        (IntegrableModule.opK C n i (IntegrableModule.RootForm.vector C n)) =
      (RatFunc.X : RatFunc ℚ) ^ (C.d i * n i) := by
  rw [IntegrableModule.opK_vector, map_smul, smul_eq_mul,
      IntegrableModule.RootForm.shapovalov_vector,
    mul_one]

/-- `⟨v_λ, K_i⁻¹ v_λ⟩ = q_i ^ (-(n i))`. -/
theorem shapovalov_vector_opKInv (i : I) :
    IntegrableModule.Carrier.shapovalov C n (IntegrableModule.RootForm.vector C n)
        (IntegrableModule.opKInv C n i (IntegrableModule.RootForm.vector C n)) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i))⁻¹ := by
  rw [← IntegrableModule.RootForm.shapovalov_opK, IntegrableModule.opK_vector,
    IntegrableModule.RootForm.shapovalov_smul_left, IntegrableModule.RootForm.shapovalov_vector,
        mul_one, map_pow,
    ratFuncBar_X, inv_pow]

/-- `K_i` multiplies the vectors of weight `λ - ν` by `q ^ (d_i n_i - i·ν)`, the power
`q_i ^ ⟨h_i, λ - ν⟩` of `q_i`: `⟨x, K_i y⟩ = q ^ (d_i n_i - i·ν) ⟨x, y⟩` for such `y`. -/
theorem shapovalov_opK_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {y : IntegrableModule.RootForm C n}
    (hy : y ∈ IntegrableModule.RootForm.weightSpace C n ν) (x : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n x (IntegrableModule.opK C n i y) =
      (RatFunc.X : RatFunc ℚ) ^
          ((C.d i : ℤ) * n i - ν.sum fun j k => (k : ℤ) * C.pairing i j) *
        IntegrableModule.Carrier.shapovalov C n x y := by
  rw [IntegrableModule.opK_of_mem_weightSpace C n i hy, map_smul, smul_eq_mul]

/-- `E_i F_i v_λ = [n i]_i • v_λ`:
`⟨v_λ, E_i F_i v_λ⟩ = (q_i ^ (n i) - q_i ^ (-(n i))) / (q_i - q_i⁻¹)`. -/
theorem shapovalov_vector_opE_opF (i : I) :
    IntegrableModule.Carrier.shapovalov C n (IntegrableModule.RootForm.vector C n)
        (IntegrableModule.opE C n i
          (IntegrableModule.opF C n i (IntegrableModule.RootForm.vector C n))) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i))⁻¹) := by
  rw [IntegrableModule.RootForm.opE_opF_vector, map_smul, smul_eq_mul,
    IntegrableModule.RootForm.shapovalov_vector, mul_one]

/-- The commutator of `E_i` and `F_i` is `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)`:
`⟨x, E_i F_i y⟩ - ⟨x, F_i E_i y⟩ = (⟨x, K_i y⟩ - ⟨x, K_i⁻¹ y⟩) / (q_i - q_i⁻¹)`. -/
theorem shapovalov_opE_opF_sub (i : I) (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n x
          (IntegrableModule.opE C n i (IntegrableModule.opF C n i y)) -
        IntegrableModule.Carrier.shapovalov C n x
          (IntegrableModule.opF C n i (IntegrableModule.opE C n i y)) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        (IntegrableModule.Carrier.shapovalov C n x (IntegrableModule.opK C n i y) -
          IntegrableModule.Carrier.shapovalov C n x (IntegrableModule.opKInv C n i y)) := by
  rw [← map_sub, IntegrableModule.opE_opF_sub_eq, map_smul, smul_eq_mul, map_sub]

/-- `E_i` and `F_j` commute for `j ≠ i`: `⟨x, E_i F_j y⟩ = ⟨x, F_j E_i y⟩`. -/
theorem shapovalov_opE_opF_of_ne {i j : I} (h : j ≠ i) (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n x
        (IntegrableModule.opE C n i (IntegrableModule.opF C n j y)) =
      IntegrableModule.Carrier.shapovalov C n x
        (IntegrableModule.opF C n j (IntegrableModule.opE C n i y)) := by
  rw [IntegrableModule.opE_opF_of_ne C n h]

/-! ### Values -/

/-- `⟨q • v_λ, v_λ⟩ = q⁻¹`. -/
theorem shapovalov_X_smul_vector_left :
    IntegrableModule.Carrier.shapovalov C n ((RatFunc.X : RatFunc ℚ) •
        IntegrableModule.RootForm.vector C n)
      (IntegrableModule.RootForm.vector C n) = (RatFunc.X : RatFunc ℚ)⁻¹ := by
  rw [IntegrableModule.RootForm.shapovalov_smul_left, IntegrableModule.RootForm.shapovalov_vector,
      mul_one,
    ratFuncBar_X]

/-- `⟨v_λ, q • v_λ⟩ = q`. -/
theorem shapovalov_X_smul_vector_right :
    IntegrableModule.Carrier.shapovalov C n (IntegrableModule.RootForm.vector C n)
      ((RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.vector C n) = (RatFunc.X : RatFunc ℚ) :=
          by
  rw [IntegrableModule.RootForm.shapovalov_smul_right, IntegrableModule.RootForm.shapovalov_vector,
      mul_one]

/-- `⟨v_λ, y⟩` is the coefficient of `v_λ` in `y`. -/
theorem shapovalov_vector_left (y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n (IntegrableModule.RootForm.vector C n) y =
      IntegrableModule.counit C n y :=
  IntegrableModule.RootForm.shapovalov_vector_left C n y

/-- `⟨x, v_λ⟩` is the bar of the coefficient of `v_λ` in `x`. -/
theorem shapovalov_vector_right (x : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n x (IntegrableModule.RootForm.vector C n) =
      ratFuncBar (IntegrableModule.counit C n x) :=
  IntegrableModule.RootForm.shapovalov_vector_right C n x

/-- Vectors of different weights are orthogonal. -/
theorem shapovalov_eq_zero_of_mem_weightSpace {ν ν' : I →₀ ℕ} {x y : IntegrableModule.RootForm C n}
    (hx : x ∈ IntegrableModule.RootForm.weightSpace C n ν) (hy : y ∈
        IntegrableModule.RootForm.weightSpace C n ν')
    (h : ν ≠ ν') : IntegrableModule.Carrier.shapovalov C n x y = 0 :=
  IntegrableModule.RootForm.shapovalov_eq_zero_of_mem_weightSpace C n hx hy h

/-- `⟨F_i v_λ, v_λ⟩ = 0`. -/
theorem shapovalov_opF_vector_vector (i : I) :
    IntegrableModule.Carrier.shapovalov C n (IntegrableModule.opF C n i
        (IntegrableModule.RootForm.vector C n))
      (IntegrableModule.RootForm.vector C n) = 0 := by
  rw [IntegrableModule.RootForm.shapovalov_opF, IntegrableModule.opE_vector, map_zero, smul_zero,
      map_zero]

/-- `⟨F_i v_λ, F_i v_λ⟩ ≠ 0` when `n i ≥ 1`. -/
theorem shapovalov_opF_vector_ne_zero {i : I} (hi : 1 ≤ n i) :
    IntegrableModule.Carrier.shapovalov C n (IntegrableModule.opF C n i
        (IntegrableModule.RootForm.vector C n))
      (IntegrableModule.opF C n i (IntegrableModule.RootForm.vector C n)) ≠ 0 := by
  rw [IntegrableModule.RootForm.shapovalov_opF_vector]
  intro h
  have h1 := mul_geom_sum (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) (n i)
  have h2 : ∑ k ∈ Finset.range (n i), (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) ^ k = 0 := by
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => (pow_mul _ _ _).symm
  rw [h2, mul_zero, eq_comm, sub_eq_zero, ← pow_mul, ← pow_mul] at h1
  exact LusztigFree.X_pow_ne_one
    (Nat.mul_ne_zero (C.d_pos i).ne'
      (Nat.mul_ne_zero two_ne_zero (Nat.one_le_iff_ne_zero.mp hi))) h1

/-- `⟨F_i v_λ, F_i v_λ⟩ = 1 + q_i² + ⋯ + q_i^(2 (n i - 1))`. -/
theorem shapovalov_opF_vector (i : I) :
    IntegrableModule.Carrier.shapovalov C n (IntegrableModule.opF C n i
        (IntegrableModule.RootForm.vector C n))
      (IntegrableModule.opF C n i (IntegrableModule.RootForm.vector C n)) =
      ∑ k ∈ Finset.range (n i), ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * k) :=
  IntegrableModule.RootForm.shapovalov_opF_vector C n i

/-- On the module `V(1)` of `𝔰𝔩₂`: `⟨F v, F v⟩ = 1`. -/
theorem shapovalov_opF_vector_sl2_one :
    IntegrableModule.Carrier.shapovalov (CartanDatum.typeA 1) (fun _ => 1)
      (IntegrableModule.opF (CartanDatum.typeA 1) (fun _ => 1) 0
        (IntegrableModule.RootForm.vector (CartanDatum.typeA 1) (fun _ => 1)))
      (IntegrableModule.opF (CartanDatum.typeA 1) (fun _ => 1) 0
        (IntegrableModule.RootForm.vector (CartanDatum.typeA 1) (fun _ => 1))) = 1 := by
  rw [IntegrableModule.RootForm.shapovalov_opF_vector]
  simp

/-- On the module `V(2)` of `𝔰𝔩₂`: `⟨F v, F v⟩ = 1 + q²`. -/
theorem shapovalov_opF_vector_sl2_two :
    IntegrableModule.Carrier.shapovalov (CartanDatum.typeA 1) (fun _ => 2)
      (IntegrableModule.opF (CartanDatum.typeA 1) (fun _ => 2) 0
        (IntegrableModule.RootForm.vector (CartanDatum.typeA 1) (fun _ => 2)))
      (IntegrableModule.opF (CartanDatum.typeA 1) (fun _ => 2) 0
        (IntegrableModule.RootForm.vector (CartanDatum.typeA 1) (fun _ => 2))) =
      1 + (RatFunc.X : RatFunc ℚ) ^ 2 := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [IntegrableModule.RootForm.shapovalov_opF_vector, hd]
  simp [Finset.sum_range_succ]

/-- For `λ = 0` the form is `⟨x, y⟩ = bar (c x) * c y`, with `c` the coefficient of `v_λ`. -/
theorem shapovalov_of_eq_zero (hn : ∀ i, n i = 0) (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n x y =
      ratFuncBar (IntegrableModule.counit C n x) * IntegrableModule.counit C n y :=
  IntegrableModule.RootForm.shapovalov_of_eq_zero C n hn x y

/-- The form on the string of `α_i` through the highest weight vector:
`⟨F_i ^ k v_λ, F_i ^ k v_λ⟩ = ∏_{s < k} q_i ^ (n i - 2 s - 1) [s + 1]_i [n i - s]_i`. -/
theorem shapovalov_opF_pow_vector (i : I) (k : ℕ) :
    IntegrableModule.Carrier.shapovalov C n
        ((IntegrableModule.opF C n i ^ k) (IntegrableModule.RootForm.vector C n))
        ((IntegrableModule.opF C n i ^ k) (IntegrableModule.RootForm.vector C n)) =
      ∏ s ∈ Finset.range k,
        (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
            ((n i : ℤ) - 2 * s - 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
          (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((s : ℤ) + 1) *
            qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              ((n i : ℤ) - s)) :=
  IntegrableModule.RootForm.shapovalov_opF_pow_vector C n i k

/-- Two simple roots `i ≠ j`, in the two orders:
`⟨F_i F_j v_λ, F_j F_i v_λ⟩ = q_i⁻¹ q ^ (d_i n_i - i·j) [n i]_i ⟨F_j v_λ, F_j v_λ⟩`. -/
theorem shapovalov_opF_opF_vector_of_ne {i j : I} (h : j ≠ i) :
    IntegrableModule.Carrier.shapovalov C n
        (IntegrableModule.opF C n i (IntegrableModule.opF C n j (IntegrableModule.RootForm.vector C
            n)))
        (IntegrableModule.opF C n j
          (IntegrableModule.opF C n i (IntegrableModule.RootForm.vector C n))) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ *
        (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * n i - C.pairing i j) *
        (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i) -
            ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i))⁻¹))) *
        ∑ k ∈ Finset.range (n j), ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ (2 * k) :=
  IntegrableModule.RootForm.shapovalov_opF_opF_vector_of_ne C n h

/-- On the adjoint module of `𝔰𝔩₃`: `⟨F_1 F_2 v, F_2 F_1 v⟩ = q`. -/
theorem shapovalov_opF_opF_vector_sl3 :
    IntegrableModule.Carrier.shapovalov (CartanDatum.typeA 2) (fun _ => 1)
        (IntegrableModule.opF (CartanDatum.typeA 2) (fun _ => 1) 0
          (IntegrableModule.opF (CartanDatum.typeA 2) (fun _ => 1) 1
            (IntegrableModule.RootForm.vector (CartanDatum.typeA 2) (fun _ => 1))))
        (IntegrableModule.opF (CartanDatum.typeA 2) (fun _ => 1) 1
          (IntegrableModule.opF (CartanDatum.typeA 2) (fun _ => 1) 0
            (IntegrableModule.RootForm.vector (CartanDatum.typeA 2) (fun _ => 1)))) =
      (RatFunc.X : RatFunc ℚ) := by
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  have hd1 : (CartanDatum.typeA 2).d 1 = 1 := rfl
  have hp : (CartanDatum.typeA 2).pairing 0 1 = -1 := by decide
  have hX : (RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹ ≠ 0 := by
    intro h
    have h1 : (RatFunc.X : RatFunc ℚ) ^ 2 = 1 := by
      have h2 := sub_eq_zero.mp h
      rw [sq]
      nth_rewrite 2 [h2]
      exact mul_inv_cancel₀ RatFunc.X_ne_zero
    exact LusztigFree.X_pow_ne_one two_ne_zero h1
  rw [IntegrableModule.RootForm.shapovalov_opF_opF_vector_of_ne _ _ (by decide), hd, hd1, hp]
  simp only [pow_one, Nat.cast_one, mul_one, sub_neg_eq_add, Finset.range_one,
    Finset.sum_singleton, mul_zero, pow_zero]
  rw [inv_mul_cancel₀ hX, mul_one, show ((1 : ℤ) + 1) = 2 from rfl, zpow_ofNat, sq, ← mul_assoc,
    inv_mul_cancel₀ RatFunc.X_ne_zero, one_mul]

/-- On the adjoint module of `𝔰𝔩₃`: `⟨F_1 F_2 v, F_1 F_2 v⟩ = 1 + q²`. -/
theorem shapovalov_opF_opF_vector_self_sl3 :
    IntegrableModule.Carrier.shapovalov (CartanDatum.typeA 2) (fun _ => 1)
        (IntegrableModule.opF (CartanDatum.typeA 2) (fun _ => 1) 0
          (IntegrableModule.opF (CartanDatum.typeA 2) (fun _ => 1) 1
            (IntegrableModule.RootForm.vector (CartanDatum.typeA 2) (fun _ => 1))))
        (IntegrableModule.opF (CartanDatum.typeA 2) (fun _ => 1) 0
          (IntegrableModule.opF (CartanDatum.typeA 2) (fun _ => 1) 1
            (IntegrableModule.RootForm.vector (CartanDatum.typeA 2) (fun _ => 1)))) =
      1 + (RatFunc.X : RatFunc ℚ) ^ 2 := by
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  have hd1 : (CartanDatum.typeA 2).d 1 = 1 := rfl
  have hp : (CartanDatum.typeA 2).pairing 0 1 = -1 := by decide
  have hX0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hX : (RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹ ≠ 0 := by
    intro h
    have h1 : (RatFunc.X : RatFunc ℚ) ^ 2 = 1 := by
      have h2 := sub_eq_zero.mp h
      rw [sq]
      nth_rewrite 2 [h2]
      exact mul_inv_cancel₀ hX0
    exact LusztigFree.X_pow_ne_one two_ne_zero h1
  have key : ((RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹)⁻¹ *
      ((RatFunc.X : RatFunc ℚ) ^ 2 - ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) =
      (RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul₀ hX]
    field_simp
    ring
  rw [IntegrableModule.RootForm.shapovalov_opF_opF_vector_self_of_ne _ _ (by decide), hd, hd1, hp]
  simp only [pow_one, Nat.cast_one, mul_one, sub_neg_eq_add, Finset.range_one,
    Finset.sum_singleton, mul_zero, pow_zero]
  rw [show ((1 : ℤ) + 1) = 2 from rfl, zpow_ofNat, key]
  field_simp
  ring

/-! ### A datum that is not simply laced -/

/-- In type `B₂`, where the second simple root is long and `q_2 = q²`: on the module with
`⟨h_1, λ⟩ = 1`, `⟨h_2, λ⟩ = 2`, `⟨F_2 v, F_2 v⟩ = 1 + q⁴` and `⟨F_1 v, F_1 v⟩ = 1`. -/
theorem shapovalov_opF_vector_b2 :
    IntegrableModule.Carrier.shapovalov CartanDatum.typeB2 ![1, 2]
        (IntegrableModule.opF CartanDatum.typeB2 ![1, 2] 1
          (IntegrableModule.RootForm.vector CartanDatum.typeB2 ![1, 2]))
        (IntegrableModule.opF CartanDatum.typeB2 ![1, 2] 1
          (IntegrableModule.RootForm.vector CartanDatum.typeB2 ![1, 2])) =
      1 + (RatFunc.X : RatFunc ℚ) ^ 4 ∧
    IntegrableModule.Carrier.shapovalov CartanDatum.typeB2 ![1, 2]
        (IntegrableModule.opF CartanDatum.typeB2 ![1, 2] 0
          (IntegrableModule.RootForm.vector CartanDatum.typeB2 ![1, 2]))
        (IntegrableModule.opF CartanDatum.typeB2 ![1, 2] 0
          (IntegrableModule.RootForm.vector CartanDatum.typeB2 ![1, 2])) = 1 := by
  have hd0 : CartanDatum.typeB2.d 0 = 1 := rfl
  have hd1 : CartanDatum.typeB2.d 1 = 2 := rfl
  constructor
  · rw [IntegrableModule.RootForm.shapovalov_opF_vector, hd1]
    simp [Finset.sum_range_succ]
    ring
  · rw [IntegrableModule.RootForm.shapovalov_opF_vector, hd0]
    simp

/-- In type `B₂`, where `1 · 2 = -2`: on the module with `⟨h_1, λ⟩ = ⟨h_2, λ⟩ = 1`,
`⟨F_1 F_2 v, F_2 F_1 v⟩ = q²`; for `𝔰𝔩₃`, where `1 · 2 = -1`, the value is `q`. -/
theorem shapovalov_opF_opF_vector_b2 :
    IntegrableModule.Carrier.shapovalov CartanDatum.typeB2 (fun _ => 1)
        (IntegrableModule.opF CartanDatum.typeB2 (fun _ => 1) 0
          (IntegrableModule.opF CartanDatum.typeB2 (fun _ => 1) 1
            (IntegrableModule.RootForm.vector CartanDatum.typeB2 (fun _ => 1))))
        (IntegrableModule.opF CartanDatum.typeB2 (fun _ => 1) 1
          (IntegrableModule.opF CartanDatum.typeB2 (fun _ => 1) 0
            (IntegrableModule.RootForm.vector CartanDatum.typeB2 (fun _ => 1)))) =
      (RatFunc.X : RatFunc ℚ) ^ 2 := by
  have hd : CartanDatum.typeB2.d 0 = 1 := rfl
  have hd1 : CartanDatum.typeB2.d 1 = 2 := rfl
  have hp : CartanDatum.typeB2.pairing 0 1 = -2 := by decide
  have hX : (RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹ ≠ 0 := by
    intro h
    have h1 : (RatFunc.X : RatFunc ℚ) ^ 2 = 1 := by
      have h2 := sub_eq_zero.mp h
      rw [sq]
      nth_rewrite 2 [h2]
      exact mul_inv_cancel₀ RatFunc.X_ne_zero
    exact LusztigFree.X_pow_ne_one two_ne_zero h1
  rw [IntegrableModule.RootForm.shapovalov_opF_opF_vector_of_ne _ _ (by decide), hd, hd1, hp]
  simp only [pow_one, Nat.cast_one, mul_one, sub_neg_eq_add, Finset.range_one,
    Finset.sum_singleton, mul_zero, pow_zero]
  rw [inv_mul_cancel₀ hX, mul_one, show ((1 : ℤ) + 2) = 3 from rfl, zpow_ofNat, pow_succ,
    mul_comm, mul_assoc, mul_inv_cancel₀ RatFunc.X_ne_zero, mul_one]

/-! ### Nondegeneracy -/

/-- `⟨F_i ^ k v_λ, F_i ^ k v_λ⟩ ≠ 0` for `k ≤ n i`. -/
theorem shapovalov_opF_pow_vector_ne_zero (i : I) {k : ℕ} (hk : k ≤ n i) :
    IntegrableModule.Carrier.shapovalov C n
      ((IntegrableModule.opF C n i ^ k) (IntegrableModule.RootForm.vector C n))
      ((IntegrableModule.opF C n i ^ k) (IntegrableModule.RootForm.vector C n)) ≠ 0 :=
  IntegrableModule.RootForm.shapovalov_opF_pow_vector_ne_zero C n i hk

/-- The form is nondegenerate on every weight space: a vector of weight `λ - ξ` orthogonal to
all vectors of the same weight is zero. -/
theorem eq_zero_of_shapovalov_eq_zero_of_mem_weightSpace {ξ : I →₀ ℕ}
    {x : IntegrableModule.RootForm C n} (hx : x ∈ IntegrableModule.RootForm.weightSpace C n ξ)
    (h : ∀ y ∈ IntegrableModule.RootForm.weightSpace C n ξ, IntegrableModule.Carrier.shapovalov C n
        x y = 0) :
    x = 0 :=
  IntegrableModule.RootForm.eq_zero_of_shapovalov_eq_zero_of_mem_weightSpace C n hx h

/-- The form is nondegenerate in the first variable, for every Cartan datum and every dominant
weight: a vector `x` of `V(λ)` with `⟨x, y⟩ = 0` for all `y` is zero. -/
theorem eq_zero_of_shapovalov_left_eq_zero {x : IntegrableModule.RootForm C n}
    (h : ∀ y, IntegrableModule.Carrier.shapovalov C n x y = 0) : x = 0 :=
  (IntegrableModule.RootForm.shapovalov_nondegenerate C n).1 x h

/-- The form is nondegenerate in the second variable: a vector `y` of `V(λ)` with `⟨x, y⟩ = 0`
for all `x` is zero. -/
theorem eq_zero_of_shapovalov_right_eq_zero {y : IntegrableModule.RootForm C n}
    (h : ∀ x, IntegrableModule.Carrier.shapovalov C n x y = 0) : y = 0 :=
  (IntegrableModule.RootForm.shapovalov_nondegenerate C n).2 y h

/-- The form is nondegenerate in Mathlib's sense of `LinearMap.Nondegenerate`. -/
theorem shapovalov_nondegenerate : (IntegrableModule.Carrier.shapovalov C n).Nondegenerate :=
  IntegrableModule.RootForm.shapovalov_nondegenerate C n

/-- On the module `V(2)` of `𝔰𝔩₂`: `⟨F² v, F² v⟩ = (q + q⁻¹)²`. -/
theorem shapovalov_opF_sq_vector_sl2_two :
    IntegrableModule.Carrier.shapovalov (CartanDatum.typeA 1) (fun _ => 2)
      ((IntegrableModule.opF (CartanDatum.typeA 1) (fun _ => 2) 0 ^ 2)
        (IntegrableModule.RootForm.vector (CartanDatum.typeA 1) (fun _ => 2)))
      ((IntegrableModule.opF (CartanDatum.typeA 1) (fun _ => 2) 0 ^ 2)
        (IntegrableModule.RootForm.vector (CartanDatum.typeA 1) (fun _ => 2))) =
      ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) ^ 2 := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [IntegrableModule.RootForm.shapovalov_opF_pow_vector, hd]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  simp [Finset.prod_range_succ, qInt_one, qInt_two]
  field_simp

/-! ### The polarization -/

/-- The q-Shapovalov form is `⟨x, y⟩ = (bar x, y)`, with `( , )` the polarization of `V(λ)` and
`bar` its bar involution. -/
theorem shapovalov_eq_polarization_bar (x y : IntegrableModule.RootForm C n) :
    IntegrableModule.Carrier.shapovalov C n x y =
      IntegrableModule.RootForm.polarization C n (IntegrableModule.RootForm.bar C n x) y :=
  IntegrableModule.RootForm.shapovalov_apply C n x y

/-- The q-Shapovalov form is not the polarization: they differ at `(q • v_λ, v_λ)`. -/
theorem shapovalov_ne_polarization :
    IntegrableModule.Carrier.shapovalov C n ((RatFunc.X : RatFunc ℚ) •
        IntegrableModule.RootForm.vector C n)
        (IntegrableModule.RootForm.vector C n) ≠
      IntegrableModule.RootForm.polarization C n ((RatFunc.X : RatFunc ℚ) •
          IntegrableModule.RootForm.vector C n)
        (IntegrableModule.RootForm.vector C n) := by
  rw [shapovalov_X_smul_vector_left, map_smul, LinearMap.smul_apply,
    IntegrableModule.RootForm.polarization_vector, smul_eq_mul, mul_one]
  intro h
  have h2 := ratFunc_X_zpow_injective (a₁ := -1) (a₂ := 1) (by simpa using h)
  exact absurd h2 (by decide)

/-! ### Symmetry on the monomial vectors -/

/-- On the vectors `F_{i_1} ⋯ F_{i_r} v_λ` the q-Shapovalov form is symmetric:
`⟨F_w v_λ, F_w' v_λ⟩ = ⟨F_w' v_λ, F_w v_λ⟩` for all words `w`, `w'` in the simple roots.  These
vectors are fixed by the bar involution of `V(λ)`, and the polarization is symmetric. -/
theorem shapovalov_foldr_opF_comm (w w' : List I) :
    IntegrableModule.Carrier.shapovalov C n
        (w.foldr (fun i x => IntegrableModule.opF C n i x) (IntegrableModule.RootForm.vector C n))
        (w'.foldr (fun i x => IntegrableModule.opF C n i x) (IntegrableModule.RootForm.vector C n))
            =
      IntegrableModule.Carrier.shapovalov C n
        (w'.foldr (fun i x => IntegrableModule.opF C n i x) (IntegrableModule.RootForm.vector C n))
        (w.foldr (fun i x => IntegrableModule.opF C n i x) (IntegrableModule.RootForm.vector C n))
            := by
  have h : ∀ u : List I,
      u.foldr (fun i x => IntegrableModule.opF C n i x) (IntegrableModule.RootForm.vector C n) =
        IntegrableModule.RootForm.wordVector C n u := by
    intro u
    induction u with
    | nil => rw [List.foldr_nil, IntegrableModule.RootForm.wordVector_nil]
    | cons i u ih => rw [List.foldr_cons, ih, IntegrableModule.RootForm.wordVector_cons]
  rw [h, h, IntegrableModule.RootForm.shapovalov_apply, IntegrableModule.RootForm.shapovalov_apply,
    IntegrableModule.RootForm.bar_wordVector, IntegrableModule.RootForm.bar_wordVector,
    IntegrableModule.RootForm.polarization_symm]

/-- The q-Shapovalov form is not symmetric on `V(λ)`: `⟨q v_λ, v_λ⟩ = q⁻¹` and
`⟨v_λ, q v_λ⟩ = q`. -/
theorem shapovalov_X_smul_vector_ne_flip :
    IntegrableModule.Carrier.shapovalov C n ((RatFunc.X : RatFunc ℚ) •
        IntegrableModule.RootForm.vector C n)
        (IntegrableModule.RootForm.vector C n) ≠
      IntegrableModule.Carrier.shapovalov C n (IntegrableModule.RootForm.vector C n)
        ((RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.vector C n) := by
  rw [shapovalov_X_smul_vector_left, shapovalov_X_smul_vector_right]
  intro h
  have h2 := ratFunc_X_zpow_injective (a₁ := -1) (a₂ := 1) (by simpa using h)
  exact absurd h2 (by decide)

/-- The antiautomorphism `τ` cannot change sides: `⟨x, F_i y⟩ = ⟨τ(F_i) x, y⟩` fails for
`x = F_i v_λ`, `y = v_λ` when `n i ≥ 2`.  The left side is
`⟨F_i v_λ, F_i v_λ⟩ = 1 + q_i² + ⋯ + q_i^(2 (n i - 1))`, and the right side,
`⟨q_i⁻¹ K_i E_i F_i v_λ, v_λ⟩`, is its image under `q ↦ q⁻¹`. -/
theorem shapovalov_opF_vector_ne_tau_left {i : I} (hi : 2 ≤ n i) :
    IntegrableModule.Carrier.shapovalov C n (IntegrableModule.opF C n i
        (IntegrableModule.RootForm.vector C n))
        (IntegrableModule.opF C n i (IntegrableModule.RootForm.vector C n)) ≠
      IntegrableModule.Carrier.shapovalov C n
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • IntegrableModule.opK C n i
          (IntegrableModule.opE C n i
            (IntegrableModule.opF C n i (IntegrableModule.RootForm.vector C n))))
        (IntegrableModule.RootForm.vector C n) := by
  have hd := C.d_pos i
  have hc := shapovalov_opF_vector_ne_zero C n (i := i) (by omega)
  obtain ⟨a, ha⟩ : ∃ a : RatFunc ℚ, ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
      IntegrableModule.opK C n i (IntegrableModule.opE C n i
        (IntegrableModule.opF C n i (IntegrableModule.RootForm.vector C n))) =
      a • IntegrableModule.RootForm.vector C n := by
    rw [IntegrableModule.RootForm.opE_opF_vector, map_smul, IntegrableModule.opK_vector, smul_smul,
      smul_smul]
    exact ⟨_, rfl⟩
  have h1 := IntegrableModule.RootForm.shapovalov_opF C n i (IntegrableModule.RootForm.vector C n)
    (IntegrableModule.opF C n i (IntegrableModule.RootForm.vector C n))
  rw [ha, IntegrableModule.RootForm.shapovalov_smul_right,
      IntegrableModule.RootForm.shapovalov_vector, mul_one,
    IntegrableModule.RootForm.shapovalov_opF_vector] at h1
  rw [IntegrableModule.RootForm.shapovalov_opF_vector] at hc
  rw [ha, IntegrableModule.RootForm.shapovalov_smul_left,
      IntegrableModule.RootForm.shapovalov_vector, mul_one,
    IntegrableModule.RootForm.shapovalov_opF_vector, ← h1, map_sum]
  intro h
  have hX : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hbar : ∀ k ∈ Finset.range (n i),
      ratFuncBar (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * k)) *
          ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * (n i - 1)) =
        ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * (n i - 1 - k)) := by
    intro k hk
    have hk' : k ≤ n i - 1 := by have := Finset.mem_range.mp hk; omega
    have h2 : 2 * (n i - 1) = 2 * (n i - 1 - k) + 2 * k := by omega
    rw [map_pow, map_pow, ratFuncBar_X, h2, pow_add, inv_pow, inv_pow, mul_comm, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hX), mul_one]
  have h3 : (∑ k ∈ Finset.range (n i), ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * k)) *
      ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * (n i - 1)) =
      ∑ k ∈ Finset.range (n i), ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * k) := by
    conv_lhs => rw [h, Finset.sum_mul, Finset.sum_congr rfl hbar]
    exact Finset.sum_range_reflect (fun k => ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * k)) (n i)
  have h4 : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * (n i - 1)) = 1 :=
    mul_left_cancel₀ hc (by rw [h3, mul_one])
  rw [← pow_mul] at h4
  exact LusztigFree.X_pow_ne_one
    (Nat.mul_ne_zero hd.ne' (Nat.mul_ne_zero two_ne_zero (by omega))) h4

/-- On Lusztig's integral form `V_A(λ) = U_A⁻ • v_λ` of `V(λ)`, over the ring `A = ℤ[q, q⁻¹]` of
Laurent polynomials with integer coefficients, the q-Shapovalov form takes values in
`ℤ[q, q⁻¹]`: it restricts to a form on this lattice with values in its ring. -/
theorem shapovalov_mem_laurentSubalgebra {x y : IntegrableModule.RootForm C n}
    (hx : x ∈ IntegrableModule.RootForm.integralForm C n) (hy : y ∈
        IntegrableModule.RootForm.integralForm C n) :
    IntegrableModule.Carrier.shapovalov C n x y ∈ laurentSubalgebra ℤ ℚ :=
  IntegrableModule.RootForm.shapovalov_mem_laurentSubalgebra C n hx hy

/-- The specialization at `q = 1`: the value `⟨F_i v_λ, F_i v_λ⟩ = 1 + q_i² + ⋯ + q_i^(2 (n i - 1))`
becomes `n i = ⟨h_i, λ⟩`, the value of the Shapovalov form of the enveloping algebra. -/
theorem shapovalov_opF_vector_eval_one (i : I) :
    RatFunc.eval (RingHom.id ℚ) 1
        (IntegrableModule.Carrier.shapovalov C n (IntegrableModule.opF C n i
            (IntegrableModule.RootForm.vector C n))
          (IntegrableModule.opF C n i (IntegrableModule.RootForm.vector C n))) = n i := by
  have h : ∑ k ∈ Finset.range (n i), ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * k) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (∑ k ∈ Finset.range (n i), ((Polynomial.X : Polynomial ℚ) ^ C.d i) ^ (2 * k)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_pow, map_pow, RatFunc.algebraMap_X]
  rw [IntegrableModule.RootForm.shapovalov_opF_vector, h, RatFunc.eval_algebraMap,
      Algebra.algebraMap_self,
    RingHom.id_apply, Polynomial.eval₂_finsetSum]
  simp

/-! ### The form of `V(lam)` for a weight lattice -/

section Lattice

variable {C} {P : Type*} [AddCommGroup P] (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant
    lam)

/-- `⟨v_λ, v_λ⟩ = 1` in `V(lam)`. -/
theorem lattice_shapovalov_vector :
    IntegrableModule.shapovalov W lam hlam (IntegrableModule.vector W lam hlam)
      (IntegrableModule.vector W lam hlam) = 1 :=
  IntegrableModule.RootForm.shapovalov_vector C (IntegrableModule.labels W lam)

/-- `⟨F_i x, y⟩ = ⟨x, τ(F_i) y⟩` with `τ(F_i) = q_i⁻¹ K_i E_i`, for the action on `V(lam)` of the
quantum group with torus `P*`, where `K_i = q ^ (d_i h_i)`. -/
theorem lattice_shapovalov_F_smul (i : I) (x y : IntegrableModule W lam hlam) :
    IntegrableModule.shapovalov W lam hlam
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i • x)
        y =
      IntegrableModule.shapovalov W lam hlam x
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              (W.torusDatum.root i) *
            Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              i)) • y) := by
  rw [IntegrableModule.uq_F_smul_eq_opF, IntegrableModule.uq_tau_F_smul_eq]
  exact IntegrableModule.RootForm.shapovalov_opF C (IntegrableModule.labels W lam) i x y

/-- `⟨E_i x, y⟩ = ⟨x, τ(E_i) y⟩` with `τ(E_i) = q_i⁻¹ K_i⁻¹ F_i`. -/
theorem lattice_shapovalov_E_smul (i : I) (x y : IntegrableModule W lam hlam) :
    IntegrableModule.shapovalov W lam hlam
        (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i • x)
        y =
      IntegrableModule.shapovalov W lam hlam x
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              (-W.torusDatum.root i) *
            Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              i)) • y) := by
  rw [IntegrableModule.uq_E_smul_eq_opE, IntegrableModule.uq_tau_E_smul_eq]
  exact IntegrableModule.RootForm.shapovalov_opE C (IntegrableModule.labels W lam) i x y

/-- `⟨q ^ h x, y⟩ = ⟨x, q ^ (-h) y⟩` for every `h` in `P*`: `τ(q ^ h) = q ^ (-h)` on the whole
torus. -/
theorem lattice_shapovalov_K_smul (h : P →+ ℤ) (x y : IntegrableModule W lam hlam) :
    IntegrableModule.shapovalov W lam hlam
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum h • x)
        y =
      IntegrableModule.shapovalov W lam hlam x
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          (-h) • y) := by
  rw [IntegrableModule.uq_K_smul_eq_opTorus, IntegrableModule.uq_K_smul_eq_opTorus]
  exact IntegrableModule.RootForm.shapovalov_opTorus C (IntegrableModule.labels W lam)
    W.torusDatum (AddMonoidHom.eval lam) h x y

/-- Uniqueness on `V(lam)`, in terms of the action of the quantum group with torus `P*`: a form,
antilinear in the first variable and linear in the second, with `⟨v_λ, v_λ⟩ = 1` and
`⟨u x, y⟩ = ⟨x, τ(u) y⟩` for the generators `u = F_i`, `E_i`, `q ^ h`, is the q-Shapovalov
form. -/
theorem lattice_eq_shapovalov
    (B : IntegrableModule W lam hlam →ₛₗ[ratFuncBar] IntegrableModule W lam hlam →ₗ[RatFunc ℚ]
      RatFunc ℚ)
    (hv : B (IntegrableModule.vector W lam hlam) (IntegrableModule.vector W lam hlam) = 1)
    (hF : ∀ (i : I) (x y : IntegrableModule W lam hlam),
      B (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i • x)
          y =
        B x ((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              (W.torusDatum.root i) *
            Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              i)) • y))
    (hE : ∀ (i : I) (x y : IntegrableModule W lam hlam),
      B (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i • x)
          y =
        B x ((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              (-W.torusDatum.root i) *
            Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              i)) • y))
    (hK : ∀ (h : P →+ ℤ) (x y : IntegrableModule W lam hlam),
      B (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum h • x)
          y =
        B x (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          (-h) • y)) :
    B = IntegrableModule.shapovalov W lam hlam := by
  refine IntegrableModule.RootForm.eq_shapovalov C (IntegrableModule.labels W lam) (B := B)
    ⟨hv, fun i (x y : IntegrableModule W lam hlam) => ?_,
      fun i (x y : IntegrableModule W lam hlam) => ?_,
      fun i (x y : IntegrableModule W lam hlam) => ?_⟩
  · have h := hF i x y
    rwa [IntegrableModule.uq_F_smul_eq_opF, IntegrableModule.uq_tau_F_smul_eq] at h
  · have h := hE i x y
    rwa [IntegrableModule.uq_E_smul_eq_opE, IntegrableModule.uq_tau_E_smul_eq] at h
  · have h := hK (W.torusDatum.root i) x y
    rwa [IntegrableModule.uq_K_root_smul_eq_opK,
      IntegrableModule.uq_K_neg_root_smul_eq_opKInv] at h

/-- The form is antilinear in the first variable and linear in the second:
`⟨a x, b y⟩ = bar a * b * ⟨x, y⟩`, with `bar` the involution `q ↦ q⁻¹` of `ℚ(q)`. -/
theorem lattice_shapovalov_smul_smul (a b : RatFunc ℚ) (x y : IntegrableModule W lam hlam) :
    IntegrableModule.shapovalov W lam hlam (a • x) (b • y) =
      ratFuncBar a * b * IntegrableModule.shapovalov W lam hlam x y := by
  rw [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- `⟨q v_λ, v_λ⟩ = q⁻¹` and `⟨v_λ, q v_λ⟩ = q`. -/
theorem lattice_shapovalov_X_smul_vector :
    IntegrableModule.shapovalov W lam hlam
        ((RatFunc.X : RatFunc ℚ) • IntegrableModule.vector W lam hlam)
        (IntegrableModule.vector W lam hlam) = (RatFunc.X : RatFunc ℚ)⁻¹ ∧
      IntegrableModule.shapovalov W lam hlam (IntegrableModule.vector W lam hlam)
        ((RatFunc.X : RatFunc ℚ) • IntegrableModule.vector W lam hlam) = RatFunc.X := by
  constructor
  · rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, lattice_shapovalov_vector, ratFuncBar_X,
      smul_eq_mul, mul_one]
  · rw [map_smul, lattice_shapovalov_vector, smul_eq_mul, mul_one]

/-- The value `⟨F_i v_λ, F_i v_λ⟩ = 1 + q_i² + ⋯ + q_i^(2 (⟨h_i, lam⟩ - 1))`. -/
theorem lattice_shapovalov_F_smul_vector (i : I) :
    IntegrableModule.shapovalov W lam hlam
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
          IntegrableModule.vector W lam hlam)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
          IntegrableModule.vector W lam hlam) =
      ∑ k ∈ Finset.range (W.coroot i lam).toNat, ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * k) := by
  rw [IntegrableModule.uq_F_smul_eq_opF]
  exact IntegrableModule.RootForm.shapovalov_opF_vector C (IntegrableModule.labels W lam) i

/-- The generator `F_i` of the quantum group acts on `V(lam)` as the generator `θ_i` of the
negative part, so the value above is also that of `⟨θ_i v_λ, θ_i v_λ⟩`. -/
theorem lattice_shapovalov_theta_smul_vector (i : I) :
    IntegrableModule.shapovalov W lam hlam
        (LusztigAlgebraB.theta C i • IntegrableModule.vector W lam hlam)
        (LusztigAlgebraB.theta C i • IntegrableModule.vector W lam hlam) =
      ∑ k ∈ Finset.range (W.coroot i lam).toNat, ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * k) :=
  IntegrableModule.RootForm.shapovalov_opF_vector C (IntegrableModule.labels W lam) i

/-- The q-Shapovalov form of `V(lam)` is nondegenerate. -/
theorem lattice_shapovalov_nondegenerate :
    (IntegrableModule.shapovalov W lam hlam).Nondegenerate :=
  IntegrableModule.RootForm.shapovalov_nondegenerate C (IntegrableModule.labels W lam)

/-- On Lusztig's integral form `V_A(lam) = U_A⁻ • v_λ` of `V(lam)`, over the ring
`A = ℤ[q, q⁻¹]`, the q-Shapovalov form takes values in `ℤ[q, q⁻¹]`. -/
theorem lattice_shapovalov_mem_laurentSubalgebra {x y : IntegrableModule W lam hlam}
    (hx : x ∈ IntegrableModule.integralForm W lam hlam)
    (hy : y ∈ IntegrableModule.integralForm W lam hlam) :
    IntegrableModule.shapovalov W lam hlam x y ∈ laurentSubalgebra ℤ ℚ :=
  IntegrableModule.RootForm.shapovalov_mem_laurentSubalgebra C (IntegrableModule.labels W lam)
    hx hy

/-- Lusztig's integral form `V_A(lam)` spans `V(lam)` over `ℚ(q)`, so a form, antilinear in the
first variable and linear in the second, that agrees with the q-Shapovalov form on
`V_A(lam) × V_A(lam)` is the q-Shapovalov form: the form of the source, given on the integral
form, and the form on `V(lam)` determine each other. -/
theorem lattice_eq_shapovalov_of_eq_on_integralForm
    {B : IntegrableModule W lam hlam →ₛₗ[ratFuncBar] IntegrableModule W lam hlam →ₗ[RatFunc ℚ]
        RatFunc ℚ}
    (h : ∀ x ∈ IntegrableModule.integralForm W lam hlam,
      ∀ y ∈ IntegrableModule.integralForm W lam hlam,
        B x y = IntegrableModule.shapovalov W lam hlam x y) :
    B = IntegrableModule.shapovalov W lam hlam :=
  have htop : Submodule.span (RatFunc ℚ) (IntegrableModule.integralForm W lam hlam :
      Set (IntegrableModule W lam hlam)) = ⊤ :=
    IntegrableModule.RootForm.span_dividedPowerSpan C (IntegrableModule.labels W lam) _
  LinearMap.ext_on htop fun x hx => LinearMap.ext_on htop fun y hy => h x hx y hy

/-- The integral form contains `v_λ`, at which the restricted form takes the value `1`: the
normalisation of the form on the integral form is that of the form on `V(lam)`. -/
theorem lattice_shapovalov_vector_mem_integralForm :
    IntegrableModule.vector W lam hlam ∈ IntegrableModule.integralForm W lam hlam ∧
      IntegrableModule.shapovalov W lam hlam (IntegrableModule.vector W lam hlam)
        (IntegrableModule.vector W lam hlam) = 1 :=
  ⟨Submodule.subset_span ⟨1, one_mem _, (one_smul _ _).symm⟩, lattice_shapovalov_vector W lam hlam⟩

/-- **The form on the integral form alone.**  The q-Shapovalov form of `V(lam)` restricts to a form
`b : V_λ^ℤ × V_λ^ℤ → ℤ[q, q⁻¹]` on the lattice `V_λ^ℤ = U_q^ℤ(𝔤) v_λ`, and `b` is the only
biadditive form there with `⟨v_λ, v_λ⟩ = 1`, with `⟨u x, y⟩ = ⟨x, τ(u) y⟩` for the generators
`u = F_i`, `E_i`, `q ^ h`, and with `⟨f x, y⟩ = bar f * ⟨x, y⟩` and `⟨x, f y⟩ = f * ⟨x, y⟩` for `f`
in `ℤ[q, q⁻¹]`. -/
theorem lattice_existsUnique_restriction :
    ∃ b : IntegrableModule.lusztigLattice W lam hlam →+
        IntegrableModule.lusztigLattice W lam hlam →+ laurentSubalgebra ℤ ℚ,
      (∀ x y, (b x y : RatFunc ℚ) = IntegrableModule.shapovalov W lam hlam
        (x : IntegrableModule W lam hlam) (y : IntegrableModule W lam hlam)) ∧
      ∀ b' : IntegrableModule.lusztigLattice W lam hlam →+
          IntegrableModule.lusztigLattice W lam hlam →+ laurentSubalgebra ℤ ℚ,
        b' = b ↔
          (∀ v : IntegrableModule.lusztigLattice W lam hlam,
            (v : IntegrableModule W lam hlam) = IntegrableModule.vector W lam hlam →
              b' v v = 1) ∧
          (∀ (f : laurentSubalgebra ℤ ℚ) (x y : IntegrableModule.lusztigLattice W lam hlam),
            (b' (f • x) y : RatFunc ℚ) = ratFuncBar f * b' x y ∧ b' x (f • y) = f * b' x y) ∧
          (∀ (i : I) (x y x' y' : IntegrableModule.lusztigLattice W lam hlam),
            (x' : IntegrableModule W lam hlam) =
              Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i •
                (x : IntegrableModule W lam hlam) →
            (y' : IntegrableModule W lam hlam) = (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
              (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (W.torusDatum.root i) *
                Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i)) •
                (y : IntegrableModule W lam hlam) →
            b' x' y = b' x y') ∧
          (∀ (i : I) (x y x' y' : IntegrableModule.lusztigLattice W lam hlam),
            (x' : IntegrableModule W lam hlam) =
              Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i •
                (x : IntegrableModule W lam hlam) →
            (y' : IntegrableModule W lam hlam) = (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
              (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (-W.torusDatum.root i) *
                Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i)) •
                (y : IntegrableModule W lam hlam) →
            b' x' y = b' x y') ∧
          ∀ (h : P →+ ℤ) (x y x' y' : IntegrableModule.lusztigLattice W lam hlam),
            (x' : IntegrableModule W lam hlam) =
              Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h •
                (x : IntegrableModule W lam hlam) →
            (y' : IntegrableModule W lam hlam) =
              Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (-h) •
                (y : IntegrableModule W lam hlam) →
            b' x' y = b' x y' := by
  have hmem (x : IntegrableModule W lam hlam)
      (hx : x ∈ IntegrableModule.lusztigLattice W lam hlam) :
      x ∈ IntegrableModule.integralForm W lam hlam :=
    IntegrableModule.lusztigLattice_eq_integralForm W lam hlam ▸ hx
  have hmem' (x : IntegrableModule W lam hlam)
      (hx : x ∈ IntegrableModule.integralForm W lam hlam) :
      x ∈ IntegrableModule.lusztigLattice W lam hlam :=
    (IntegrableModule.lusztigLattice_eq_integralForm W lam hlam).symm ▸ hx
  refine ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => ⟨IntegrableModule.shapovalov W lam
      hlam (x : IntegrableModule W lam hlam) (y : IntegrableModule W lam hlam),
      lattice_shapovalov_mem_laurentSubalgebra W lam hlam (hmem _ x.2) (hmem _ y.2)⟩)
      fun y y' => Subtype.ext (map_add _ _ _)) fun x x' => AddMonoidHom.ext fun y => Subtype.ext ?_,
    fun _ _ => rfl, fun b' => ⟨?_, ?_⟩⟩
  · exact (congrArg (fun f => f (y : IntegrableModule W lam hlam)) (map_add
      (IntegrableModule.shapovalov W lam hlam) (x : IntegrableModule W lam hlam) x')).trans rfl
  · rintro rfl
    refine ⟨fun v hv => Subtype.ext ?_, fun f x y => ⟨?_, Subtype.ext ?_⟩,
      fun i x y x' y' hx hy => Subtype.ext ?_, fun i x y x' y' hx hy => Subtype.ext ?_,
      fun h x y x' y' hx hy => Subtype.ext ?_⟩
    · change IntegrableModule.shapovalov W lam hlam v.1 v.1 = 1
      rw [hv, lattice_shapovalov_vector]
    · have h := lattice_shapovalov_smul_smul W lam hlam f 1 x.1 y.1
      rwa [one_smul, mul_one] at h
    · have h := lattice_shapovalov_smul_smul W lam hlam 1 f x.1 y.1
      rwa [one_smul, map_one, one_mul] at h
    · change IntegrableModule.shapovalov W lam hlam x'.1 y.1 =
        IntegrableModule.shapovalov W lam hlam x.1 y'.1
      rw [hx, hy]
      exact lattice_shapovalov_F_smul W lam hlam i x.1 y.1
    · change IntegrableModule.shapovalov W lam hlam x'.1 y.1 =
        IntegrableModule.shapovalov W lam hlam x.1 y'.1
      rw [hx, hy]
      exact lattice_shapovalov_E_smul W lam hlam i x.1 y.1
    · change IntegrableModule.shapovalov W lam hlam x'.1 y.1 =
        IntegrableModule.shapovalov W lam hlam x.1 y'.1
      rw [hx, hy]
      exact lattice_shapovalov_K_smul W lam hlam h x.1 y.1
  · rintro ⟨hv, hs, hF, hE, -⟩
    classical
    let c : IntegrableModule W lam hlam → IntegrableModule W lam hlam → RatFunc ℚ := fun x y =>
      if h : x ∈ IntegrableModule.integralForm W lam hlam ∧
          y ∈ IntegrableModule.integralForm W lam hlam then
        b' ⟨x, hmem' x h.1⟩ ⟨y, hmem' y h.2⟩ else 0
    have hc {x y : IntegrableModule W lam hlam}
        (hx : x ∈ IntegrableModule.integralForm W lam hlam)
        (hy : y ∈ IntegrableModule.integralForm W lam hlam) :
        c x y = b' ⟨x, hmem' x hx⟩ ⟨y, hmem' y hy⟩ := dif_pos ⟨hx, hy⟩
    have hsmul {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℤ ℚ) {x : IntegrableModule W lam hlam}
        (hx : x ∈ IntegrableModule.integralForm W lam hlam) :
        a • x ∈ IntegrableModule.integralForm W lam hlam :=
      Submodule.smul_mem _ (⟨a, ha⟩ : laurentSubalgebra ℤ ℚ) hx
    have h1 : ∀ x ∈ IntegrableModule.integralForm W lam hlam,
        ∀ x' ∈ IntegrableModule.integralForm W lam hlam,
        ∀ y ∈ IntegrableModule.integralForm W lam hlam, c (x + x') y = c x y + c x' y :=
      fun x hx x' hx' y hy => by
        rw [hc (add_mem hx hx') hy, hc hx hy, hc hx' hy]
        exact congrArg (fun f => (f ⟨y, hmem' y hy⟩ : RatFunc ℚ))
          (map_add b' ⟨x, hmem' x hx⟩ ⟨x', hmem' x' hx'⟩)
    have h2 : ∀ x ∈ IntegrableModule.integralForm W lam hlam,
        ∀ y ∈ IntegrableModule.integralForm W lam hlam,
        ∀ y' ∈ IntegrableModule.integralForm W lam hlam, c x (y + y') = c x y + c x y' :=
      fun x hx y hy y' hy' => by
        rw [hc hx (add_mem hy hy'), hc hx hy, hc hx hy']
        exact congrArg Subtype.val
          (map_add (b' ⟨x, hmem' x hx⟩) ⟨y, hmem' y hy⟩ ⟨y', hmem' y' hy'⟩)
    have h3 : ∀ a ∈ laurentSubalgebra ℤ ℚ, ∀ x ∈ IntegrableModule.integralForm W lam hlam,
        ∀ y ∈ IntegrableModule.integralForm W lam hlam, c (a • x) y = ratFuncBar a * c x y :=
      fun a ha x hx y hy => by
        rw [hc (hsmul ha hx) hy, hc hx hy]
        exact (hs ⟨a, ha⟩ ⟨x, hmem' x hx⟩ ⟨y, hmem' y hy⟩).1
    have h4 : ∀ a ∈ laurentSubalgebra ℤ ℚ, ∀ x ∈ IntegrableModule.integralForm W lam hlam,
        ∀ y ∈ IntegrableModule.integralForm W lam hlam, c x (a • y) = a * c x y :=
      fun a ha x hx y hy => by
        rw [hc hx (hsmul ha hy), hc hx hy]
        exact congrArg Subtype.val (hs ⟨a, ha⟩ ⟨x, hmem' x hx⟩ ⟨y, hmem' y hy⟩).2
    have h5 : c (IntegrableModule.vector W lam hlam) (IntegrableModule.vector W lam hlam) = 1 := by
      have h := hmem _ (IntegrableModule.vector_mem_lusztigLattice W lam hlam)
      rw [hc h h]
      exact congrArg Subtype.val (hv _ rfl)
    have hq (i : I) : ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ ∈ laurentSubalgebra ℤ ℚ := by
      have h := IntegrableModule.RootForm.X_zpow_mem_laurentSubalgebra (-(C.d i : ℤ))
      rwa [zpow_neg, zpow_natCast] at h
    have h6 : ∀ i, ∀ x ∈ IntegrableModule.integralForm W lam hlam,
        ∀ y ∈ IntegrableModule.integralForm W lam hlam,
        c (IntegrableModule.opF C (IntegrableModule.labels W lam) i x) y =
          c x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
            IntegrableModule.opK C (IntegrableModule.labels W lam) i
              (IntegrableModule.opE C (IntegrableModule.labels W lam) i y)) :=
      fun i x hx y hy => by
        have hx' : (IntegrableModule.opF C (IntegrableModule.labels W lam) i x :
            IntegrableModule W lam hlam) ∈ IntegrableModule.integralForm W lam hlam :=
          IntegrableModule.RootForm.opF_mem_integralForm C (IntegrableModule.labels W lam) i hx
        have hy' : (IntegrableModule.opK C (IntegrableModule.labels W lam) i
            (IntegrableModule.opE C (IntegrableModule.labels W lam) i y) :
              IntegrableModule W lam hlam) ∈ IntegrableModule.integralForm W lam hlam :=
          IntegrableModule.RootForm.opK_mem_integralForm C (IntegrableModule.labels W lam) i
            (IntegrableModule.RootForm.opE_mem_integralForm C (IntegrableModule.labels W lam) i hy)
        exact (hc hx' hy).trans ((congrArg Subtype.val (hF i ⟨x, hmem' x hx⟩ ⟨y, hmem' y hy⟩
          ⟨_, hmem' _ hx'⟩ ⟨_, hmem' _ (hsmul (hq i) hy')⟩
          (IntegrableModule.uq_F_smul_eq_opF W lam hlam i x).symm
          (IntegrableModule.uq_tau_F_smul_eq W lam hlam i y).symm)).trans
            (hc hx (hsmul (hq i) hy')).symm)
    have h7 : ∀ i, ∀ x ∈ IntegrableModule.integralForm W lam hlam,
        ∀ y ∈ IntegrableModule.integralForm W lam hlam,
        c (IntegrableModule.opE C (IntegrableModule.labels W lam) i x) y =
          c x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
            IntegrableModule.opKInv C (IntegrableModule.labels W lam) i
              (IntegrableModule.opF C (IntegrableModule.labels W lam) i y)) :=
      fun i x hx y hy => by
        have hx' : (IntegrableModule.opE C (IntegrableModule.labels W lam) i x :
            IntegrableModule W lam hlam) ∈ IntegrableModule.integralForm W lam hlam :=
          IntegrableModule.RootForm.opE_mem_integralForm C (IntegrableModule.labels W lam) i hx
        have hy' : (IntegrableModule.opKInv C (IntegrableModule.labels W lam) i
            (IntegrableModule.opF C (IntegrableModule.labels W lam) i y) :
              IntegrableModule W lam hlam) ∈ IntegrableModule.integralForm W lam hlam :=
          IntegrableModule.RootForm.opKInv_mem_integralForm C (IntegrableModule.labels W lam) i
            (IntegrableModule.RootForm.opF_mem_integralForm C (IntegrableModule.labels W lam) i hy)
        exact (hc hx' hy).trans ((congrArg Subtype.val (hE i ⟨x, hmem' x hx⟩ ⟨y, hmem' y hy⟩
          ⟨_, hmem' _ hx'⟩ ⟨_, hmem' _ (hsmul (hq i) hy')⟩
          (IntegrableModule.uq_E_smul_eq_opE W lam hlam i x).symm
          (IntegrableModule.uq_tau_E_smul_eq W lam hlam i y).symm)).trans
            (hc hx (hsmul (hq i) hy')).symm)
    exact AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => Subtype.ext
      ((hc (hmem _ x.2) (hmem _ y.2)).symm.trans
        (FurtherTheory.eq_shapovalov_of_mem_integralForm C (IntegrableModule.labels W lam) (b := c)
          h1 h2 h3 h4 h5 h6 h7 (hmem _ x.2) (hmem _ y.2)))

/-- The form depends on `lam` only through the numbers `⟨h_i, lam⟩`: it is the form
`IntegrableModule.Carrier.shapovalov` of the space of `V(lam)`, to which the tests above on
`IntegrableModule.Carrier.shapovalov C n` apply. -/
theorem lattice_shapovalov_eq :
    IntegrableModule.shapovalov W lam hlam =
      IntegrableModule.Carrier.shapovalov C fun i => (W.coroot i lam).toNat :=
  rfl

end Lattice

/-- The weight `2` of the weight lattice `ℤ` of `𝔰𝔩₂` is dominant. -/
theorem sl2_isDominant_two : WeightLattice.sl2.IsDominant (2 : ℤ) := fun _ => by
  show (0 : ℤ) ≤ 2
  norm_num

/-- On the module `V(2)` of `𝔰𝔩₂`, for the weight lattice `ℤ`: `⟨F v, F v⟩ = 1 + q²`. -/
theorem lattice_shapovalov_sl2_two :
    IntegrableModule.shapovalov WeightLattice.sl2 2 sl2_isDominant_two
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            WeightLattice.sl2.torusDatum 0 •
          IntegrableModule.vector WeightLattice.sl2 2 sl2_isDominant_two)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            WeightLattice.sl2.torusDatum 0 •
          IntegrableModule.vector WeightLattice.sl2 2 sl2_isDominant_two) =
      1 + (RatFunc.X : RatFunc ℚ) ^ 2 := by
  rw [lattice_shapovalov_F_smul_vector]
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hc : (WeightLattice.sl2.coroot 0 (2 : ℤ)).toNat = 2 := rfl
  rw [hc, hd]
  simp [Finset.sum_range_succ]

end QuantumGroup.ShapovalovSanity
