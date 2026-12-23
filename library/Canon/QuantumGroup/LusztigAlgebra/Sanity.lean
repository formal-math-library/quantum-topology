/-
Tests for Lusztig's algebra `f`, its form, skew derivations, bar involution and weight spaces.
-/
import Canon.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigForm
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.RatFuncInv
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.QuantumGroup.Triangular
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.SerrePresentation
import Canon.Lemmas.QuantumGroup.LusztigWords
import Canon.Lemmas.QuantumGroup.HighestWeight.ReducedVerma
import Canon.Lemmas.QuantumGroup.SkewDerivation
import Canon.Lemmas.FurtherTheory.LusztigSkewDerivation
import Canon.QuantumGroup.SkewDerivation
import Canon.QuantumGroup.LusztigComul.Sanity
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `LusztigAlgebraB` and its structure

* The quotient: every element of `f` is a class, and a class is zero exactly when it is
  orthogonal to everything; `f` is not zero, the `θ_i` are not zero, and `f` is not the free
  algebra: in type `A₂` the quantum Serre relation
  `θ₁² θ₂ - (q + q⁻¹) θ₁ θ₂ θ₁ + θ₂ θ₁² = 0` holds, while `θ₁ θ₂ ≠ θ₂ θ₁`.
* The form: symmetric, nondegenerate, `(1, 1) = 1`, `(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹` and the
  adjunctions `(θ_i x, y) = (1 - q_i²)⁻¹ (x, _i r (y))`, `(x θ_i, y) = (1 - q_i²)⁻¹ (x, r_i (y))`.
* The maps `_i r` and `r_i`: values on `1` and on the `θ_j`, the defining rules, the Leibniz
  rules with the twist `τ_i`, and their commutation.
* The bar involution: it fixes the `θ_i`, is semilinear over `q ↦ q⁻¹` and is an involution; it
  fixes the divided powers `θ_i² / (q_i + q_i⁻¹)`, keeps the order of the factors, moves the
  `q`-commutator of type `A₂`, exchanges `_i r` with `r_i` and does not commute with the form.
* Weight spaces: monomials lie in the weight space of their word, `f_0` is the line of `1`,
  `θ_i` lies in `f_i` and not in `f_0`, and `1` does not lie in `f_i`.
* The grading: `f_ν f_ν' ⊆ f_(ν + ν')`; `_i r` and `r_i` send `f_(i + ν)` into `f_ν` and kill
  `f_ν` when `ν i = 0`; weight spaces of different weights are orthogonal, and `f` is the direct
  sum of its weight spaces; `f_(n i)` is the line of `θ_iⁿ`.
* Powers of a generator: `_i r (θ_i^(n+1)) = (1 + q_i⁻² + ⋯ + q_i⁻²ⁿ) θ_iⁿ`, Lusztig's value of
  `(θ_iⁿ, θ_iⁿ)`, `θ_iⁿ ≠ 0`, and in type `A₁` the value `(θ⁽²⁾, θ⁽²⁾) = ((1 - q²) (1 - q⁴))⁻¹`.
* Uniqueness: the bar involution, the form, `_i r` and `r_i` are the only maps with their rules.
* Relations: `θ_i θ_j = θ_j θ_i` for `i · j = 0`, and
  `(q_i + q_i⁻¹) θ_i θ_j θ_i - θ_i² θ_j - θ_j θ_i² = 0` for `i · i = 2 d` and `i · j = -d`, with
  `q_i = q ^ d`; the `θ_i` generate `f`.
* Type `B₂`, with symmetrizers `(1, 2)`: `(θ₂, θ₂) = (1 - q⁴)⁻¹` for the long root, whose
  quantum Serre relation `(q² + q⁻²) θ₂ θ₁ θ₂ = θ₂² θ₁ + θ₁ θ₂²` is taken at `q²`; the same
  expression with `q + q⁻¹` is not zero in `f`.
* The quantum group: every relation between the generators `F_i` of `U_q(𝔤)`, for the root
  lattice datum, holds between the `θ_i`, so the quantum Serre relations hold in `f` for every
  Cartan datum and `f` is a quotient of the negative part `U⁻`; in finite type the radical is
  exactly the ideal of these relations (the quantum Gabber–Kac theorem) and `f` is isomorphic to
  `U⁻` by `θ_i ↦ F_i`.
* The properties of `r_i` in Balagović–Kolb's account: it is the component `⊗ θ_i` of the
  comultiplication, the values on powers of generators, detection of zero, the intertwining with
  `_i r` by the antiautomorphism `σ` and by the bar involution, the commutator with `E_i` in
  `U_q(𝔤)`, and the agreement with the second map of the pairs of `SkewDerivations`.
* The defining rules of `r_i`, with weights: it is the only linear map that satisfies them.
-/

namespace QuantumGroup.LusztigAlgebraSanity

open LusztigAlgebraB

open FreeAlgebra

variable {I : Type*} (C : CartanDatum I)

/-- Every element of `f` is the class of an element of the free algebra. -/
theorem mk_surjective : Function.Surjective (mk C) :=
  Ideal.Quotient.mk_surjective

/-- Induction principle: a property of the classes of all elements of the free algebra holds on
all of `f`. -/
theorem induction_on {P : LusztigAlgebraB C → Prop} (x : LusztigAlgebraB C)
    (h : ∀ a : FreeAlgebra (RatFunc ℚ) I, P (mk C a)) : P x := by
  obtain ⟨a, rfl⟩ := mk_surjective C x
  exact h a

/-- The class of `x` in `f` is zero exactly when `x` lies in the radical of the form. -/
theorem mk_eq_zero_iff (x : FreeAlgebra (RatFunc ℚ) I) :
    mk C x = 0 ↔ ∀ y, LusztigFree.form C x y = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

/-- The class of the generator `θ_i` of the free algebra is the generator `θ_i` of `f`. -/
theorem mk_ι (i : I) : mk C (ι (RatFunc ℚ) i) = theta C i := rfl

/-- The value of an induced linear map on a class. -/
theorem liftLinear_mk {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    (g : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] M)
    (hg : ∀ x, (∀ y, LusztigFree.form C x y = 0) → g x = 0) (x : FreeAlgebra (RatFunc ℚ) I) :
    liftLinear C g hg (mk C x) = g x := rfl

/-- The form of `f` on classes is the form of the free algebra. -/
theorem form_mk (x y : FreeAlgebra (RatFunc ℚ) I) :
    form C (mk C x) (mk C y) = LusztigFree.form C x y := rfl

/-- `_i r` on a class is the class of `_i r`. -/
theorem der_mk (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    der C i (mk C x) = mk C (LusztigFree.der C i x) := rfl

/-- `r_i` on a class is the class of `r_i`. -/
theorem derRight_mk (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    derRight C i (mk C x) = mk C (LusztigFree.derRight C i x) := rfl

/-- The bar involution on a class is the class of the bar involution. -/
theorem bar_mk (x : FreeAlgebra (RatFunc ℚ) I) :
    bar C (mk C x) = mk C (LusztigFree.bar x) := rfl

/-- The form on `f` is symmetric. -/
theorem form_symm (x y : LusztigAlgebraB C) : form C x y = form C y x := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b => rw [form_mk, form_mk, LusztigFree.form_symm]

/-- The form on `f` is nondegenerate: an element orthogonal to everything is zero. -/
theorem eq_zero_of_form_eq_zero {x : LusztigAlgebraB C} (h : ∀ y, form C x y = 0) : x = 0 := by
  induction x using induction_on with
  | h a => exact (mk_eq_zero_iff C a).mpr fun y => by rw [← form_mk, h]

/-- `(1, 1) = 1`. -/
@[simp] theorem form_one_one : form C 1 1 = 1 := by
  rw [← map_one (mk C), form_mk, LusztigFree.form_one, map_one]

/-- The defining rule of the form: `(θ_i x, y) = (1 - q_i²)⁻¹ (x, _i r (y))`. -/
theorem form_theta_mul (i : I) (x y : LusztigAlgebraB C) :
    form C (theta C i * x) y =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * form C x (der C i y) := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b => rw [← mk_ι, ← map_mul, form_mk, der_mk, form_mk, LusztigFree.form_ι_mul]

/-- The form against right multiples: `(x θ_i, y) = (1 - q_i²)⁻¹ (x, r_i (y))`. -/
theorem form_mul_theta (i : I) (x y : LusztigAlgebraB C) :
    form C (x * theta C i) y =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * form C x (derRight C i y) := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b => rw [← mk_ι, ← map_mul, form_mk, derRight_mk, form_mk, LusztigFree.form_mul_ι]

/-- `_i r (1) = 0`. -/
@[simp] theorem der_one (i : I) : der C i 1 = 0 := by
  rw [← map_one (mk C), der_mk, LusztigFree.der_one, map_zero]

/-- `r_i (1) = 0`. -/
@[simp] theorem derRight_one (i : I) : derRight C i 1 = 0 := by
  rw [← map_one (mk C), derRight_mk, LusztigFree.derRight_one, map_zero]

open Classical in
/-- The defining rule of `_i r` on `f`: `_i r (θ_j x) = δ_ij x + q^(-i·j) θ_j _i r (x)`. -/
theorem der_theta_mul (i j : I) (x : LusztigAlgebraB C) :
    der C i (theta C j * x) = (if j = i then x else 0) +
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (theta C j * der C i x) := by
  induction x using induction_on with
  | h a =>
    rw [← mk_ι, ← map_mul, der_mk, LusztigFree.der_ι_mul, map_add, map_smul, map_mul, der_mk]
    split_ifs <;> simp

open Classical in
/-- `_i r (θ_j) = δ_ij`. -/
theorem der_theta (i j : I) : der C i (theta C j) = if j = i then 1 else 0 := by
  have h := der_theta_mul C i j 1
  rw [mul_one, der_one, mul_zero, smul_zero, add_zero] at h
  exact h

/-- The twist automorphism `τ_i` of `f`, with `τ_i θ_j = q^(-i·j) θ_j`: it multiplies an element
of weight `ν` by `q^(-i·ν)`. -/
noncomputable def twist (i : I) : LusztigAlgebraB C →ₐ[RatFunc ℚ] LusztigAlgebraB C :=
  Ideal.Quotient.liftₐ (LusztigFree.formRadical C) ((mk C).comp (LusztigFree.twist C i))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (LusztigFree.form_twist_eq_zero C i hx))

/-- `τ_i` on a class is the class of `τ_i`. -/
theorem twist_mk (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    twist C i (mk C x) = mk C (LusztigFree.twist C i x) := rfl

/-- `τ_i θ_j = q^(-i·j) θ_j`. -/
@[simp] theorem twist_theta (i j : I) :
    twist C i (theta C j) = ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • theta C j := by
  rw [← mk_ι, twist_mk, LusztigFree.twist_ι, map_smul]

/-- The Leibniz rule of `_i r` on `f`: `_i r (x y) = _i r (x) y + τ_i (x) _i r (y)`. -/
theorem der_mul (i : I) (x y : LusztigAlgebraB C) :
    der C i (x * y) = der C i x * y + twist C i x * der C i y := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b =>
      rw [← map_mul, der_mk, LusztigFree.der_mul, map_add, map_mul, map_mul, der_mk, der_mk,
        twist_mk]

/-- The Leibniz rule of `r_i` on `f`: `r_i (x y) = r_i (x) τ_i (y) + x r_i (y)`. -/
theorem derRight_mul (i : I) (x y : LusztigAlgebraB C) :
    derRight C i (x * y) = derRight C i x * twist C i y + x * derRight C i y := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b =>
      rw [← map_mul, derRight_mk, LusztigFree.derRight_mul, map_add, map_mul, map_mul,
        derRight_mk, derRight_mk, twist_mk]

open Classical in
/-- `r_i (θ_j) = δ_ij`. -/
theorem derRight_theta (i j : I) : derRight C i (theta C j) = if j = i then 1 else 0 := by
  rw [← mk_ι, derRight_mk, ← mul_one (ι (RatFunc ℚ) j), LusztigFree.derRight_ι_mul,
    LusztigFree.derRight_one, mul_zero, add_zero]
  split_ifs <;> simp

/-- `_i r` and `r_j` commute on `f`. -/
theorem der_derRight_comm (i j : I) (x : LusztigAlgebraB C) :
    der C i (derRight C j x) = derRight C j (der C i x) := by
  induction x using induction_on with
  | h a => rw [derRight_mk, der_mk, der_mk, derRight_mk, LusztigFree.der_derRight_comm]

/-- The bar involution fixes the generators `θ_i`. -/
@[simp] theorem bar_theta (i : I) : bar C (theta C i) = theta C i := by
  rw [← mk_ι, bar_mk, LusztigFree.bar_ι]

/-- The bar involution of `f` is an involution. -/
@[simp] theorem bar_bar (x : LusztigAlgebraB C) : bar C (bar C x) = x := by
  induction x using induction_on with
  | h a => rw [bar_mk, bar_mk, LusztigFree.bar_bar]

/-- The bar involution of `f` is semilinear over the bar involution of `ℚ(q)`. -/
theorem bar_smul (a : RatFunc ℚ) (x : LusztigAlgebraB C) :
    bar C (a • x) = ratFuncBar a • bar C x := by
  induction x using induction_on with
  | h b => rw [← map_smul, bar_mk, LusztigFree.bar_smul, map_smul, bar_mk]

/-- The bar involution of `f` on scalars. -/
theorem bar_algebraMap (a : RatFunc ℚ) :
    bar C (algebraMap (RatFunc ℚ) (LusztigAlgebraB C) a) =
      algebraMap (RatFunc ℚ) (LusztigAlgebraB C) (ratFuncBar a) := by
  rw [Algebra.algebraMap_eq_smul_one, bar_smul, map_one, ← Algebra.algebraMap_eq_smul_one]

/-- The bar involution of `f` is bijective. -/
theorem bar_bijective : Function.Bijective (bar C) :=
  Function.Involutive.bijective (bar_bar C)

/-! ### Values of the form and of the skew derivations -/

/-- `(θ_i, θ_i) = (1 - q_i²)⁻¹`. -/
theorem form_theta_theta_self (i : I) :
    form C (theta C i) (theta C i) = (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ := by
  classical
  have h := form_theta_mul C i 1 (theta C i)
  rwa [mul_one, der_theta, if_pos rfl, form_one_one, mul_one] at h

/-- `(θ_i, θ_j) = 0` for `i ≠ j`. -/
theorem form_theta_theta_of_ne {i j : I} (h : j ≠ i) : form C (theta C i) (theta C j) = 0 := by
  classical
  have h1 := form_theta_mul C i 1 (theta C j)
  rwa [mul_one, der_theta, if_neg h, map_zero, mul_zero] at h1

/-- The constant term of a left multiple of `θ_j` vanishes: `(1, θ_j y) = 0`. -/
theorem form_one_theta_mul (j : I) (y : LusztigAlgebraB C) : form C 1 (theta C j * y) = 0 := by
  rw [form_symm, form_theta_mul, der_one, map_zero, mul_zero]

/-- `(1, θ_j) = 0`. -/
theorem form_one_theta (j : I) : form C 1 (theta C j) = 0 := by
  have h := form_one_theta_mul C j 1
  rwa [mul_one] at h

/-- `f` is not the zero ring. -/
theorem one_ne_zero_in_f : (1 : LusztigAlgebraB C) ≠ 0 := by
  intro h
  have h1 := form_one_one C
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The generators `θ_i` are not zero. -/
theorem theta_ne_zero (i : I) : theta C i ≠ 0 := by
  intro h
  have h1 := form_theta_theta_self C i
  rw [h, map_zero] at h1
  exact inv_ne_zero (LusztigFree.one_sub_sq_ne_zero C i) h1.symm

/-- `θ_i` is not a scalar: `θ_i ≠ a • 1`. -/
theorem theta_ne_smul_one (i : I) (a : RatFunc ℚ) : theta C i ≠ a • (1 : LusztigAlgebraB C) := by
  classical
  intro h
  have h1 := congrArg (der C i) h
  rw [map_smul, der_one, smul_zero, der_theta, if_pos rfl] at h1
  exact one_ne_zero_in_f C h1

/-- An element of `f` without constant term that is killed by every `_i r` is zero. -/
theorem eq_zero_of_der_eq_zero {z : LusztigAlgebraB C} (h1 : form C 1 z = 0)
    (hd : ∀ k, der C k z = 0) : z = 0 := by
  refine eq_zero_of_form_eq_zero C fun y => ?_
  rw [form_symm]
  induction y using induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w =>
      cases w with
      | nil => rw [LusztigFree.word_nil, map_one]; exact h1
      | cons k w =>
        rw [LusztigFree.word_cons, map_mul, mk_ι, form_theta_mul, hd k, map_zero, mul_zero]
    | hadd a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
    | hsmul c a ha => rw [map_smul, map_smul, LinearMap.smul_apply, ha, smul_zero]

/-! ### Type `A₂`: the quantum Serre relation -/

/-- In type `A₂` the pairing of the two simple roots is `-1`. -/
theorem typeA_two_pairing : (CartanDatum.typeA 2).pairing 0 1 = -1 := by
  decide

/-- In type `A₂` the pairing of the two simple roots is `-1`. -/
theorem typeA_two_pairing' : (CartanDatum.typeA 2).pairing 1 0 = -1 := by
  decide

/-- In type `A₂` the pairing of a simple root with itself is `2`. -/
theorem typeA_two_pairing_self (i : Fin 2) : (CartanDatum.typeA 2).pairing i i = 2 := by
  fin_cases i <;> decide

/-- In type `A₂`, `_1 r (θ₁ θ₂) = θ₂`. -/
theorem typeA_two_der_theta_mul_theta :
    der (CartanDatum.typeA 2) 0 (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) =
      theta (CartanDatum.typeA 2) 1 := by
  classical
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  rw [der_theta_mul, if_pos rfl, der_theta, h10, if_false, mul_zero, smul_zero, add_zero]

/-- In type `A₂`, `_1 r (θ₂ θ₁) = q θ₂`. -/
theorem typeA_two_der_theta_mul_theta' :
    der (CartanDatum.typeA 2) 0 (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) =
      (RatFunc.X : RatFunc ℚ) • theta (CartanDatum.typeA 2) 1 := by
  classical
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  rw [der_theta_mul, h10, if_false, der_theta, if_pos rfl, mul_one, zero_add, typeA_two_pairing]
  simp

/-- In type `A₂`, `r_1 (θ₁ θ₂) = q θ₂`. -/
theorem typeA_two_derRight_theta_mul_theta :
    derRight (CartanDatum.typeA 2) 0
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) =
      (RatFunc.X : RatFunc ℚ) • theta (CartanDatum.typeA 2) 1 := by
  classical
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  rw [derRight_mul, derRight_theta, if_pos rfl, derRight_theta, h10, if_false, mul_zero, add_zero,
    one_mul, twist_theta, typeA_two_pairing]
  simp

/-- In type `A₂` the generators do not commute: `θ₁ θ₂ ≠ θ₂ θ₁`. -/
theorem typeA_two_theta_mul_theta_ne :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 ≠
      theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 := by
  intro h
  have h1 := congrArg (der (CartanDatum.typeA 2) 0) h
  rw [typeA_two_der_theta_mul_theta, typeA_two_der_theta_mul_theta'] at h1
  have h2 : ((1 : RatFunc ℚ) - RatFunc.X) • theta (CartanDatum.typeA 2) 1 = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact ratFunc_X_pow_ne_one one_ne_zero (by rw [pow_one]; exact (sub_eq_zero.mp h3).symm)
  · exact theta_ne_zero _ 1 h3

/-- In type `A₂` the quantum Serre relation `θ₁² θ₂ - (q + q⁻¹) θ₁ θ₂ θ₁ + θ₂ θ₁² = 0` holds in
`f`: the algebra `f` is a proper quotient of the free algebra. -/
theorem typeA_two_serre :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 -
      ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0) +
      theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 *
        theta (CartanDatum.typeA 2) 0 = 0 := by
  classical
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have e1 : (RatFunc.X : RatFunc ℚ) ^ (-(-1 : ℤ)) = RatFunc.X := by simp
  have e2 : (RatFunc.X : RatFunc ℚ) ^ (-(2 : ℤ)) = (RatFunc.X ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
  refine eq_zero_of_der_eq_zero _ ?_ ?_
  · simp only [map_add, map_sub, map_smul, mul_assoc, form_one_theta_mul, smul_zero, sub_zero,
      add_zero]
  · intro k
    fin_cases k
    · simp only [Fin.zero_eta, map_add, map_sub, map_smul, mul_assoc, der_theta_mul, der_theta,
        typeA_two_pairing, typeA_two_pairing_self, if_true, h10, if_false, mul_one, mul_zero,
        smul_zero, add_zero, zero_add, smul_add, smul_smul, mul_smul_comm]
      rw [e1, e2, mul_add, mul_smul_comm]
      generalize theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 = a
      generalize theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 = b
      have key : ∀ (c1 c2 : RatFunc ℚ), c1 = 0 → c2 = 0 → c1 • a + c2 • b = 0 := by
        intro c1 c2 h1 h2; rw [h1, h2, zero_smul, zero_smul, add_zero]
      rw [← key
        (1 + (RatFunc.X ^ 2)⁻¹ - (RatFunc.X + RatFunc.X⁻¹) * ((RatFunc.X ^ 2)⁻¹ * RatFunc.X))
        (-(RatFunc.X + RatFunc.X⁻¹) + RatFunc.X * (1 + (RatFunc.X ^ 2)⁻¹))
        (by field_simp; ring) (by field_simp; ring)]
      simp only [add_smul, sub_smul, neg_smul, one_smul, mul_smul, smul_add]
      abel
    · simp only [Fin.mk_one, map_add, map_sub, map_smul, mul_assoc, der_theta_mul, der_theta,
        typeA_two_pairing', typeA_two_pairing_self, if_true, h01, if_false, mul_one, mul_zero,
        smul_zero, add_zero, zero_add, smul_smul, mul_smul_comm]
      rw [e1]
      generalize theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 0 = a
      have key : ∀ c : RatFunc ℚ, c = 0 → c • a = 0 := by
        intro c h; rw [h, zero_smul]
      rw [← key (RatFunc.X * RatFunc.X - (RatFunc.X + RatFunc.X⁻¹) * RatFunc.X + 1)
        (by field_simp; ring)]
      simp only [add_smul, sub_smul, one_smul]

/-! ### Weight spaces -/

/-- Monomials lie in the weight space of their word. -/
theorem mk_word_mem_weightSpace (w : List I) :
    mk C (LusztigFree.word w) ∈ LusztigAlgebraB.weightSpace C (LusztigFree.weight w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

/-- `1` has weight `0`. -/
theorem one_mem_weightSpace : (1 : LusztigAlgebraB C) ∈ LusztigAlgebraB.weightSpace C 0 := by
  have h := mk_word_mem_weightSpace C ([] : List I)
  simpa [LusztigFree.word, LusztigFree.weight] using h

/-- `θ_i` has weight `i`. -/
theorem theta_mem_weightSpace (i : I) :
    theta C i ∈ LusztigAlgebraB.weightSpace C (Finsupp.single i 1) := by
  have h := mk_word_mem_weightSpace C [i]
  simpa [LusztigFree.word, LusztigFree.weight, mk_ι] using h

/-- The weight spaces span `f`. -/
theorem iSup_weightSpace : ⨆ ν, LusztigAlgebraB.weightSpace C ν = ⊤ := by
  have key : ∀ x : LusztigAlgebraB C, x ∈ ⨆ ν, LusztigAlgebraB.weightSpace C ν := by
    intro x
    induction x using induction_on with
    | h a =>
      induction a using LusztigFree.induction_word with
      | hw w => exact Submodule.mem_iSup_of_mem _ (mk_word_mem_weightSpace C w)
      | hadd a b ha hb => rw [map_add]; exact add_mem ha hb
      | hsmul c a ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  exact eq_top_iff.mpr fun x _ => key x

/-- A word of weight `0` is empty. -/
theorem eq_nil_of_weight_eq_zero {w : List I} (h : LusztigFree.weight w = 0) : w = [] := by
  cases w with
  | nil => rfl
  | cons j w =>
    exfalso
    have h1 := DFunLike.congr_fun h j
    simp [LusztigFree.weight] at h1

/-- A word of weight `i` is the word `i`. -/
theorem eq_singleton_of_weight_eq_single {w : List I} {i : I}
    (h : LusztigFree.weight w = Finsupp.single i 1) : w = [i] := by
  classical
  cases w with
  | nil =>
    exfalso
    have h1 := DFunLike.congr_fun h i
    simp [LusztigFree.weight] at h1
  | cons j w =>
    have hj : j = i := by
      by_contra hne
      have h1 := DFunLike.congr_fun h j
      simp [LusztigFree.weight, Ne.symm hne] at h1
    subst hj
    have hw : LusztigFree.weight w = 0 := by
      have e : LusztigFree.weight (j :: w) = Finsupp.single j 1 + LusztigFree.weight w := by
        simp [LusztigFree.weight]
      have h2 : Finsupp.single j 1 + LusztigFree.weight w = Finsupp.single j 1 + 0 := by
        rw [add_zero, ← e, h]
      exact add_left_cancel h2
    rw [eq_nil_of_weight_eq_zero hw]

/-- The weight space of weight `0` is the line of `1`. -/
theorem weightSpace_zero :
    LusztigAlgebraB.weightSpace C 0 = Submodule.span (RatFunc ℚ) {(1 : LusztigAlgebraB C)} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [eq_nil_of_weight_eq_zero hw, LusztigFree.word_nil, map_one]
    exact Submodule.subset_span rfl
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (one_mem_weightSpace C))

/-- The weight space of weight `i` is the line of `θ_i`. -/
theorem weightSpace_single (i : I) :
    LusztigAlgebraB.weightSpace C (Finsupp.single i 1) = Submodule.span (RatFunc ℚ) {theta C i} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [eq_singleton_of_weight_eq_single hw, LusztigFree.word_cons, LusztigFree.word_nil, mul_one,
      mk_ι]
    exact Submodule.subset_span rfl
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (theta_mem_weightSpace C i))

/-- `θ_i` does not have weight `0`. -/
theorem theta_not_mem_weightSpace_zero (i : I) : theta C i ∉ LusztigAlgebraB.weightSpace C 0 := by
  rw [weightSpace_zero]
  intro h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  exact theta_ne_smul_one C i a ha.symm

/-- `1` does not have weight `i`. -/
theorem one_not_mem_weightSpace_single (i : I) :
    (1 : LusztigAlgebraB C) ∉ LusztigAlgebraB.weightSpace C (Finsupp.single i 1) := by
  rw [weightSpace_single]
  intro h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  have h1 := congrArg (form C 1) ha
  rw [map_smul, form_one_theta, smul_zero, form_one_one] at h1
  exact zero_ne_one h1

/-! ### Closed values in type `A₁` -/

/-- In type `A₁`, `(1, 1) = 1`. -/
theorem typeA_one_form_one_one : form (CartanDatum.typeA 1) 1 1 = 1 :=
  form_one_one _

/-- In type `A₁`, `(1 - q²) (θ, θ) = 1`. -/
theorem typeA_one_form_theta_theta :
    (1 - (RatFunc.X : RatFunc ℚ) ^ 2) *
      form (CartanDatum.typeA 1) (theta (CartanDatum.typeA 1) 0)
        (theta (CartanDatum.typeA 1) 0) = 1 := by
  rw [form_theta_theta_self]
  have h := LusztigFree.one_sub_sq_ne_zero (CartanDatum.typeA 1) 0
  have h0 : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [h0, pow_one] at h ⊢
  exact mul_inv_cancel₀ h

/-- In type `A₁`, `f` is not the zero ring. -/
theorem typeA_one_one_ne_zero : (1 : LusztigAlgebraB (CartanDatum.typeA 1)) ≠ 0 :=
  one_ne_zero_in_f _

/-- In type `A₁`, the bar involution sends `q θ` to `q⁻¹ θ`. -/
theorem typeA_one_bar_X_smul_theta :
    bar (CartanDatum.typeA 1) ((RatFunc.X : RatFunc ℚ) • theta (CartanDatum.typeA 1) 0) =
      (RatFunc.X : RatFunc ℚ)⁻¹ • theta (CartanDatum.typeA 1) 0 := by
  rw [bar_smul, bar_theta, ratFuncBar_X]

/-- In type `A₁`, `θ` does not have weight `0`. -/
theorem typeA_one_theta_not_mem_weightSpace_zero :
    theta (CartanDatum.typeA 1) 0 ∉ LusztigAlgebraB.weightSpace (CartanDatum.typeA 1) 0 :=
  theta_not_mem_weightSpace_zero _ 0

/-- In type `A₁`, `1` does not have the weight of `θ`. -/
theorem typeA_one_one_not_mem_weightSpace_single :
    (1 : LusztigAlgebraB (CartanDatum.typeA 1)) ∉
      LusztigAlgebraB.weightSpace (CartanDatum.typeA 1) (Finsupp.single 0 1) :=
  one_not_mem_weightSpace_single _ 0

/-! ### Monomials and the grading -/

/-- The class of the monomial `θ_j θ_{i₁} ⋯ θ_{iₙ}` is `θ_j` times the class of
`θ_{i₁} ⋯ θ_{iₙ}`. -/
theorem mk_word_cons (j : I) (w : List I) :
    mk C (LusztigFree.word (j :: w)) = theta C j * mk C (LusztigFree.word w) := by
  rw [LusztigFree.word_cons, map_mul, mk_ι]

/-- The class of the monomial `θ_{i₁} ⋯ θ_{iₙ} θ_j` is the class of `θ_{i₁} ⋯ θ_{iₙ}` times
`θ_j`. -/
theorem mk_word_append_singleton (w : List I) (j : I) :
    mk C (LusztigFree.word (w ++ [j])) = mk C (LusztigFree.word w) * theta C j := by
  rw [LusztigFree.word_append, LusztigFree.word_cons, LusztigFree.word_nil, mul_one, map_mul,
    mk_ι]

/-- The weight of a word is the weight of its first letter plus the weight of the rest. -/
theorem weight_cons (j : I) (w : List I) :
    LusztigFree.weight (j :: w) = Finsupp.single j 1 + LusztigFree.weight w := by
  simp [LusztigFree.weight]

/-- The weight of a concatenation is the sum of the weights. -/
theorem weight_append (u w : List I) :
    LusztigFree.weight (u ++ w) = LusztigFree.weight u + LusztigFree.weight w := by
  simp [LusztigFree.weight]

/-- A weight `ν` with `ν j ≠ 0` is `j` plus a weight. -/
theorem exists_single_add {ν : I →₀ ℕ} {j : I} (h : ν j ≠ 0) :
    ∃ ν' : I →₀ ℕ, ν = Finsupp.single j 1 + ν' :=
  ⟨ν - Finsupp.single j 1, (add_tsub_cancel_of_le
    (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))).symm⟩

/-- Induction on a weight space: a property of the monomials of weight `ν` that is stable under
sums and scalar multiples holds on all of `f_ν`. -/
theorem weightSpace_induction {ν : I →₀ ℕ} {P : LusztigAlgebraB C → Prop}
    (hw : ∀ w : List I, LusztigFree.weight w = ν → P (mk C (LusztigFree.word w))) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (a : RatFunc ℚ) x, P x → P (a • x))
    {x : LusztigAlgebraB C} (hx : x ∈ LusztigAlgebraB.weightSpace C ν) : P x := by
  refine Submodule.span_induction (p := fun x _ => P x) ?_ h0 (fun x y _ _ => hadd x y)
    (fun a x _ => hsmul a x) hx
  rintro _ ⟨w, hw', rfl⟩
  exact hw w hw'

/-- The product of weight spaces: `f_ν f_ν' ⊆ f_(ν + ν')`. -/
theorem mul_mem_weightSpace {ν ν' : I →₀ ℕ} {x y : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) (hy : y ∈ LusztigAlgebraB.weightSpace C ν') :
    x * y ∈ LusztigAlgebraB.weightSpace C (ν + ν') := by
  refine weightSpace_induction C
    (P := fun x => x * y ∈ LusztigAlgebraB.weightSpace C (ν + ν')) (fun u hu => ?_)
    (by rw [zero_mul]; exact zero_mem _) (fun x z hx hz => by rw [add_mul]; exact add_mem hx hz)
    (fun a x hx => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx) hx
  refine weightSpace_induction C
    (P := fun y => mk C (LusztigFree.word u) * y ∈ LusztigAlgebraB.weightSpace C (ν + ν'))
    (fun w hw => ?_)
    (by rw [mul_zero]; exact zero_mem _) (fun y z hy hz => by rw [mul_add]; exact add_mem hy hz)
    (fun a y hy => by rw [mul_smul_comm]; exact Submodule.smul_mem _ a hy) hy
  rw [← map_mul, ← LusztigFree.word_append, ← hu, ← hw, ← weight_append]
  exact mk_word_mem_weightSpace C (u ++ w)

/-- `θ_iⁿ` has weight `n i`. -/
theorem theta_pow_mem_weightSpace (i : I) (n : ℕ) :
    theta C i ^ n ∈ LusztigAlgebraB.weightSpace C (Finsupp.single i n) := by
  induction n with
  | zero => rw [pow_zero, Finsupp.single_zero]; exact one_mem_weightSpace C
  | succ n ih =>
    rw [pow_succ, Finsupp.single_add]
    exact mul_mem_weightSpace C ih (theta_mem_weightSpace C i)

/-! ### The skew derivations and the grading -/

/-- `_i r` kills the monomials whose weight does not contain `i`. -/
theorem der_mk_word_eq_zero (i : I) (w : List I) (h : LusztigFree.weight w i = 0) :
    der C i (mk C (LusztigFree.word w)) = 0 := by
  classical
  induction w with
  | nil => rw [LusztigFree.word_nil, map_one, der_one]
  | cons j w ih =>
    rw [weight_cons, Finsupp.add_apply, Nat.add_eq_zero_iff] at h
    have hj : j ≠ i := by
      rintro rfl
      simp at h
    rw [mk_word_cons, der_theta_mul, if_neg hj, ih h.2, mul_zero, smul_zero, add_zero]

/-- `_i r` sends a monomial of weight `ν + i` into `f_ν`. -/
theorem der_mk_word_mem_weightSpace (i : I) (w : List I) :
    ∀ ν : I →₀ ℕ, LusztigFree.weight w = Finsupp.single i 1 + ν →
      der C i (mk C (LusztigFree.word w)) ∈ LusztigAlgebraB.weightSpace C ν := by
  classical
  induction w with
  | nil =>
    intro ν _
    rw [LusztigFree.word_nil, map_one, der_one]
    exact zero_mem _
  | cons j w ih =>
    intro ν h
    rw [weight_cons] at h
    rw [mk_word_cons, der_theta_mul]
    by_cases hj : j = i
    · subst hj
      have hw : LusztigFree.weight w = ν := add_left_cancel h
      rw [if_pos rfl]
      refine add_mem (hw ▸ mk_word_mem_weightSpace C w) (Submodule.smul_mem _ _ ?_)
      by_cases hν : ν j = 0
      · rw [der_mk_word_eq_zero C j w (by rw [hw]; exact hν), mul_zero]
        exact zero_mem _
      · obtain ⟨ν', rfl⟩ := exists_single_add hν
        exact mul_mem_weightSpace C (theta_mem_weightSpace C j) (ih ν' hw)
    · rw [if_neg hj, zero_add]
      refine Submodule.smul_mem _ _ ?_
      have hν : ν j ≠ 0 := by
        have h1 := DFunLike.congr_fun h j
        simp [Ne.symm hj] at h1
        omega
      obtain ⟨ν', rfl⟩ := exists_single_add hν
      have hw : LusztigFree.weight w = Finsupp.single i 1 + ν' := by
        apply add_left_cancel (a := Finsupp.single j 1)
        rw [h, add_left_comm]
      exact mul_mem_weightSpace C (theta_mem_weightSpace C j) (ih ν' hw)

/-- `_i r` lowers the weight by `i`: it sends `f_(i + ν)` into `f_ν`. -/
theorem der_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C (Finsupp.single i 1 + ν)) :
    der C i x ∈ LusztigAlgebraB.weightSpace C ν := by
  have key : (LusztigAlgebraB.weightSpace C (Finsupp.single i 1 + ν)).map (der C i) ≤
      LusztigAlgebraB.weightSpace C ν := by
    refine (Submodule.map_span_le _ _ _).mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    exact der_mk_word_mem_weightSpace C i w ν hw
  exact key (Submodule.mem_map_of_mem hx)

/-- `_i r` kills the weight spaces `f_ν` with `ν i = 0`. -/
theorem der_eq_zero_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} (hν : ν i = 0) {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) : der C i x = 0 := by
  refine weightSpace_induction C (P := fun x => der C i x = 0) (fun w hw => ?_) (map_zero _)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    (fun a x hx => by rw [map_smul, hx, smul_zero]) hx
  exact der_mk_word_eq_zero C i w (by rw [hw]; exact hν)

open Classical in
/-- The rule of `r_i` on right multiples, Lusztig's `r_i (x y) = v^(i·|y|) r_i (x) y + x r_i (y)`
for `y = θ_j`: `r_i (x θ_j) = q^(-i·j) r_i (x) θ_j + δ_ij x`. -/
theorem derRight_mul_theta (i j : I) (x : LusztigAlgebraB C) :
    derRight C i (x * theta C j) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (derRight C i x * theta C j) +
        (if j = i then x else 0) := by
  rw [derRight_mul, twist_theta, derRight_theta, mul_smul_comm]
  split_ifs <;> simp

/-- `r_i` kills the monomials whose weight does not contain `i`. -/
theorem derRight_mk_word_eq_zero (i : I) (w : List I) (h : LusztigFree.weight w i = 0) :
    derRight C i (mk C (LusztigFree.word w)) = 0 := by
  classical
  induction w using List.reverseRecOn with
  | nil => rw [LusztigFree.word_nil, map_one, derRight_one]
  | append_singleton w j ih =>
    rw [weight_append, Finsupp.add_apply, Nat.add_eq_zero_iff] at h
    have hj : j ≠ i := by
      rintro rfl
      simp [LusztigFree.weight] at h
    rw [mk_word_append_singleton, derRight_mul_theta, if_neg hj, ih h.1, zero_mul, smul_zero,
      add_zero]

/-- `r_i` sends a monomial of weight `ν + i` into `f_ν`. -/
theorem derRight_mk_word_mem_weightSpace (i : I) (w : List I) :
    ∀ ν : I →₀ ℕ, LusztigFree.weight w = Finsupp.single i 1 + ν →
      derRight C i (mk C (LusztigFree.word w)) ∈ LusztigAlgebraB.weightSpace C ν := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    intro ν _
    rw [LusztigFree.word_nil, map_one, derRight_one]
    exact zero_mem _
  | append_singleton w j ih =>
    intro ν h
    have hwj : LusztigFree.weight (w ++ [j]) = Finsupp.single j 1 + LusztigFree.weight w := by
      rw [weight_append, add_comm]
      simp [LusztigFree.weight]
    rw [hwj] at h
    rw [mk_word_append_singleton, derRight_mul_theta]
    by_cases hj : j = i
    · subst hj
      have hw : LusztigFree.weight w = ν := add_left_cancel h
      rw [if_pos rfl]
      refine add_mem (Submodule.smul_mem _ _ ?_) (hw ▸ mk_word_mem_weightSpace C w)
      by_cases hν : ν j = 0
      · rw [derRight_mk_word_eq_zero C j w (by rw [hw]; exact hν), zero_mul]
        exact zero_mem _
      · obtain ⟨ν', rfl⟩ := exists_single_add hν
        rw [add_comm]
        exact mul_mem_weightSpace C (ih ν' hw) (theta_mem_weightSpace C j)
    · rw [if_neg hj, add_zero]
      refine Submodule.smul_mem _ _ ?_
      have hν : ν j ≠ 0 := by
        have h1 := DFunLike.congr_fun h j
        simp [Ne.symm hj] at h1
        omega
      obtain ⟨ν', rfl⟩ := exists_single_add hν
      have hw : LusztigFree.weight w = Finsupp.single i 1 + ν' := by
        apply add_left_cancel (a := Finsupp.single j 1)
        rw [h, add_left_comm]
      rw [add_comm]
      exact mul_mem_weightSpace C (ih ν' hw) (theta_mem_weightSpace C j)

/-- `r_i` lowers the weight by `i`: it sends `f_(i + ν)` into `f_ν`. -/
theorem derRight_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C (Finsupp.single i 1 + ν)) :
    derRight C i x ∈ LusztigAlgebraB.weightSpace C ν := by
  have key : (LusztigAlgebraB.weightSpace C (Finsupp.single i 1 + ν)).map (derRight C i) ≤
      LusztigAlgebraB.weightSpace C ν := by
    refine (Submodule.map_span_le _ _ _).mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    exact derRight_mk_word_mem_weightSpace C i w ν hw
  exact key (Submodule.mem_map_of_mem hx)

/-! ### Orthogonality and independence of the weight spaces -/

/-- A monomial is orthogonal to the weight spaces of the other weights. -/
theorem form_mk_word_eq_zero (u : List I) :
    ∀ ν : I →₀ ℕ, ν ≠ LusztigFree.weight u → ∀ y ∈ LusztigAlgebraB.weightSpace C ν,
      form C (mk C (LusztigFree.word u)) y = 0 := by
  induction u with
  | nil =>
    intro ν hν y hy
    rw [LusztigFree.word_nil, map_one]
    refine weightSpace_induction C (P := fun y => form C 1 y = 0) (fun w hw => ?_) (map_zero _)
      (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a x hx => by rw [map_smul, hx, smul_zero]) hy
    cases w with
    | nil => exact absurd hw.symm hν
    | cons j w => rw [mk_word_cons, form_one_theta_mul]
  | cons i u ih =>
    intro ν hν y hy
    rw [mk_word_cons, form_theta_mul]
    by_cases hi : ν i = 0
    · rw [der_eq_zero_of_mem_weightSpace C i hi hy, map_zero, mul_zero]
    · obtain ⟨ν', rfl⟩ := exists_single_add hi
      have hν' : ν' ≠ LusztigFree.weight u := by
        rintro rfl
        exact hν (weight_cons i u).symm
      rw [ih ν' hν' _ (der_mem_weightSpace C i hy), mul_zero]

/-- Weight spaces of different weights are orthogonal for the form. -/
theorem form_eq_zero_of_mem_weightSpace {ν ν' : I →₀ ℕ} (h : ν ≠ ν') {x y : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) (hy : y ∈ LusztigAlgebraB.weightSpace C ν') :
    form C x y = 0 := by
  refine weightSpace_induction C (P := fun x => form C x y = 0) (fun u hu => ?_)
    (by rw [map_zero, LinearMap.zero_apply])
    (fun x z hx hz => by rw [map_add, LinearMap.add_apply, hx, hz, add_zero])
    (fun a x hx => by rw [map_smul, LinearMap.smul_apply, hx, smul_zero]) hx
  exact form_mk_word_eq_zero C u ν' (by rw [hu]; exact h.symm) y hy

/-- The constant term `(1, x)` vanishes on the weight spaces of nonzero weight. -/
theorem form_one_eq_zero_of_mem_weightSpace {ν : I →₀ ℕ} (h : ν ≠ 0) {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) : form C 1 x = 0 :=
  form_eq_zero_of_mem_weightSpace C h.symm (one_mem_weightSpace C) hx

/-- An element orthogonal to every weight space is zero. -/
theorem eq_zero_of_form_weightSpace_eq_zero {x : LusztigAlgebraB C}
    (h : ∀ (ν : I →₀ ℕ), ∀ y ∈ LusztigAlgebraB.weightSpace C ν, form C x y = 0) : x = 0 := by
  refine eq_zero_of_form_eq_zero C fun y => ?_
  induction y using induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w => exact h _ _ (mk_word_mem_weightSpace C w)
    | hadd a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | hsmul c a ha => rw [map_smul, map_smul, ha, smul_zero]

/-- Weight spaces of different weights meet in `0`. -/
theorem weightSpace_inf_weightSpace {ν ν' : I →₀ ℕ} (h : ν ≠ ν') :
    LusztigAlgebraB.weightSpace C ν ⊓ LusztigAlgebraB.weightSpace C ν' = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  refine eq_zero_of_form_weightSpace_eq_zero C fun μ y hy => ?_
  by_cases hμ : ν = μ
  · exact form_eq_zero_of_mem_weightSpace C (hμ ▸ h.symm) hx.2 hy
  · exact form_eq_zero_of_mem_weightSpace C hμ hx.1 hy

/-- The weight spaces are independent. -/
theorem iSupIndep_weightSpace : iSupIndep (LusztigAlgebraB.weightSpace C) := by
  intro ν
  refine Submodule.disjoint_def.mpr fun x hx hx' => ?_
  have hle : (⨆ (μ) (_ : μ ≠ ν), LusztigAlgebraB.weightSpace C μ) ≤
      ⨅ z ∈ LusztigAlgebraB.weightSpace C ν, LinearMap.ker ((form C).flip z) :=
    iSup₂_le fun μ hμ x hx => by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply]
      exact fun z hz => form_eq_zero_of_mem_weightSpace C hμ hx hz
  have hx'' := hle hx'
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply] at hx''
  refine eq_zero_of_form_weightSpace_eq_zero C fun μ y hy => ?_
  by_cases hμ : ν = μ
  · subst hμ
    exact hx'' y hy
  · exact form_eq_zero_of_mem_weightSpace C hμ hx hy

open Classical in
/-- The weight space decomposition: `f` is the direct sum of its weight spaces `f_ν`. -/
theorem isInternal_weightSpace : DirectSum.IsInternal (LusztigAlgebraB.weightSpace C) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_weightSpace C, iSup_weightSpace C⟩

/-! ### Powers of a generator -/

/-- `q^(-i·i) = q_i⁻²`, with `q_i = q^(d_i)`. -/
theorem X_zpow_neg_pairing_self (i : I) :
    (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i) = (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ := by
  rw [CartanDatum.pairing, C.cartan_diag, zpow_neg, ← pow_mul, ← zpow_natCast]
  push_cast
  rfl

/-- `_i r (θ_i^(n+1)) = (1 + q_i⁻² + ⋯ + q_i⁻²ⁿ) θ_iⁿ`. -/
theorem der_theta_pow_succ (i : I) (n : ℕ) :
    der C i (theta C i ^ (n + 1)) =
      (∑ k ∈ Finset.range (n + 1), (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ ^ k) •
        theta C i ^ n := by
  classical
  induction n with
  | zero => simp [der_theta]
  | succ n ih =>
    rw [pow_succ' (theta C i) (n + 1), der_theta_mul, if_pos rfl, ih, X_zpow_neg_pairing_self,
      mul_smul_comm, smul_smul, ← pow_succ' (theta C i) n, Finset.sum_range_succ' _ (n + 1),
      add_smul, pow_zero, one_smul, add_comm, Finset.mul_sum]
    simp only [pow_succ']

/-- The recursion for the form on the powers of a generator:
`(θ_i^(n+1), θ_i^(n+1)) = (1 - q_i²)⁻¹ (1 + q_i⁻² + ⋯ + q_i⁻²ⁿ) (θ_iⁿ, θ_iⁿ)`. -/
theorem form_theta_pow_succ (i : I) (n : ℕ) :
    form C (theta C i ^ (n + 1)) (theta C i ^ (n + 1)) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ *
        ((∑ k ∈ Finset.range (n + 1), (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ ^ k) *
          form C (theta C i ^ n) (theta C i ^ n)) := by
  have h := form_theta_mul C i (theta C i ^ n) (theta C i ^ (n + 1))
  rw [← pow_succ'] at h
  rw [h, der_theta_pow_succ, map_smul, smul_eq_mul]

/-- A positive power of `q_i` is not zero and its square is not `1`. -/
theorem qi_pow_ne (i : I) {m : ℕ} (hm : m ≠ 0) :
    ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ m ≠ 0 ∧
      (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ m) ^ 2 ≠ 1 := by
  refine ⟨pow_ne_zero _ (pow_ne_zero _ RatFunc.X_ne_zero), ?_⟩
  rw [← pow_mul, ← pow_mul]
  exact ratFunc_X_pow_ne_one
    (Nat.mul_ne_zero (C.d_pos i).ne' (Nat.mul_ne_zero hm two_ne_zero))

/-- Lusztig's value of the form on the powers of a generator, for `q = v⁻¹`:
`(θ_iⁿ, θ_iⁿ) = ∏_{s=1}^{n} [s]_i² (1 - q_i^(2s))⁻¹` with
`[s]_i = (q_i^s - q_i^(-s)) / (q_i - q_i⁻¹)`, that is
`(θ_i^(n), θ_i^(n)) = ∏_{s=1}^{n} (1 - q_i^(2s))⁻¹` for the divided power
`θ_i^(n) = θ_iⁿ / [n]_i!`. -/
theorem form_theta_pow (i : I) (n : ℕ) :
    form C (theta C i ^ n) (theta C i ^ n) =
      ∏ s ∈ Finset.range n,
        (((((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (s + 1) -
              (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (s + 1))⁻¹) /
            ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)) ^ 2 /
          (1 - (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (s + 1)) ^ 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ *
        (∑ k ∈ Finset.range (n + 1), (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ ^ k) =
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (n + 1) -
            (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (n + 1))⁻¹) /
          ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)) ^ 2 /
        (1 - (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (n + 1)) ^ 2) := by
      obtain ⟨hQ0, hQ1⟩ := qi_pow_ne C i one_ne_zero
      obtain ⟨hy0, hy1⟩ := qi_pow_ne C i (Nat.succ_ne_zero n)
      rw [pow_one] at hQ0 hQ1
      generalize (RatFunc.X : RatFunc ℚ) ^ C.d i = Q at hQ0 hQ1 hy0 hy1 ⊢
      have hx : (Q ^ 2)⁻¹ ≠ 1 := fun h => hQ1 (inv_eq_one.mp h)
      rw [geom_sum_eq hx, inv_pow, ← pow_mul, mul_comm 2 (n + 1), pow_mul]
      generalize Q ^ (n + 1) = y at hy0 hy1 ⊢
      have h1 : 1 - Q ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hQ1)
      have h2 : 1 - y ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
      have h3 : (Q ^ 2)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hx
      have h4 : Q - Q⁻¹ ≠ 0 := by
        intro h
        apply hQ1
        have h5 : Q = Q⁻¹ := sub_eq_zero.mp h
        rw [pow_two]
        nth_rewrite 2 [h5]
        exact mul_inv_cancel₀ hQ0
      field_simp
      ring
    rw [form_theta_pow_succ, ih, Finset.prod_range_succ, ← hstep]
    ring

/-- The form is not zero on the powers of a generator: `(θ_iⁿ, θ_iⁿ) ≠ 0`. -/
theorem form_theta_pow_ne_zero (i : I) (n : ℕ) : form C (theta C i ^ n) (theta C i ^ n) ≠ 0 := by
  rw [form_theta_pow]
  refine Finset.prod_ne_zero_iff.mpr fun s _ => ?_
  obtain ⟨hQ0, hQ1⟩ := qi_pow_ne C i one_ne_zero
  obtain ⟨hy0, hy1⟩ := qi_pow_ne C i (Nat.succ_ne_zero s)
  rw [pow_one] at hQ0 hQ1
  have key : ∀ y : RatFunc ℚ, y ≠ 0 → y ^ 2 ≠ 1 → y - y⁻¹ ≠ 0 := by
    intro y h0 h1 h
    apply h1
    have h5 : y = y⁻¹ := sub_eq_zero.mp h
    rw [pow_two]
    nth_rewrite 2 [h5]
    exact mul_inv_cancel₀ h0
  exact div_ne_zero (pow_ne_zero 2 (div_ne_zero (key _ hy0 hy1) (key _ hQ0 hQ1)))
    (sub_ne_zero.mpr (Ne.symm hy1))

/-- The powers of a generator are not zero in `f`. -/
theorem theta_pow_ne_zero (i : I) (n : ℕ) : theta C i ^ n ≠ 0 := by
  intro h
  apply form_theta_pow_ne_zero C i n
  rw [h, map_zero]

/-- In type `A₁`, `(1 - q²)² (θ², θ²) = 1 + q⁻²`. -/
theorem typeA_one_form_theta_sq :
    (1 - (RatFunc.X : RatFunc ℚ) ^ 2) ^ 2 *
      form (CartanDatum.typeA 1) (theta (CartanDatum.typeA 1) 0 ^ 2)
        (theta (CartanDatum.typeA 1) 0 ^ 2) = 1 + ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ := by
  have h := LusztigFree.one_sub_sq_ne_zero (CartanDatum.typeA 1) 0
  have h0 : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [form_theta_pow_succ, ← zero_add 1, form_theta_pow_succ, pow_zero, form_one_one]
  rw [h0, pow_one] at h ⊢
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add, mul_one]
  field_simp

/-- In type `A₁`, Lusztig's value `(θ⁽²⁾, θ⁽²⁾) = ((1 - q²) (1 - q⁴))⁻¹` for the divided power
`θ⁽²⁾ = θ² / (q + q⁻¹)`. -/
theorem typeA_one_form_divided_sq :
    form (CartanDatum.typeA 1)
        (((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ • theta (CartanDatum.typeA 1) 0 ^ 2)
        (((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ • theta (CartanDatum.typeA 1) 0 ^ 2) =
      ((1 - (RatFunc.X : RatFunc ℚ) ^ 2) * (1 - (RatFunc.X : RatFunc ℚ) ^ 4))⁻¹ := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h2 : 1 - (RatFunc.X : RatFunc ℚ) ^ 2 ≠ 0 := ratFunc_one_sub_X_pow_ne_zero two_ne_zero
  have h4 : 1 - (RatFunc.X : RatFunc ℚ) ^ 4 ≠ 0 := ratFunc_one_sub_X_pow_ne_zero (by norm_num)
  have h2' : 1 + (RatFunc.X : RatFunc ℚ) ^ 2 ≠ 0 := by
    intro h
    apply h4
    linear_combination (1 - (RatFunc.X : RatFunc ℚ) ^ 2) * h
  have h2'' : (RatFunc.X : RatFunc ℚ) ^ 2 + 1 ≠ 0 := by rwa [add_comm]
  have hs : (RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹ ≠ 0 := by
    intro h
    apply h2'
    field_simp at h
    linear_combination h
  have h := typeA_one_form_theta_sq
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  generalize form (CartanDatum.typeA 1) (theta (CartanDatum.typeA 1) 0 ^ 2)
    (theta (CartanDatum.typeA 1) 0 ^ 2) = a at h ⊢
  have ha : a = (1 + ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) / (1 - (RatFunc.X : RatFunc ℚ) ^ 2) ^ 2 := by
    rw [← h]
    field_simp
  rw [ha]
  field_simp
  ring

/-! ### The bar involution, continued -/

/-- The bar involution fixes the monomials. -/
theorem bar_mk_word (w : List I) :
    bar C (mk C (LusztigFree.word w)) = mk C (LusztigFree.word w) := by
  rw [bar_mk, LusztigFree.bar_word]

/-- The bar involution sends `qⁿ x` to `q⁻ⁿ x̄`. -/
theorem bar_X_zpow_smul (n : ℤ) (x : LusztigAlgebraB C) :
    bar C (((RatFunc.X : RatFunc ℚ) ^ n) • x) = ((RatFunc.X : RatFunc ℚ) ^ (-n)) • bar C x := by
  rw [bar_smul, ratFuncBar_X_zpow]

/-- The bar involution is characterised by its properties: it is the only ring endomorphism of
`f` that fixes the `θ_i` and is semilinear over `q ↦ q⁻¹`. -/
theorem bar_unique (φ : LusztigAlgebraB C →+* LusztigAlgebraB C)
    (hθ : ∀ i, φ (theta C i) = theta C i)
    (hφ : ∀ (a : RatFunc ℚ) (x : LusztigAlgebraB C), φ (a • x) = ratFuncBar a • φ x) :
    φ = bar C := by
  ext x
  induction x using induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w =>
      rw [bar_mk_word]
      induction w with
      | nil => rw [LusztigFree.word_nil, map_one, map_one]
      | cons j w ih => rw [mk_word_cons, map_mul, hθ, ih]
    | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | hsmul c a ha => rw [map_smul, hφ, bar_smul, ha]

/-- The bar involution is not `ℚ(q)`-linear: it does not fix `q • 1`. -/
theorem bar_X_smul_one_ne :
    bar C ((RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB C)) ≠
      (RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB C) := by
  intro h
  rw [bar_smul, map_one, ratFuncBar_X] at h
  have h1 := congrArg (form C 1) h
  rw [map_smul, map_smul, form_one_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
  apply ratFunc_X_pow_ne_one (n := 2) two_ne_zero
  rw [pow_two]
  nth_rewrite 1 [← h1]
  exact inv_mul_cancel₀ RatFunc.X_ne_zero

/-- The bar involution preserves the weight spaces. -/
theorem bar_mem_weightSpace {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) : bar C x ∈ LusztigAlgebraB.weightSpace C ν := by
  refine weightSpace_induction C (P := fun x => bar C x ∈ LusztigAlgebraB.weightSpace C ν)
    (fun w hw => ?_)
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun a x hx => by rw [bar_smul]; exact Submodule.smul_mem _ _ hx) hx
  rw [bar_mk_word, ← hw]
  exact mk_word_mem_weightSpace C w

/-! ### The relations of Serre type -/

/-- Generators with `i · j = 0` commute in `f`: the element `θ_i θ_j - θ_j θ_i` of the free
algebra lies in the radical of the form. -/
theorem theta_mul_theta_comm {i j : I} (h : C.pairing i j = 0) :
    theta C i * theta C j = theta C j * theta C i := by
  classical
  have h' : C.pairing j i = 0 := by
    rw [← h]
    exact C.symm j i
  rw [← sub_eq_zero]
  refine eq_zero_of_der_eq_zero C ?_ fun k => ?_
  · rw [map_sub, form_one_theta_mul, form_one_theta_mul, sub_zero]
  · rw [map_sub, der_theta_mul, der_theta_mul, der_theta, der_theta]
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi
      subst hj
      exact sub_self _
    · subst hi
      simp [hj, h]
    · subst hj
      simp [hi, h']
    · simp [hi, hj]

/-- In type `A₃` the first and the third generator commute. -/
theorem typeA_three_theta_mul_theta_comm :
    theta (CartanDatum.typeA 3) 0 * theta (CartanDatum.typeA 3) 2 =
      theta (CartanDatum.typeA 3) 2 * theta (CartanDatum.typeA 3) 0 :=
  theta_mul_theta_comm _ (by decide)

/-- The quantum Serre relation for `i · i = 2 d` and `i · j = -d`, where `d = d_i` is the
symmetrizer of `i`: `(q_i + q_i⁻¹) θ_i θ_j θ_i - θ_i² θ_j - θ_j θ_i² = 0` in `f`, with
`q_i = q ^ d`. -/
theorem theta_serre_of_pairing {i j : I} (d : ℕ) (hd : 0 < d) (hi : C.pairing i i = 2 * d)
    (hij : C.pairing i j = -d) :
    ((RatFunc.X : RatFunc ℚ) ^ d + (RatFunc.X ^ d)⁻¹) • (theta C i * theta C j * theta C i) -
      theta C i * theta C i * theta C j - theta C j * theta C i * theta C i = 0 := by
  classical
  have hw : (RatFunc.X : RatFunc ℚ) ^ d ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hji : C.pairing j i = -d := by
    rw [← hij]
    exact C.symm j i
  have hne : j ≠ i := by
    rintro rfl
    rw [hi] at hij
    omega
  have e1 : (RatFunc.X : RatFunc ℚ) ^ (-(-(d : ℤ))) = RatFunc.X ^ d := by
    rw [neg_neg, zpow_natCast]
  have e2 : (RatFunc.X : RatFunc ℚ) ^ (-(2 * (d : ℤ))) = ((RatFunc.X ^ d) ^ 2)⁻¹ := by
    rw [zpow_neg, mul_comm, zpow_mul, zpow_natCast, zpow_ofNat]
  refine eq_zero_of_der_eq_zero C ?_ fun k => ?_
  · simp only [map_sub, map_smul, mul_assoc, form_one_theta_mul, smul_zero, sub_zero]
  · simp only [map_sub, map_smul, mul_assoc, der_theta_mul, der_theta]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · exact absurd (hjk.trans hik.symm) hne
    · subst hik
      simp only [if_true, if_neg hne, hi, hij, e1, e2, mul_zero, mul_one, smul_zero, add_zero,
        zero_add, mul_smul_comm, smul_smul, mul_add, smul_add]
      generalize (RatFunc.X : RatFunc ℚ) ^ d = w at hw ⊢
      generalize theta C i * theta C j = a
      generalize theta C j * theta C i = b
      have key : ∀ c1 c2 : RatFunc ℚ, c1 = 0 → c2 = 0 → c1 • a + c2 • b = 0 := by
        intro c1 c2 h1 h2
        rw [h1, h2, zero_smul, zero_smul, add_zero]
      rw [← key ((w + w⁻¹) * ((w ^ 2)⁻¹ * w) - 1 - (w ^ 2)⁻¹) (w + w⁻¹ - w - w * (w ^ 2)⁻¹)
        (by field_simp; ring) (by field_simp; ring)]
      simp only [add_smul, sub_smul, one_smul]
      abel
    · subst hjk
      simp only [if_true, if_neg (Ne.symm hne), hji, e1, mul_zero, mul_one, smul_zero, add_zero,
        zero_add, mul_smul_comm, smul_smul]
      generalize (RatFunc.X : RatFunc ℚ) ^ d = w at hw ⊢
      generalize theta C i * theta C i = a
      have key : ∀ c : RatFunc ℚ, c = 0 → c • a = 0 := by
        intro c h
        rw [h, zero_smul]
      rw [← key ((w + w⁻¹) * w - w * w - 1) (by field_simp; ring)]
      simp only [sub_smul, one_smul]
    · simp only [if_neg hik, if_neg hjk, mul_zero, smul_zero, add_zero, sub_zero]

/-- The quantum Serre relation for `i · i = 2` and `i · j = -1`:
`(q + q⁻¹) θ_i θ_j θ_i - θ_i² θ_j - θ_j θ_i² = 0` in `f`, so that this element of the free
algebra lies in the radical of the form. -/
theorem theta_serre_of_pairing_eq_neg_one {i j : I} (hi : C.pairing i i = 2)
    (hij : C.pairing i j = -1) :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) • (theta C i * theta C j * theta C i) -
      theta C i * theta C i * theta C j - theta C j * theta C i * theta C i = 0 := by
  have h := theta_serre_of_pairing C 1 one_pos (by rw [hi]; norm_num) (by rw [hij]; norm_num)
  rwa [pow_one] at h

/-! ### Type `B₂`: the symmetrizers enter the relations -/

/-- In type `B₂` the pairings are `1 · 1 = 2` (short root), `2 · 2 = 4` (long root) and
`1 · 2 = 2 · 1 = -2`. -/
theorem typeB2_pairing :
    CartanDatum.typeB2.pairing 0 0 = 2 ∧ CartanDatum.typeB2.pairing 1 1 = 4 ∧
      CartanDatum.typeB2.pairing 0 1 = -2 ∧ CartanDatum.typeB2.pairing 1 0 = -2 := by
  decide

/-- In type `B₂` the long generator has `(θ₂, θ₂) = (1 - q⁴)⁻¹` and the short one
`(θ₁, θ₁) = (1 - q²)⁻¹`. -/
theorem typeB2_form_theta_theta :
    form CartanDatum.typeB2 (theta CartanDatum.typeB2 1) (theta CartanDatum.typeB2 1) =
        (1 - (RatFunc.X : RatFunc ℚ) ^ 4)⁻¹ ∧
      form CartanDatum.typeB2 (theta CartanDatum.typeB2 0) (theta CartanDatum.typeB2 0) =
        (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ := by
  have h1 : CartanDatum.typeB2.d 1 = 2 := rfl
  have h0 : CartanDatum.typeB2.d 0 = 1 := rfl
  constructor
  · rw [form_theta_theta_self, h1, ← pow_mul]
  · rw [form_theta_theta_self, h0, pow_one]

/-- In type `B₂` the quantum Serre relation of the long root is taken at `q₂ = q²`:
`(q² + q⁻²) θ₂ θ₁ θ₂ - θ₂² θ₁ - θ₁ θ₂² = 0` in `f`. -/
theorem typeB2_serre_long :
    ((RatFunc.X : RatFunc ℚ) ^ 2 + (RatFunc.X ^ 2)⁻¹) •
        (theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 0 * theta CartanDatum.typeB2 1) -
      theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 0 -
      theta CartanDatum.typeB2 0 * theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 1 = 0 :=
  theta_serre_of_pairing _ 2 (by norm_num) (by decide) (by decide)

/-- In type `B₂`, `_2 r (_1 r (_2 r (θ₂ θ₁ θ₂))) = 2`: the monomial `θ₂ θ₁ θ₂` is not zero. -/
theorem typeB2_der_der_der_theta_mul_theta_mul_theta :
    der CartanDatum.typeB2 1 (der CartanDatum.typeB2 0 (der CartanDatum.typeB2 1
      (theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 0 * theta CartanDatum.typeB2 1))) =
      (2 : RatFunc ℚ) • (1 : LusztigAlgebraB CartanDatum.typeB2) := by
  classical
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  obtain ⟨hp00, hp11, hp01, hp10⟩ := typeB2_pairing
  simp only [mul_assoc, der_theta_mul, der_theta, der_one, if_pos, if_neg h01, if_neg h10,
    mul_zero, smul_zero, add_zero, zero_add, mul_one, map_add, map_smul, hp00, hp11, hp01, hp10,
    smul_smul, neg_neg]
  have e : (RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ) * (RatFunc.X ^ (2 : ℤ) * RatFunc.X ^ (2 : ℤ)) =
      1 := by
    rw [← zpow_add₀ hX, ← zpow_add₀ hX]
    norm_num
  rw [e, one_smul, two_smul]

/-- In type `B₂` the expression of the quantum Serre relation of the long root with `q + q⁻¹`
in place of `q² + q⁻²`, that is with the symmetrizer ignored, is not zero in `f`. -/
theorem typeB2_serre_long_ne_zero :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
        (theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 0 * theta CartanDatum.typeB2 1) -
      theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 0 -
      theta CartanDatum.typeB2 0 * theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 1 ≠ 0 := by
  intro h
  have hs := typeB2_serre_long
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  -- the difference of the two expressions is a multiple of `θ₂ θ₁ θ₂`
  have h1 : (((RatFunc.X : RatFunc ℚ) ^ 2 + (RatFunc.X ^ 2)⁻¹) - (RatFunc.X + RatFunc.X⁻¹)) •
      (theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 0 * theta CartanDatum.typeB2 1) =
      0 := by
    rw [sub_smul, ← sub_eq_zero.mpr (hs.trans h.symm)]
    abel
  have hc : ((RatFunc.X : RatFunc ℚ) ^ 2 + (RatFunc.X ^ 2)⁻¹) - (RatFunc.X + RatFunc.X⁻¹) ≠ 0 := by
    intro hc
    have h3 : ((RatFunc.X : RatFunc ℚ) - 1) * (RatFunc.X ^ 3 - 1) = 0 := by
      field_simp at hc
      linear_combination hc
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact ratFunc_X_pow_ne_one one_ne_zero (by rw [pow_one]; exact sub_eq_zero.mp h4)
    · exact ratFunc_X_pow_ne_one (n := 3) (by norm_num) (sub_eq_zero.mp h4)
  have h2 := (smul_eq_zero.mp h1).resolve_left hc
  have h5 := typeB2_der_der_der_theta_mul_theta_mul_theta
  rw [h2, map_zero, map_zero, map_zero] at h5
  have h6 := congrArg (form CartanDatum.typeB2 1) h5
  rw [map_zero, map_smul, form_one_one, smul_eq_mul, mul_one] at h6
  exact two_ne_zero h6.symm

/-- In type `B₂` the bar involution sends `q² θ₂ θ₁ θ₂` to `q⁻² θ₂ θ₁ θ₂`, which the quantum
Serre relation of the long root writes as `θ₂² θ₁ + θ₁ θ₂² - q² θ₂ θ₁ θ₂`. -/
theorem typeB2_bar_X_sq_smul_theta_mul_theta_mul_theta :
    bar CartanDatum.typeB2 ((RatFunc.X : RatFunc ℚ) ^ 2 •
        (theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 0 * theta CartanDatum.typeB2 1)) =
      theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 0 +
        theta CartanDatum.typeB2 0 * theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 1 -
      (RatFunc.X : RatFunc ℚ) ^ 2 •
        (theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 0 * theta CartanDatum.typeB2 1) := by
  have hs := typeB2_serre_long
  rw [bar_smul, map_mul, map_mul, bar_theta, bar_theta, map_pow, ratFuncBar_X, inv_pow]
  rw [add_smul, sub_sub, sub_eq_zero] at hs
  rw [← hs]
  abel

/-! ### Uniqueness of the form and of the skew derivations -/

open Classical in
/-- `_i r` is characterised by its rules: it is the only linear map `D` on `f` with `D 1 = 0`
and `D (θ_j x) = δ_ij x + q^(-i·j) θ_j D x`. -/
theorem der_unique (i : I) (D : LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C) (h1 : D 1 = 0)
    (hD : ∀ (j : I) (x : LusztigAlgebraB C), D (theta C j * x) =
      (if j = i then x else 0) + ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (theta C j * D x)) :
    D = der C i := by
  ext x
  induction x using induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w =>
      induction w with
      | nil => rw [LusztigFree.word_nil, map_one, h1, der_one]
      | cons j w ih => rw [mk_word_cons, hD, ih, der_theta_mul]
    | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | hsmul c a ha => rw [map_smul, map_smul, map_smul, ha]

open Classical in
/-- `r_i` is characterised by its rules: it is the only linear map `D` on `f` with `D 1 = 0`
and `D (x θ_j) = q^(-i·j) D (x) θ_j + δ_ij x`. -/
theorem derRight_unique (i : I) (D : LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C)
    (h1 : D 1 = 0)
    (hD : ∀ (j : I) (x : LusztigAlgebraB C), D (x * theta C j) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (D x * theta C j) + (if j = i then x else 0)) :
    D = derRight C i := by
  ext x
  induction x using induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w =>
      induction w using List.reverseRecOn with
      | nil => rw [LusztigFree.word_nil, map_one, h1, derRight_one]
      | append_singleton w j ih => rw [mk_word_append_singleton, hD, ih, derRight_mul_theta]
    | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | hsmul c a ha => rw [map_smul, map_smul, map_smul, ha]

/-- The form is characterised by its rules: it is the only symmetric bilinear form `B` on `f`
with `B (1, 1) = 1` and `B (θ_i x, y) = (1 - q_i²)⁻¹ B (x, _i r (y))`. -/
theorem form_unique (B : LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ)
    (hsymm : ∀ x y, B x y = B y x) (h1 : B 1 1 = 1)
    (hB : ∀ (i : I) (x y : LusztigAlgebraB C), B (theta C i * x) y =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * B x (der C i y)) :
    B = form C := by
  have key : ∀ (u : List I) (y : LusztigAlgebraB C),
      B (mk C (LusztigFree.word u)) y = form C (mk C (LusztigFree.word u)) y := by
    intro u
    induction u with
    | nil =>
      intro y
      rw [LusztigFree.word_nil, map_one]
      induction y using induction_on with
      | h b =>
        induction b using LusztigFree.induction_word with
        | hw w =>
          cases w with
          | nil => rw [LusztigFree.word_nil, map_one (mk C), h1, form_one_one]
          | cons j w =>
            rw [mk_word_cons, form_one_theta_mul, hsymm, hB, der_one, map_zero, mul_zero]
        | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | hsmul c a ha => rw [map_smul, map_smul, map_smul, ha]
    | cons i u ih =>
      intro y
      rw [mk_word_cons, hB, ih, form_theta_mul]
  ext x y
  induction x using induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw u => exact key u y
    | hadd a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, map_add,
        LinearMap.add_apply]
    | hsmul c a ha => rw [map_smul, map_smul, LinearMap.smul_apply, ha, map_smul,
        LinearMap.smul_apply]

/-! ### The weight spaces of the multiples of a simple root -/

/-- A word of weight `n i` is the word `i i ⋯ i` with `n` letters. -/
theorem eq_replicate_of_weight_eq_single {i : I} :
    ∀ {w : List I} {n : ℕ}, LusztigFree.weight w = Finsupp.single i n → w = List.replicate n i := by
  classical
  intro w
  induction w with
  | nil =>
    intro n h
    have h1 := DFunLike.congr_fun h i
    simp [LusztigFree.weight] at h1
    rw [← h1]
    rfl
  | cons j w ih =>
    intro n h
    rw [weight_cons] at h
    have hj : j = i := by
      by_contra hne
      have h1 := DFunLike.congr_fun h j
      simp [Ne.symm hne] at h1
    subst hj
    cases n with
    | zero =>
      have h1 := DFunLike.congr_fun h j
      simp at h1
    | succ n =>
      rw [Finsupp.single_add, add_comm (Finsupp.single j n)] at h
      rw [List.replicate_succ, ih (add_left_cancel h)]

/-- The class of the word `i i ⋯ i` with `n` letters is `θ_iⁿ`. -/
theorem mk_word_replicate (i : I) (n : ℕ) :
    mk C (LusztigFree.word (List.replicate n i)) = theta C i ^ n := by
  induction n with
  | zero => rw [List.replicate_zero, LusztigFree.word_nil, map_one, pow_zero]
  | succ n ih => rw [List.replicate_succ, mk_word_cons, ih, pow_succ']

/-- The weight space of weight `n i` is the line of `θ_iⁿ`. -/
theorem weightSpace_single_nat (i : I) (n : ℕ) :
    LusztigAlgebraB.weightSpace C (Finsupp.single i n) =
      Submodule.span (RatFunc ℚ) {theta C i ^ n} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [eq_replicate_of_weight_eq_single hw, mk_word_replicate]
    exact Submodule.subset_span rfl
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (theta_pow_mem_weightSpace C i n))

/-- The weight space of weight `n i` has dimension `1`: in rank one, `f` is the polynomial
algebra on `θ`. -/
theorem finrank_weightSpace_single_nat (i : I) (n : ℕ) :
    Module.finrank (RatFunc ℚ) (LusztigAlgebraB.weightSpace C (Finsupp.single i n)) = 1 := by
  rw [weightSpace_single_nat]
  exact finrank_span_singleton (theta_pow_ne_zero C i n)

/-! ### Generators, weights and further values of the form -/

/-- Different generators are different elements of `f`. -/
theorem theta_ne_theta {i j : I} (h : j ≠ i) : theta C j ≠ theta C i := by
  classical
  intro h0
  have h1 := der_theta C i j
  rw [h0, der_theta, if_pos rfl, if_neg h] at h1
  exact one_ne_zero_in_f C h1

/-- The generators `θ_i` generate `f` as an algebra over `ℚ(q)`. -/
theorem adjoin_range_theta : Algebra.adjoin (RatFunc ℚ) (Set.range (theta C)) = ⊤ := by
  have key : ∀ x : LusztigAlgebraB C, x ∈ Algebra.adjoin (RatFunc ℚ) (Set.range (theta C)) := by
    intro x
    induction x using induction_on with
    | h a =>
      induction a using LusztigFree.induction_word with
      | hw w =>
        induction w with
        | nil =>
          rw [LusztigFree.word_nil, map_one]
          exact one_mem _
        | cons j w ih =>
          rw [mk_word_cons]
          exact mul_mem (Algebra.subset_adjoin ⟨j, rfl⟩) ih
      | hadd a b ha hb =>
        rw [map_add]
        exact add_mem ha hb
      | hsmul c a ha =>
        rw [map_smul]
        exact Subalgebra.smul_mem _ ha c
  exact eq_top_iff.mpr fun x _ => key x

/-- A nonzero element of weight `ν` does not have any other weight. -/
theorem not_mem_weightSpace_of_mem {ν ν' : I →₀ ℕ} (h : ν ≠ ν') {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) (h0 : x ≠ 0) :
    x ∉ LusztigAlgebraB.weightSpace C ν' := by
  intro hx'
  have h1 : x ∈ LusztigAlgebraB.weightSpace C ν ⊓ LusztigAlgebraB.weightSpace C ν' := ⟨hx, hx'⟩
  rw [weightSpace_inf_weightSpace C h] at h1
  exact h0 ((Submodule.mem_bot _).mp h1)

/-- `1` does not have a nonzero weight. -/
theorem one_not_mem_weightSpace {ν : I →₀ ℕ} (hν : ν ≠ 0) :
    (1 : LusztigAlgebraB C) ∉ LusztigAlgebraB.weightSpace C ν :=
  not_mem_weightSpace_of_mem C hν.symm (one_mem_weightSpace C) (one_ne_zero_in_f C)

/-- `θ_j` does not have weight `i` for `i ≠ j`. -/
theorem theta_not_mem_weightSpace {i j : I} (h : j ≠ i) :
    theta C j ∉ LusztigAlgebraB.weightSpace C (Finsupp.single i 1) := by
  refine not_mem_weightSpace_of_mem C (fun h1 => h ?_) (theta_mem_weightSpace C j)
    (theta_ne_zero C j)
  exact (Finsupp.single_left_injective one_ne_zero) h1

/-- `(θ_i θ_j, θ_i θ_j) = (1 - q_i²)⁻¹ (1 - q_j²)⁻¹` for `i ≠ j`. -/
theorem form_theta_mul_theta_self {i j : I} (h : j ≠ i) :
    form C (theta C i * theta C j) (theta C i * theta C j) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ *
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹ := by
  classical
  rw [form_theta_mul, der_theta_mul, if_pos rfl, der_theta, if_neg h, mul_zero, smul_zero,
    add_zero, form_theta_theta_self]

/-- `(θ_i θ_j, θ_j θ_i) = q^(-i·j) (1 - q_i²)⁻¹ (1 - q_j²)⁻¹` for `i ≠ j`. -/
theorem form_theta_mul_theta_swap {i j : I} (h : j ≠ i) :
    form C (theta C i * theta C j) (theta C j * theta C i) =
      (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) *
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ *
          (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹) := by
  classical
  rw [form_theta_mul, der_theta_mul, if_neg h, der_theta, if_pos rfl, mul_one, zero_add, map_smul,
    form_theta_theta_self, smul_eq_mul, mul_left_comm]

/-! ### `f` and the negative part of the quantum group -/

section negPart

variable {I : Type*} (C : CartanDatum I)

/-- The parameter `q⁻¹` is not a root of unity. -/
theorem inv_mk0_X_pow_ne_one (n : ℕ) (hn : n ≠ 0) :
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^ n ≠ 1 := by
  intro h
  have h1 := congrArg (fun u : (RatFunc ℚ)ˣ => (u : RatFunc ℚ)) h
  simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one,
    inv_pow, inv_eq_one] at h1
  exact ratFunc_X_pow_ne_one hn h1

/-- A noncommutative polynomial vanishes at the generators `F_i` of the quantum group at `q`
exactly when it vanishes at those of the quantum group at `q⁻¹`: the quantum Serre relations do
not change under `q ↦ q⁻¹`. -/
theorem lift_F_inv_eq_zero_iff {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)
    (q : (RatFunc ℚ)ˣ) (a : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.lift (RatFunc ℚ) (Uq.F (RatFunc ℚ) q⁻¹ R) a = 0 ↔
      FreeAlgebra.lift (RatFunc ℚ) (Uq.F (RatFunc ℚ) q R) a = 0 := by
  have hrel : Uq.SerreRel (RatFunc ℚ) q⁻¹ C = Uq.SerreRel (RatFunc ℚ) q C := by
    funext x y
    simp only [Uq.SerreRel, inv_pow, qSerre, qBinomial_inv]
  rw [Uq.lift_F_eq_zero_iff, Uq.lift_F_eq_zero_iff, hrel]

/-- **Every relation between the `F_i` holds between the `θ_i`**, for every Cartan datum: a
noncommutative polynomial that vanishes at the generators `F_i` of the quantum group `U_q(𝔤)`
over `ℚ(q)`, for the root lattice datum, vanishes at the `θ_i` in `f`. -/
theorem mk_eq_zero_of_lift_F_eq_zero {a : FreeAlgebra (RatFunc ℚ) I}
    (h : FreeAlgebra.lift (RatFunc ℚ)
        (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)) a =
          0) :
    mk C a = 0 := by
  classical
  rw [← lift_F_inv_eq_zero_iff, ← LusztigFree.eval_toWords, Words.eval_F_eq_zero_iff] at h
  have h1 := Words.serreSub_le_radical _ (RootDatum.rootLattice C) inv_mk0_X_pow_ne_one
    (LatticeDatum.exists_weight_root_ne_zero C) h
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((LusztigFree.forall_form_eq_zero_iff C a).mpr h1)

/-- The quantum Serre relations hold in `f` for every Cartan datum and every pair `i ≠ j`:
`∑ₗ (-1)ˡ [1 - a_ij choose l]_(q_i) θ_i^(1 - a_ij - l) θ_j θ_i^l = 0`, with `q_i = q ^ (d i)`. -/
theorem qSerre_theta_eq_zero {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (theta C i) (theta C j) = 0 := by
  have h := mk_eq_zero_of_lift_F_eq_zero C
    (a := qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j))
    (by rw [map_qSerre, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, Uq.qSerre_F hij])
  rwa [map_qSerre] at h

/-- **`f` is a quotient of the negative part of the quantum group**, for every Cartan datum:
there is a surjective algebra map from the subalgebra `U⁻` of `U_q(𝔤)` generated by the `F_i`,
for the root lattice datum, onto `f` that sends `F_i` to `θ_i`. -/
theorem exists_algHom_negPart :
    ∃ π : Uq.negPart (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) →ₐ[RatFunc ℚ] LusztigAlgebraB C,
      Function.Surjective π ∧
        ∀ (i : I) (h : Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) i ∈
              Uq.negPart (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
                (RootDatum.rootLattice C)),
          π ⟨_, h⟩ = theta C i := by
  set φ := FreeAlgebra.lift (RatFunc ℚ)
    (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)) with hφ
  have hrange : Uq.negPart (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) = φ.range := by
    rw [Uq.negPart, Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  have hψ : Function.Surjective φ.rangeRestrict := AlgHom.rangeRestrict_surjective φ
  have hker : ∀ a : FreeAlgebra (RatFunc ℚ) I, a ∈ RingHom.ker φ.rangeRestrict →
      mk C a = 0 := by
    intro a ha
    exact mk_eq_zero_of_lift_F_eq_zero C (congrArg Subtype.val (RingHom.mem_ker.mp ha))
  let g : (FreeAlgebra (RatFunc ℚ) I ⧸ RingHom.ker φ.rangeRestrict) →ₐ[RatFunc ℚ]
      LusztigAlgebraB C :=
    Ideal.Quotient.liftₐ (RingHom.ker φ.rangeRestrict) (mk C) hker
  let π : Uq.negPart (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) →ₐ[RatFunc ℚ] LusztigAlgebraB C :=
    (g.comp (Ideal.quotientKerAlgEquivOfSurjective hψ).symm.toAlgHom).comp
      (Subalgebra.equivOfEq _ _ hrange).toAlgHom
  have hπ : ∀ (a : FreeAlgebra (RatFunc ℚ) I)
      (h : φ a ∈ Uq.negPart (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (RootDatum.rootLattice C)),
      π ⟨φ a, h⟩ = mk C a := by
    intro a h
    have h1 : Subalgebra.equivOfEq _ _ hrange ⟨φ a, h⟩ = φ.rangeRestrict a := Subtype.ext rfl
    have h2 : (Ideal.quotientKerAlgEquivOfSurjective hψ).symm (φ.rangeRestrict a) =
        Ideal.Quotient.mk _ a := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    show g ((Ideal.quotientKerAlgEquivOfSurjective hψ).symm
      (Subalgebra.equivOfEq _ _ hrange ⟨φ a, h⟩)) = mk C a
    rw [h1, h2]
    rfl
  refine ⟨π, fun x => ?_, fun i h => ?_⟩
  · obtain ⟨a, rfl⟩ := mk_surjective C x
    exact ⟨⟨φ a, hrange ▸ φ.mem_range_self a⟩, hπ a _⟩
  · have h2 : φ (ι (RatFunc ℚ) i) =
        Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) i :=
      FreeAlgebra.lift_ι_apply _ _
    have h3 := hπ (ι (RatFunc ℚ) i) (h2 ▸ h)
    simp only [h2] at h3
    exact h3

end negPart

section finiteType

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The quantum Gabber–Kac theorem in finite type**: for a Cartan datum of finite type the
radical of Lusztig's form is the ideal of the relations between the generators `F_i` of the
quantum group: the class in `f` of a noncommutative polynomial is zero exactly when the
polynomial vanishes at the `F_i`.  By `Uq.lift_F_eq_zero_iff` these are the polynomials that
vanish modulo the quantum Serre relations. -/
theorem mk_eq_zero_iff_lift_F_eq_zero (hC : C.IsFiniteType) (a : FreeAlgebra (RatFunc ℚ) I) :
    mk C a = 0 ↔
      FreeAlgebra.lift (RatFunc ℚ)
        (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)) a =
          0 := by
  refine ⟨fun h => ?_, mk_eq_zero_of_lift_F_eq_zero C⟩
  have ha : a ∈ LusztigFree.formRadical C := Ideal.Quotient.eq_zero_iff_mem.mp h
  rw [← lift_F_inv_eq_zero_iff, ← LusztigFree.eval_toWords]
  exact Uq.eval_F_eq_zero_of_mem_radical hC inv_mk0_X_pow_ne_one
    ((LusztigFree.forall_form_eq_zero_iff C a).mp ha)

/-- **In finite type `f` is the negative part of the quantum group**: for a Cartan datum of
finite type there is an isomorphism of algebras from `f` onto the subalgebra `U⁻` of `U_q(𝔤)`
over `ℚ(q)` generated by the `F_i`, for the root lattice datum, that sends `θ_i` to `F_i`. -/
theorem exists_algEquiv_negPart (hC : C.IsFiniteType) :
    ∃ e : LusztigAlgebraB C ≃ₐ[RatFunc ℚ]
        Uq.negPart (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C),
      ∀ i : I, (e (theta C i) : Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
          (RootDatum.rootLattice C)) =
        Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) i := by
  set φ := FreeAlgebra.lift (RatFunc ℚ)
    (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)) with hφ
  let g : LusztigAlgebraB C →ₐ[RatFunc ℚ]
      Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) :=
    Ideal.Quotient.liftₐ (LusztigFree.formRadical C) φ
      (fun a ha => (mk_eq_zero_iff_lift_F_eq_zero hC a).mp (Ideal.Quotient.eq_zero_iff_mem.mpr ha))
  have hg_mk : ∀ a, g (mk C a) = φ a := fun a => rfl
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := mk_surjective C x
    exact mk_eq_zero_of_lift_F_eq_zero C hx
  have hrange : g.range =
      Uq.negPart (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) := by
    rw [Uq.negPart, Algebra.adjoin_range_eq_range_freeAlgebra_lift]
    ext u
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := mk_surjective C x
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨mk C a, rfl⟩
  refine ⟨(AlgEquiv.ofInjective g hg).trans (Subalgebra.equivOfEq _ _ hrange), fun i => ?_⟩
  show g (theta C i) = _
  rw [theta, hg_mk, hφ, FreeAlgebra.lift_ι_apply]

end finiteType

/-! ### The bar involution on divided powers and on commutators -/

/-- The bar involution fixes the divided power `θ_i⁽²⁾ = θ_i² / (q_i + q_i⁻¹)`: the quantum
integer `[2]_i` is symmetric in `q_i` and `q_i⁻¹`. -/
theorem bar_theta_divided_sq (i : I) :
    bar C (((RatFunc.X : RatFunc ℚ) ^ C.d i + (RatFunc.X ^ C.d i)⁻¹)⁻¹ • theta C i ^ 2) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i + (RatFunc.X ^ C.d i)⁻¹)⁻¹ • theta C i ^ 2 := by
  rw [bar_smul, map_pow, bar_theta, map_inv₀, map_add, map_inv₀, map_pow, ratFuncBar_X, inv_pow,
    inv_inv, add_comm]

/-- In type `A₂` the bar involution sends the `q`-commutator `θ₁ θ₂ - q θ₂ θ₁` to
`θ₁ θ₂ - q⁻¹ θ₂ θ₁`, which is another element of `f`. -/
theorem typeA_two_bar_qcommutator :
    bar (CartanDatum.typeA 2)
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 -
          (RatFunc.X : RatFunc ℚ) •
            (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0)) =
      theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 -
        (RatFunc.X : RatFunc ℚ)⁻¹ •
          (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) ∧
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 -
        (RatFunc.X : RatFunc ℚ)⁻¹ •
          (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) ≠
      theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 -
        (RatFunc.X : RatFunc ℚ) •
          (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) := by
  refine ⟨by rw [map_sub, bar_smul, map_mul, map_mul, bar_theta, bar_theta, ratFuncBar_X], ?_⟩
  intro h
  rw [sub_right_inj] at h
  have h1 : ((RatFunc.X : RatFunc ℚ)⁻¹ - RatFunc.X) •
      (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) = 0 := by
    rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h1 with h2 | h2
  · apply ratFunc_X_pow_ne_one (n := 2) two_ne_zero
    rw [pow_two]
    nth_rewrite 1 [← sub_eq_zero.mp h2]
    exact inv_mul_cancel₀ RatFunc.X_ne_zero
  · have h3 := form_theta_mul_theta_self (CartanDatum.typeA 2) (i := 1) (j := 0) (by decide)
    rw [h2, map_zero] at h3
    exact mul_ne_zero (inv_ne_zero (LusztigFree.one_sub_sq_ne_zero _ _))
      (inv_ne_zero (LusztigFree.one_sub_sq_ne_zero _ _)) h3.symm

/-- In type `A₁` the bar involution does not commute with the form: `(q θ, q θ) = q² (1 - q²)⁻¹`
has the conjugate `q⁻² (1 - q⁻²)⁻¹`, while `(q⁻¹ θ, q⁻¹ θ) = q⁻² (1 - q²)⁻¹`. -/
theorem typeA_one_form_bar_bar_ne :
    form (CartanDatum.typeA 1)
        (bar (CartanDatum.typeA 1) ((RatFunc.X : RatFunc ℚ) • theta (CartanDatum.typeA 1) 0))
        (bar (CartanDatum.typeA 1) ((RatFunc.X : RatFunc ℚ) • theta (CartanDatum.typeA 1) 0)) ≠
      ratFuncBar (form (CartanDatum.typeA 1)
        ((RatFunc.X : RatFunc ℚ) • theta (CartanDatum.typeA 1) 0)
        ((RatFunc.X : RatFunc ℚ) • theta (CartanDatum.typeA 1) 0)) := by
  intro h
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  simp only [bar_smul, bar_theta, map_smul, LinearMap.smul_apply, smul_eq_mul,
    form_theta_theta_self, hd, pow_one, map_mul, map_inv₀, map_sub, map_one, map_pow,
    ratFuncBar_X] at h
  have h1 := mul_left_cancel₀ (inv_ne_zero RatFunc.X_ne_zero) h
  have h2 := mul_left_cancel₀ (inv_ne_zero RatFunc.X_ne_zero) h1
  have h3 := inv_injective h2
  rw [sub_right_inj, inv_pow] at h3
  apply ratFunc_X_pow_ne_one (n := 4) (by norm_num)
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
  nth_rewrite 1 [h3]
  exact inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero)

/-- The bar involution keeps the order of the factors: in type `A₂` it fixes `θ₁ θ₂`, which is
not `θ₂ θ₁`. -/
theorem typeA_two_bar_theta_mul_theta :
    bar (CartanDatum.typeA 2) (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) =
        theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 ∧
      theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 ≠
        theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 :=
  ⟨by rw [map_mul, bar_theta, bar_theta], typeA_two_theta_mul_theta_ne⟩

/-- The bar involution sends `qⁿ θ_{i₁} ⋯ θ_{iₘ}` to `q⁻ⁿ θ_{i₁} ⋯ θ_{iₘ}`. -/
theorem bar_X_zpow_smul_word (n : ℤ) (w : List I) :
    bar C ((RatFunc.X : RatFunc ℚ) ^ n • mk C (LusztigFree.word w)) =
      (RatFunc.X : RatFunc ℚ) ^ (-n) • mk C (LusztigFree.word w) := by
  rw [bar_smul, bar_mk, LusztigFree.bar_word, ratFuncBar_X_zpow]

/-- Conjugation by the bar involution turns `_i r` into `q^(-i·i) r_i τ_i⁻¹`. -/
theorem bar_der_bar_mk (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    bar C (der C i (bar C (mk C x))) =
      (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i) •
        derRight C i (mk C (LusztigFree.twistInv C i x)) := by
  rw [bar_mk, der_mk, bar_mk, LusztigFree.bar_der_bar, map_smul, derRight_mk]

/-! ### The properties of `r_i` -/

open scoped TensorProduct in
/-- `r_i` is the component `⊗ θ_i` of the comultiplication: pairing the second factor of `r (x)`
with `θ_i`, normalised by `(θ_i, θ_i)⁻¹ = 1 - q_i²`, gives `r_i (x)`. -/
theorem derRight_eq_comul_component (i : I) (x : LusztigAlgebraB C) :
    TensorProduct.rid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map LinearMap.id
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) • form C (theta C i)) (comul C x)) =
      derRight C i x := by
  classical
  set g := (TensorProduct.rid (RatFunc ℚ) (LusztigAlgebraB C)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id
      ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) • form C (theta C i)) with hg
  show g (comul C x) = derRight C i x
  have hne := LusztigFree.one_sub_sq_ne_zero C i
  have h1 : ∀ (j : I) (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C),
      g (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (theta C j)) LinearMap.id t) =
        theta C j * g t := by
    intro j t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hg]
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  have h2 : ∀ (j : I) (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C),
      g (TensorProduct.map (twist C j).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (theta C j)) t) =
        if j = i then twist C j (TensorProduct.rid (RatFunc ℚ) (LusztigAlgebraB C)
          (TensorProduct.map LinearMap.id (form C 1) t)) else 0 := by
    intro j t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have hb : (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) *
          form C (theta C i) (theta C j * b) = if j = i then form C 1 b else 0 := by
        rw [form_symm C (theta C i), form_theta_mul, der_theta]
        by_cases h : j = i
        · subst h
          rw [if_pos rfl, if_pos rfl, form_symm C b, mul_inv_cancel_left₀ hne]
        · rw [if_neg (Ne.symm h), if_neg h, map_zero, mul_zero, mul_zero]
      simp only [hg, LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        LinearMap.mulLeft_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul, LinearMap.id_apply,
        LinearMap.smul_apply, smul_eq_mul, hb]
      split_ifs <;> simp
    | add a b ha hb =>
      simp only [map_add, ha, hb]
      split_ifs <;> simp
  induction x using induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w =>
      induction w with
      | nil =>
        rw [LusztigFree.word_nil, map_one, LusztigComulSanity.comul_one, derRight_one]
        simp [hg, form_symm C (theta C i) 1, form_one_theta]
      | cons j w ih =>
        rw [mk_word_cons, LusztigComulSanity.comul_theta_mul, map_add, h1, ih,
          LusztigAlgebraB.derRight_theta_mul]
        change _ + g (TensorProduct.map (twist C j).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (theta C j)) _) = _
        rw [h2, LusztigComulSanity.rid_map_form_one_comul, add_comm]
        by_cases h : j = i
        · subst h
          rw [if_pos rfl, if_pos rfl]
          rfl
        · rw [if_neg h, if_neg h]
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul c a ha => simp only [map_smul, ha]

/-- The values of `r_i` on the powers of the generators:
`r_i (θ_iⁿ) = (1 + q_i⁻² + ⋯ + q_i^(-2(n-1))) θ_iⁿ⁻¹`, and `r_i (θ_jⁿ) = 0` for `j ≠ i`. -/
theorem derRight_theta_pow (i : I) (n : ℕ) :
    derRight C i (theta C i ^ (n + 1)) =
        (∑ s ∈ Finset.range (n + 1), ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ ^ (2 * s)) •
          theta C i ^ n ∧
      ∀ j, j ≠ i → derRight C i (theta C j ^ (n + 1)) = 0 := by
  refine ⟨?_, fun j hj => LusztigAlgebraB.derRight_theta_pow_of_ne C hj (n + 1)⟩
  rw [LusztigAlgebraB.derRight_theta_pow_self]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [LusztigAlgebraB.zpow_neg_pairing_self, inv_pow RatFunc.X, pow_mul]

/-- `r_i` is not a derivation: in type `A₂`, `r₀ (θ₀ θ₁)` is not
`r₀ (θ₀) θ₁ + θ₀ r₀ (θ₁)`. -/
theorem typeA_two_derRight_not_derivation :
    derRight (CartanDatum.typeA 2) 0
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) ≠
      derRight (CartanDatum.typeA 2) 0 (theta (CartanDatum.typeA 2) 0) *
          theta (CartanDatum.typeA 2) 1 +
        theta (CartanDatum.typeA 2) 0 *
          derRight (CartanDatum.typeA 2) 0 (theta (CartanDatum.typeA 2) 1) := by
  intro h
  rw [derRight_theta, derRight_theta, if_pos rfl, if_neg (by decide), mul_zero, one_mul, add_zero,
    typeA_two_derRight_theta_mul_theta] at h
  have h1 := smul_left_injective (RatFunc ℚ) (theta_ne_zero (CartanDatum.typeA 2) 1)
    (h.trans (one_smul (RatFunc ℚ) _).symm)
  exact ratFunc_X_pow_ne_one one_ne_zero (by rw [pow_one]; exact h1)

/-- The maps `r_i` detect zero: an element with constant term `0` that every `r_i` kills is `0`. -/
theorem eq_zero_of_derRight_eq_zero {z : LusztigAlgebraB C} (h1 : form C 1 z = 0)
    (hd : ∀ k, derRight C k z = 0) : z = 0 := by
  refine eq_zero_of_form_eq_zero C fun y => ?_
  rw [form_symm]
  induction y using induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w =>
      induction w using List.reverseRecOn with
      | nil => rw [LusztigFree.word_nil, map_one]; exact h1
      | append_singleton w k _ =>
        rw [mk_word_append_singleton, form_mul_theta, hd k, map_zero, mul_zero]
    | hadd a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
    | hsmul c a ha => rw [map_smul, map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- The antiautomorphism `σ` of `f` that fixes the generators intertwines the two maps:
`σ ∘ r_i = _i r ∘ σ`. -/
theorem exists_antiAutomorphism_derRight :
    ∃ σ : LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C,
      σ 1 = 1 ∧ (∀ x y, σ (x * y) = σ y * σ x) ∧ (∀ j, σ (theta C j) = theta C j) ∧
        (∀ x, σ (σ x) = x) ∧ ∀ i x, σ (derRight C i x) = der C i (σ x) := by
  let s : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I :=
    { toFun := star
      map_add' := star_add
      map_smul' := FurtherTheory.LusztigFree.star_smul_free }
  let σ := liftLinear C ((mk C).toLinearMap ∘ₗ s) fun x hx => (mk_eq_zero_iff C _).mpr fun y =>
    (FurtherTheory.LusztigFree.form_star C x y).trans
      (LusztigFree.form_eq_zero_of_mem_radical C hx _)
  have hσ : ∀ a, σ (mk C a) = mk C (star a) := fun a => rfl
  refine ⟨σ, ?_, fun x y => ?_, fun j => ?_, fun x => ?_, fun i x => ?_⟩
  · rw [← map_one (mk C), hσ, star_one]
  · induction x using induction_on with
    | h a =>
      induction y using induction_on with
      | h b => rw [← map_mul, hσ, hσ, hσ, star_mul, map_mul]
  · rw [← mk_ι, hσ, FreeAlgebra.star_ι]
  · induction x using induction_on with
    | h a => rw [hσ, hσ, star_star]
  · induction x using induction_on with
    | h a => rw [derRight_mk, hσ, hσ, der_mk, FurtherTheory.LusztigFree.star_derRight]

/-- The bar involution intertwines the two maps up to a power of `q`: for `x` of weight `μ`,
`_i r (x̄)` is `q^(-i·(μ - i))` times the conjugate of `r_i (x)`. -/
theorem der_bar_of_mem_weightSpace (i : I) {μ : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C μ) :
    der C i (bar C x) =
      (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i - μ.sum fun j k => (k : ℤ) * C.pairing i j) •
        bar C (derRight C i x) := by
  set g := μ.sum fun j k => (k : ℤ) * C.pairing i j with hgdef
  have hbar : bar C (der C i (bar C x)) =
      (RatFunc.X : RatFunc ℚ) ^ (g - C.pairing i i) • derRight C i x := by
    induction x using induction_on with
    | h a =>
      rw [bar_der_bar_mk]
      have h := LusztigAlgebraB.twist_of_mem_weightSpace C i hx
      have hinv : twist C i (mk C (LusztigFree.twistInv C i a)) = mk C a := by
        rw [twist_mk, LusztigFree.twist_twistInv]
      have h' : twist C i ((RatFunc.X : RatFunc ℚ) ^ g • mk C a) = mk C a := by
        rw [map_smul]
        refine (congrArg (_ • ·) h).trans ?_
        rw [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, one_smul]
      have hinj : Function.Injective (twist C i) := by
        intro u v huv
        refine sub_eq_zero.mp (eq_zero_of_form_eq_zero C fun y => ?_)
        have h0 : twist C i (u - v) = 0 := by rw [map_sub, huv, sub_self]
        revert h0
        generalize u - v = d
        induction d using induction_on with
        | h b =>
          intro h0
          induction y using induction_on with
          | h c =>
            rw [form_mk, ← LusztigFree.twist_twistInv C i c, ← LusztigFree.form_twist, ← form_mk,
              ← twist_mk, h0, map_zero, LinearMap.zero_apply]
      rw [hinj (hinv.trans h'.symm), map_smul, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero,
        neg_add_eq_sub]
  have h2 := congrArg (bar C) hbar
  rw [bar_bar, bar_smul, ratFuncBar_X_zpow, neg_sub] at h2
  exact h2

/-- `r_i` is the second map `r'_i` of the pair of skew derivations that the two product rules and
the values on powers of the generators determine. -/
theorem derRight_eq_skewDerivations (i : I) (D : SkewDerivations C i) :
    D.r' = derRight C i := by
  classical
  refine LusztigAlgebraB.eq_derRight_of_mul C i D.r' (fun ν x y hy => ?_) fun j => ?_
  · rw [D.r'_mul ν x y hy, inv_zpow']
  · have h := D.r'_theta_pow j 1 one_ne_zero
    rw [pow_one, mul_one, div_self (LusztigAlgebraB.one_sub_inv_pow_sq_ne_zero C i), one_smul,
      Nat.sub_self, pow_zero] at h
    exact h.trans (by congr)

section commutator

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The commutator with `E_i`.**  In finite type, with `f ≅ U⁻` by `θ_j ↦ F_j`,
`E_i x - x E_i = (r_i (x) K_i - K_i⁻¹ _i r (x)) / (q_i - q_i⁻¹)` in `U_q(𝔤)`. -/
theorem exists_algHom_commutator_E (hC : C.IsFiniteType) :
    ∃ φ : LusztigAlgebraB C →ₐ[RatFunc ℚ]
        Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C),
      Function.Injective φ ∧
      (∀ j, φ (theta C j) =
        Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) j) ∧
      ∀ (i : I) (x : LusztigAlgebraB C),
        Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) i *
              φ x -
            φ x * Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i =
          ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
            (φ (derRight C i x) * Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
                (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) -
              Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)
                (-(RootDatum.rootLattice C).root i) * φ (der C i x)) := by
  let φ : LusztigAlgebraB C →ₐ[RatFunc ℚ]
      Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) :=
    Ideal.Quotient.liftₐ (LusztigFree.formRadical C)
      (FreeAlgebra.lift (RatFunc ℚ)
        (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)))
      fun a ha => (mk_eq_zero_iff_lift_F_eq_zero hC a).mp (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  have hφ : ∀ a, φ (mk C a) = FreeAlgebra.lift (RatFunc ℚ)
      (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)) a :=
    fun a => rfl
  refine ⟨φ, ?_, fun j => ?_, fun i x => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := mk_surjective C x
    exact mk_eq_zero_of_lift_F_eq_zero C hx
  · rw [← mk_ι, hφ, FreeAlgebra.lift_ι_apply]
  · induction x using induction_on with
    | h a =>
      rw [derRight_mk, der_mk, hφ, hφ, hφ]
      exact FurtherTheory.LusztigFree.E_mul_lift_F_sub C (RootDatum.rootLattice C) i a

end commutator

end QuantumGroup.LusztigAlgebraSanity

namespace Supplements.LusztigAlgebraTest

open QuantumGroup LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

open Classical in
/-- **The defining rules of `r_i`**: with Lusztig's `v = q⁻¹`, it is the only linear map of `f` with
`r_i (θ_j) = δ_ij` and `r_i (x y) = v^(i·ν) r_i (x) y + x r_i (y)` for `x` of any weight `μ` and `y`
of weight `ν`. -/
theorem eq_derRight_iff (i : I) (D : LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C) :
    D = derRight C i ↔ (∀ j, D (theta C j) = if j = i then 1 else 0) ∧
      ∀ (μ ν : I →₀ ℕ), ∀ x ∈ weightSpace C μ, ∀ y ∈ weightSpace C ν,
        D (x * y) = (RatFunc.X : RatFunc ℚ)⁻¹ ^ (ν.sum fun j k => (k : ℤ) * C.pairing i j) •
          (D x * y) + x * D y := by
  constructor
  · rintro rfl
    refine ⟨fun j => LusztigAlgebraSanity.derRight_theta C i j, fun μ ν x _ y hy => ?_⟩
    rw [derRight_mul_of_mem_weightSpace C i x hy, add_comm, inv_zpow']
  · refine fun ⟨hθ, h⟩ => eq_derRight_of_mul C i D (fun ν x y hy => ?_) hθ
    have hx : x ∈ ⨆ μ, weightSpace C μ := by
      rw [LusztigAlgebraSanity.iSup_weightSpace]
      trivial
    induction hx using Submodule.iSup_induction' with
    | mem μ x hx => rw [h μ ν x hx y hy, add_comm, inv_zpow']
    | zero => simp
    | add x x' _ _ hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul, add_mul, smul_add]; abel

end Supplements.LusztigAlgebraTest
