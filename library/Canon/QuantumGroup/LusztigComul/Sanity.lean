/-
Tests for the comultiplication of Lusztig's algebra `f`.
-/
import Canon.QuantumGroup.LusztigComul
import Canon.QuantumGroup.LusztigFreeComul.Sanity
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigComul
import Canon.Lemmas.QuantumGroup.RatFuncInv
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `LusztigAlgebraB.comul`

* The descent: on the class of `x`, `r` is the image of `r (x)` under `'f ⊗ 'f → f ⊗ f`.
* The defining rules on `f`: `r (1) = 1 ⊗ 1`, `r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i`, and
  `r (θ_i x) = (θ_i ⊗ 1) r (x) + (1 ⊗ θ_i) r (x)` for the twisted product, with the twist `τ_i`
  of `f`; `r` is the only linear map with these rules, and `r (x y)` is the image of the
  product by rule (3.1) of `r` of representatives; the closed value
  `r (θ_i θ_j) = θ_i θ_j ⊗ 1 + θ_i ⊗ θ_j + q^(-i·j) θ_j ⊗ θ_i + 1 ⊗ θ_i θ_j`.
* The functional `(1, ·)` is a counit on both sides, and `r` is coassociative.
* The adjunction with the product for the form of `f`: `(x, y z) = (r (x), y ⊗ z)` and
  `(x x', y) = (x ⊗ x', r (y))`; with `(1, 1) = 1` and `(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹` these
  rules determine the form of `f`.
* The relations of `f` that come from primitive elements of `'f`: `θ_i θ_j = θ_j θ_i` for
  `i · j = 0`, and `(q + q⁻¹) θ_i θ_j θ_i = θ_i² θ_j + θ_j θ_i²` for `i · i = 2`, `i · j = -1`.
* The components of `r (x)` in `f_i ⊗ f` and in `f ⊗ f_i` are `θ_i ⊗ _i r (x)` and
  `r_i (x) ⊗ θ_i`.
* In type `A₂`: `r (θ₁ θ₂) = θ₁ θ₂ ⊗ 1 + θ₁ ⊗ θ₂ + q θ₂ ⊗ θ₁ + 1 ⊗ θ₁ θ₂` in `f ⊗ f`; this is
  not the expression without the power of `q`, and `r` is not cocommutative.
-/

namespace QuantumGroup.LusztigComulSanity

open LusztigAlgebraB

open FreeAlgebra

open TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-! ### The defining rules -/

/-- On the class of `x`, `r` is the image of `r (x)` under the projection `'f ⊗ 'f → f ⊗ f`. -/
theorem comul_mk (x : FreeAlgebra (RatFunc ℚ) I) :
    comul C (mk C x) = TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap
      (LusztigFree.comul C x) := rfl

/-- `r (1) = 1 ⊗ 1`. -/
theorem comul_one : comul C 1 = (1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] 1 := by
  rw [← map_one (mk C), comul_mk, LusztigFree.comul_one, TensorProduct.map_tmul,
    AlgHom.toLinearMap_apply]

/-- `r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i`: the generators are primitive. -/
theorem comul_theta (i : I) : comul C (theta C i) =
    theta C i ⊗ₜ[RatFunc ℚ] 1 + 1 ⊗ₜ[RatFunc ℚ] theta C i := by
  rw [← mk_ι, comul_mk, LusztigFree.comul_ι, map_add, TensorProduct.map_tmul,
    TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one]

/-- The projection `'f ⊗ 'f → f ⊗ f` commutes with `x₁ ⊗ x₂ ↦ θ_i x₁ ⊗ x₂`. -/
theorem map_mk_map_mulLeft (i : I)
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap
      (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t) =
    TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (theta C i)) LinearMap.id
      (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x₁ x₂ => simp [mk_ι]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The projection `'f ⊗ 'f → f ⊗ f` commutes with `x₁ ⊗ x₂ ↦ τ_i (x₁) ⊗ θ_i x₂`. -/
theorem map_mk_map_twist (i : I)
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap
      (TensorProduct.map (LusztigFree.twist C i).toLinearMap
        (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t) =
    TensorProduct.map (twist C i).toLinearMap (LinearMap.mulLeft (RatFunc ℚ) (theta C i))
      (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x₁ x₂ => simp [mk_ι, twist_mk]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The defining rule of `r` on `f`: `r (θ_i x) = (θ_i ⊗ 1) r (x) + (1 ⊗ θ_i) r (x)` for the
twisted product of `f ⊗ f`, in which left multiplication by `θ_i ⊗ 1` is
`x₁ ⊗ x₂ ↦ θ_i x₁ ⊗ x₂` and left multiplication by `1 ⊗ θ_i` is
`x₁ ⊗ x₂ ↦ τ_i (x₁) ⊗ θ_i x₂`, where `τ_i` multiplies `f_ν` by `q^(-i·ν)`. -/
theorem comul_theta_mul (i : I) (x : LusztigAlgebraB C) :
    comul C (theta C i * x) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (theta C i)) LinearMap.id (comul C x) +
        TensorProduct.map (twist C i).toLinearMap (LinearMap.mulLeft (RatFunc ℚ) (theta C i))
          (comul C x) := by
  induction x using induction_on with
  | h a =>
    rw [← mk_ι, ← map_mul, comul_mk, LusztigFree.comul_ι_mul, map_add, map_mk_map_mulLeft,
      map_mk_map_twist, comul_mk, mk_ι]

/-- `r (θ_i θ_j) = θ_i θ_j ⊗ 1 + θ_i ⊗ θ_j + q^(-i·j) θ_j ⊗ θ_i + 1 ⊗ θ_i θ_j`. -/
theorem comul_theta_mul_theta (i j : I) : comul C (theta C i * theta C j) =
    (theta C i * theta C j) ⊗ₜ[RatFunc ℚ] 1 + theta C i ⊗ₜ[RatFunc ℚ] theta C j +
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (theta C j ⊗ₜ[RatFunc ℚ] theta C i) +
      1 ⊗ₜ[RatFunc ℚ] (theta C i * theta C j) := by
  rw [comul_theta_mul, comul_theta]
  simp only [map_add, TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, twist_theta, map_one, mul_one, TensorProduct.smul_tmul']
  abel

/-- `r` is multiplicative on `f`: `r (x y)` is the image in `f ⊗ f` of the product, by rule
(3.1) on `'f ⊗ 'f`, of `r` of representatives of `x` and `y` in the free algebra. -/
theorem comul_mk_mul_mk (a b : FreeAlgebra (RatFunc ℚ) I) :
    comul C (mk C a * mk C b) = TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap
      (LusztigFreeComulSanity.twistedMul C (LusztigFree.comul C a) (LusztigFree.comul C b)) := by
  rw [← map_mul, comul_mk, LusztigFreeComulSanity.comul_mul]

/-- `r` is the only linear map on `f` with `r (1) = 1 ⊗ 1` and
`r (θ_i x) = (θ_i ⊗ 1) r (x) + (1 ⊗ θ_i) r (x)` for the twisted product. -/
theorem comul_unique
    (r' : LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C)
    (h1 : r' 1 = (1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] 1)
    (hmul : ∀ (i : I) (x : LusztigAlgebraB C), r' (theta C i * x) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (theta C i)) LinearMap.id (r' x) +
        TensorProduct.map (twist C i).toLinearMap (LinearMap.mulLeft (RatFunc ℚ) (theta C i))
          (r' x)) : r' = comul C := by
  refine LinearMap.ext fun x => ?_
  induction x using induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w =>
      induction w with
      | nil => rw [LusztigFree.word_nil, map_one, h1, comul_one]
      | cons i w ih => rw [LusztigFree.word_cons, map_mul, mk_ι, hmul, ih, comul_theta_mul]
    | hadd a b ha hb => rw [map_add, map_add, ha, hb, map_add]
    | hsmul c a ha => rw [map_smul, map_smul, ha, map_smul]

/-! ### The counit -/

/-- `(1, x)` on the class of `x` is the constant term of `x`. -/
theorem form_one_mk (x : FreeAlgebra (RatFunc ℚ) I) :
    form C 1 (mk C x) = FreeAlgebra.algebraMapInv x := by
  rw [← map_one (mk C), form_mk, LusztigFree.form_one]

/-- The functional `(1, ·)`, the constant term, is a counit on the left:
`((1, ·) ⊗ 1) r (x) = x`. -/
theorem lid_map_form_one_comul (x : LusztigAlgebraB C) :
    TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C 1) LinearMap.id (comul C x)) = x := by
  have h : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
        (TensorProduct.map (form C 1) LinearMap.id
          (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t)) =
      mk C (TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map
          (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap LinearMap.id t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [form_one_mk]
    | add a b ha hb => simp only [map_add, ha, hb]
  induction x using induction_on with
  | h a => rw [comul_mk, h, LusztigFreeComulSanity.lid_map_algebraMapInv_comul]

/-- The functional `(1, ·)` is a counit on the right: `(1 ⊗ (1, ·)) r (x) = x`. -/
theorem rid_map_form_one_comul (x : LusztigAlgebraB C) :
    TensorProduct.rid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map LinearMap.id (form C 1) (comul C x)) = x := by
  have h : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      TensorProduct.rid (RatFunc ℚ) (LusztigAlgebraB C)
        (TensorProduct.map LinearMap.id (form C 1)
          (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t)) =
      mk C (TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map LinearMap.id
          (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [form_one_mk]
    | add a b ha hb => simp only [map_add, ha, hb]
  induction x using induction_on with
  | h a => rw [comul_mk, h, LusztigFreeComulSanity.rid_map_algebraMapInv_comul]

/-! ### The adjunction with the product and the skew derivations -/

/-- Pairing `r` of a class with classes is computed in the free algebra. -/
theorem mul'_map_form_map_mk (b c : FreeAlgebra (RatFunc ℚ) I)
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (form C (mk C b)) (form C (mk C c))
        (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t)) =
    LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (LusztigFree.form C b) (LusztigFree.form C c) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x₁ x₂ => simp [form_mk]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The adjunction of `r` with the product for Lusztig's form on `f`:
`(x, y z) = (r (x), y ⊗ z)`, where the pairing of `x₁ ⊗ x₂` with `y ⊗ z` is `(x₁, y) (x₂, z)`. -/
theorem form_mul_eq_comul (x y z : LusztigAlgebraB C) :
    form C x (y * z) = LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (form C y) (form C z) (comul C x)) := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b =>
      induction z using induction_on with
      | h c =>
        rw [comul_mk, mul'_map_form_map_mk, ← map_mul, form_mk,
          LusztigFreeComulSanity.form_mul_eq_comul]

/-- The adjunction in the other variable: `(x x', y) = (x ⊗ x', r (y))`. -/
theorem form_mul_eq_comul' (x x' y : LusztigAlgebraB C) :
    form C (x * x') y = LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (form C x) (form C x') (comul C y)) := by
  rw [form_symm, form_mul_eq_comul]

/-- The component of `r (x)` in `f_i ⊗ f` is `θ_i ⊗ _i r (x)`: contracting the first factor of
`r (x)` against `θ_i` by the form gives `(θ_i, θ_i) _i r (x)`. -/
theorem lid_map_form_comul (i : I) (x : LusztigAlgebraB C) :
    TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C (theta C i)) LinearMap.id (comul C x)) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ • der C i x := by
  have h : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
        (TensorProduct.map (form C (theta C i)) LinearMap.id
          (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t)) =
      mk C (TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (LusztigFree.form C (ι (RatFunc ℚ) i)) LinearMap.id t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [← mk_ι, form_mk]
    | add a b ha hb => simp only [map_add, ha, hb]
  induction x using induction_on with
  | h a => rw [comul_mk, h, LusztigFreeComulSanity.lid_map_form_comul, map_smul, der_mk]

/-- The component of `r (x)` in `f ⊗ f_i` is `r_i (x) ⊗ θ_i`: contracting the second factor of
`r (x)` against `θ_i` by the form gives `(θ_i, θ_i) r_i (x)`. -/
theorem rid_map_form_comul (i : I) (x : LusztigAlgebraB C) :
    TensorProduct.rid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map LinearMap.id (form C (theta C i)) (comul C x)) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ • derRight C i x := by
  have h : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      TensorProduct.rid (RatFunc ℚ) (LusztigAlgebraB C)
        (TensorProduct.map LinearMap.id (form C (theta C i))
          (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t)) =
      mk C (TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map LinearMap.id (LusztigFree.form C (ι (RatFunc ℚ) i)) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [← mk_ι, form_mk]
    | add a b ha hb => simp only [map_add, ha, hb]
  induction x using induction_on with
  | h a => rw [comul_mk, h, LusztigFreeComulSanity.rid_map_form_comul, map_smul, derRight_mk]

/-! ### The form is determined by `r` -/

open Classical in
/-- The form of `f` is the only bilinear form on `f` with `(1, 1) = 1`,
`(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹`, `(x, y y') = (r (x), y ⊗ y')` and
`(x x', y) = (x ⊗ x', r (y))`, where the pairing of `x₁ ⊗ x₂` with `y ⊗ y'` is
`(x₁, y) (x₂, y')`. -/
theorem form_unique
    (B : LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ)
    (h11 : B 1 1 = 1)
    (hθ : ∀ i j, B (theta C i) (theta C j) =
      if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ else 0)
    (hr : ∀ x y y', B x (y * y') = LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (B.flip y) (B.flip y') (comul C x)))
    (hl : ∀ x x' y, B (x * x') y = LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (B x) (B x') (comul C y))) : B = form C := by
  have h : B.compl₁₂ (mk C).toLinearMap (mk C).toLinearMap = LusztigFree.form C := by
    refine LusztigFreeComulSanity.form_unique C _ ?_ ?_ ?_ ?_
    · rw [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, map_one]
      exact h11
    · intro i j
      exact hθ i j
    · intro x y y'
      rw [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul,
        hr, comul_mk, ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp]
      rfl
    · intro x x' y
      rw [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul,
        hl, comul_mk, ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp]
      rfl
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b =>
      rw [form_mk, ← h]
      rfl

/-! ### The relations of `f` -/

/-- Generators with `i · j = 0` commute in `f`: the commutator `θ_i θ_j - θ_j θ_i` of the free
algebra is primitive, hence lies in the radical of the form. -/
theorem theta_mul_theta_comm (i j : I) (h : C.pairing i j = 0) :
    theta C i * theta C j = theta C j * theta C i := by
  rw [← sub_eq_zero, ← mk_ι, ← mk_ι, ← map_mul, ← map_mul, ← map_sub, mk_eq_zero_iff]
  exact LusztigFreeComulSanity.form_commutator_eq_zero C i j h

/-- The quantum Serre relation `(q + q⁻¹) θ_i θ_j θ_i = θ_i² θ_j + θ_j θ_i²` holds in `f` for
`i · i = 2` and `i · j = -1`: the Serre element of the free algebra is primitive, hence lies in
the radical of the form. -/
theorem theta_serre (i j : I) (hi : C.pairing i i = 2) (hij : C.pairing i j = -1) :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) • (theta C i * theta C j * theta C i) =
      theta C i * theta C i * theta C j + theta C j * theta C i * theta C i := by
  have h := (mk_eq_zero_iff C _).mpr (LusztigFreeComulSanity.form_serre_eq_zero C i j hi hij)
  rw [map_sub, map_sub, map_smul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, mk_ι,
    mk_ι] at h
  exact sub_eq_zero.mp ((sub_sub _ _ _).symm.trans h)

/-! ### Coassociativity -/

/-- `r` is coassociative on `f`: `(r ⊗ 1) r (x)` and `(1 ⊗ r) r (x)` agree in `f ⊗ f ⊗ f`. -/
theorem comul_coassoc (x : LusztigAlgebraB C) :
    TensorProduct.assoc (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C) (LusztigAlgebraB C)
        (TensorProduct.map (comul C) LinearMap.id (comul C x)) =
      TensorProduct.map LinearMap.id (comul C) (comul C x) := by
  have h0 : ∀ (s : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
      (b : FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.assoc (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C) (LusztigAlgebraB C)
        (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap s ⊗ₜ[RatFunc ℚ] mk C b) =
      TensorProduct.map (mk C).toLinearMap
        (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap)
        (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
          (FreeAlgebra (RatFunc ℚ) I) (s ⊗ₜ[RatFunc ℚ] b)) := by
    intro s b
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a a' => simp
    | add a a' ha ha' => simp only [map_add, TensorProduct.add_tmul, ha, ha']
  have h1 : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      TensorProduct.assoc (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C) (LusztigAlgebraB C)
        (TensorProduct.map (comul C) LinearMap.id
          (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t)) =
      TensorProduct.map (mk C).toLinearMap
        (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap)
        (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
          (FreeAlgebra (RatFunc ℚ) I)
          (TensorProduct.map (LusztigFree.comul C) LinearMap.id t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply, comul_mk,
        h0]
    | add a b ha hb => simp only [map_add, ha, hb]
  have h2 : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      TensorProduct.map LinearMap.id (comul C)
        (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t) =
      TensorProduct.map (mk C).toLinearMap
        (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap)
        (TensorProduct.map LinearMap.id (LusztigFree.comul C) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply, comul_mk]
    | add a b ha hb => simp only [map_add, ha, hb]
  induction x using induction_on with
  | h a => rw [comul_mk, h1, h2, LusztigFreeComulSanity.comul_coassoc]

/-! ### Type `A₂` -/

/-- In type `A₂`, `r (θ₁ θ₂) = θ₁ θ₂ ⊗ 1 + θ₁ ⊗ θ₂ + q θ₂ ⊗ θ₁ + 1 ⊗ θ₁ θ₂`. -/
theorem typeA_two_comul_theta_mul_theta :
    comul (CartanDatum.typeA 2)
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) =
      (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) ⊗ₜ[RatFunc ℚ] 1 +
        theta (CartanDatum.typeA 2) 0 ⊗ₜ[RatFunc ℚ] theta (CartanDatum.typeA 2) 1 +
        (RatFunc.X : RatFunc ℚ) •
          (theta (CartanDatum.typeA 2) 1 ⊗ₜ[RatFunc ℚ] theta (CartanDatum.typeA 2) 0) +
        1 ⊗ₜ[RatFunc ℚ] (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) := by
  have hp : (CartanDatum.typeA 2).pairing 0 1 = -1 := by decide
  rw [comul_theta_mul_theta, hp, neg_neg, zpow_one]

open Classical in
/-- `(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹` on `f`. -/
theorem form_theta_theta (i j : I) : form C (theta C i) (theta C j) =
    if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ else 0 := by
  have h := LusztigFreeComulSanity.form_ι_ι_mul C i j 1
  rw [mul_one, map_one, mul_one] at h
  rw [← mk_ι, ← mk_ι, form_mk, h]

/-- `(θ_i, 1) = 0` on `f`. -/
theorem form_theta_one (i : I) : form C (theta C i) 1 = 0 := by
  rw [form_symm, ← mk_ι, form_one_mk]
  simp [FreeAlgebra.algebraMapInv]

open Classical in
/-- `(θ_i, θ_j x) = δ_ij (1 - q_i²)⁻¹ (1, x)` on `f`. -/
theorem form_theta_theta_mul (i j : I) (x : LusztigAlgebraB C) :
    form C (theta C i) (theta C j * x) =
      if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * form C 1 x else 0 := by
  induction x using induction_on with
  | h a =>
    rw [← mk_ι, ← mk_ι, ← map_mul, form_mk, LusztigFreeComulSanity.form_ι_ι_mul, form_one_mk]

/-- In type `A₂` the comultiplication of `f` is not cocommutative: exchanging the two factors
of `r (θ₁ θ₂)` changes it. -/
theorem typeA_two_comm_comul_ne :
    TensorProduct.comm (RatFunc ℚ) (LusztigAlgebraB (CartanDatum.typeA 2))
        (LusztigAlgebraB (CartanDatum.typeA 2))
        (comul (CartanDatum.typeA 2)
          (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1)) ≠
      comul (CartanDatum.typeA 2)
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) := by
  intro h
  rw [typeA_two_comul_theta_mul_theta] at h
  have h2 := congrArg (fun t => LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
    (TensorProduct.map (form (CartanDatum.typeA 2) (theta (CartanDatum.typeA 2) 0))
      (form (CartanDatum.typeA 2) (theta (CartanDatum.typeA 2) 1)) t)) h
  have hc := LusztigFree.one_sub_sq_ne_zero (CartanDatum.typeA 2) 0
  have h0 : (CartanDatum.typeA 2).d 0 = 1 := rfl
  have h1 : (CartanDatum.typeA 2).d 1 = 1 := rfl
  simp [form_theta_theta, form_theta_one, form_theta_theta_mul, h0, h1] at h2
  have hc2 : (1 - (RatFunc.X : RatFunc ℚ) ^ 2) ≠ 0 := by simpa [h0] using hc
  have h3 : ((RatFunc.X : RatFunc ℚ) - 1) *
      ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ * (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) = 0 := by
    linear_combination h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact ratFunc_X_pow_ne_one one_ne_zero (by simpa using sub_eq_zero.mp h4)
  · exact mul_ne_zero (inv_ne_zero hc2) (inv_ne_zero hc2) h4

/-- In type `A₂` the twist is visible in `f`: `r (θ₁ θ₂)` is not
`θ₁ θ₂ ⊗ 1 + θ₁ ⊗ θ₂ + θ₂ ⊗ θ₁ + 1 ⊗ θ₁ θ₂`. -/
theorem typeA_two_comul_ne_untwisted :
    comul (CartanDatum.typeA 2)
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) ≠
      (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) ⊗ₜ[RatFunc ℚ] 1 +
        theta (CartanDatum.typeA 2) 0 ⊗ₜ[RatFunc ℚ] theta (CartanDatum.typeA 2) 1 +
        theta (CartanDatum.typeA 2) 1 ⊗ₜ[RatFunc ℚ] theta (CartanDatum.typeA 2) 0 +
        1 ⊗ₜ[RatFunc ℚ] (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) := by
  intro h
  rw [typeA_two_comul_theta_mul_theta] at h
  have h2 := congrArg (fun t => LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
    (TensorProduct.map (form (CartanDatum.typeA 2) (theta (CartanDatum.typeA 2) 1))
      (form (CartanDatum.typeA 2) (theta (CartanDatum.typeA 2) 0)) t)) h
  have hc := LusztigFree.one_sub_sq_ne_zero (CartanDatum.typeA 2) 0
  have h0 : (CartanDatum.typeA 2).d 0 = 1 := rfl
  have h1 : (CartanDatum.typeA 2).d 1 = 1 := rfl
  simp [form_theta_theta, form_theta_one, form_theta_theta_mul, h0, h1] at h2
  have hc2 : (1 - (RatFunc.X : RatFunc ℚ) ^ 2) ≠ 0 := by simpa [h0] using hc
  have h3 : ((RatFunc.X : RatFunc ℚ) - 1) *
      ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ * (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) = 0 := by
    linear_combination h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact ratFunc_X_pow_ne_one one_ne_zero (by simpa using sub_eq_zero.mp h4)
  · exact mul_ne_zero (inv_ne_zero hc2) (inv_ne_zero hc2) h4

/-- In type `A₂`: `(q + q⁻¹) θ₁ θ₂ θ₁ = θ₁² θ₂ + θ₂ θ₁²` in `f`. -/
theorem typeA_two_theta_serre :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0) =
      theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 0 *
          theta (CartanDatum.typeA 2) 1 +
        theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 *
          theta (CartanDatum.typeA 2) 0 :=
  theta_serre _ 0 1 (by decide) (by decide)

end QuantumGroup.LusztigComulSanity
