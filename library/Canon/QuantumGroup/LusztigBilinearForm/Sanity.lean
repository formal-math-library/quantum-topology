/-
Tests for Lusztig's bilinear form on the free algebra `'f`.
-/
import Canon.QuantumGroup.LusztigBilinearForm
import Canon.QuantumGroup.LusztigForm.Sanity
import Canon.QuantumGroup.LusztigFreeComul.Sanity
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# Tests for `QuantumGroup.lusztigBilinearForm`

* The form is `LusztigFree.form C`, the form given by its recursion on monomials,
  `(θ_i x, y) = (1 - q_i²)⁻¹ (x, _i r (y))`.
* The four laws, with the pairing of two tensors taken factor by factor (Mathlib's tensor
  product of bilinear forms): `(1, 1) = 1`; `(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹`;
  `(x, y y') = (r x, y ⊗ y')`; `(x x', y) = (x ⊗ x', r y)`.
* The last two laws with `r` given by its rules: for the twisted product
  `(θ_u₁ ⊗ θ_u₂)(θ_v₁ ⊗ θ_v₂) = q^(-|u₂|·|v₁|) θ_u₁ θ_v₁ ⊗ θ_u₂ θ_v₂` of monomials there is
  exactly one multiplicative linear map `r` with `r (1) = 1 ⊗ 1` and
  `r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i`, and the form satisfies the two laws for it; a form that
  satisfies the four laws for such a product and such a map is `lusztigBilinearForm C`; the
  pairing of `θ_i` and of `θ_i θ_j` with a product, term by term of `r (θ_i)` and of
  `r (θ_i θ_j)`.
* For a datum with all `d i = 1`, as the datum of a graph is, `(θ_i, θ_i) = (1 - q²)⁻¹`.
* Existence and uniqueness: exactly one bilinear form satisfies the four laws, and it is
  `lusztigBilinearForm C`.
* The second law is needed: the product of the constant terms satisfies the other three laws
  and is not the form.  Twice the form is not the form.
* The form is symmetric, and monomials of different weights are orthogonal in the cases
  `(1, θ_i) = 0` and `(θ_i, θ_j θ_k) = 0`.
* In the datum of the graph with two vertices and one edge: `(θ₁ θ₂, θ₁ θ₂) = (1 - q²)⁻²` and
  `(θ₁ θ₂, θ₂ θ₁) = q (1 - q²)⁻²`, where the power of `q` comes from the twist of the product
  on `'f ⊗ 'f`; the commutator `θ₁ θ₂ - θ₂ θ₁` is not orthogonal to `'f`, while the quantum
  Serre element is.
* The powers of a generator are not orthogonal to themselves.
* In the datum of type `B₂`, which is not that of a graph: `(θ₁, θ₁) = (1 - q²)⁻¹` for the short
  generator, `(θ₂, θ₂) = (1 - q⁴)⁻¹` for the long one, `(θ₁ θ₂, θ₁ θ₂) = (1 - q²)⁻¹ (1 - q⁴)⁻¹`
  and `(θ₁ θ₂, θ₂ θ₁) = q² (1 - q²)⁻¹ (1 - q⁴)⁻¹`.
-/

namespace QuantumGroup.LusztigBilinearFormSanity

open LusztigFree FreeAlgebra TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-! ### The pairing of tensors -/

/-- The tensor product of a bilinear form with itself pairs two tensors factor by factor:
`(x₁ ⊗ x₂, y₁ ⊗ y₂) = (x₁, y₁) (x₂, y₂)`. -/
theorem tmul_apply_tmul
    (B : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ)
    (x₁ x₂ y₁ y₂ : FreeAlgebra (RatFunc ℚ) I) :
    LinearMap.BilinForm.tmul B B (x₁ ⊗ₜ[RatFunc ℚ] x₂) (y₁ ⊗ₜ[RatFunc ℚ] y₂) =
      B x₁ y₁ * B x₂ y₂ := by
  rw [LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

/-- The pairing of a tensor `t` with `y ⊗ y'` is the sum of the products `(t₁, y) (t₂, y')` over
the terms `t₁ ⊗ t₂` of `t`. -/
theorem tmul_apply_right
    (B : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ)
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
    (y y' : FreeAlgebra (RatFunc ℚ) I) :
    LinearMap.BilinForm.tmul B B t (y ⊗ₜ[RatFunc ℚ] y') =
      LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ) (TensorProduct.map (B.flip y) (B.flip y') t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x₁ x₂ =>
    rw [tmul_apply_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.flip_apply,
      LinearMap.flip_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- The pairing of `x ⊗ x'` with a tensor `t` is the sum of the products `(x, t₁) (x', t₂)` over
the terms `t₁ ⊗ t₂` of `t`. -/
theorem tmul_apply_left
    (B : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ)
    (x x' : FreeAlgebra (RatFunc ℚ) I)
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    LinearMap.BilinForm.tmul B B (x ⊗ₜ[RatFunc ℚ] x') t =
      LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ) (TensorProduct.map (B x) (B x') t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y₁ y₂ => rw [tmul_apply_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

/-! ### The link with the recursive form -/

/-- The form is `LusztigFree.form C`, the form given by its recursion on monomials: that form
satisfies the four laws, and a form that satisfies them is that form. -/
theorem lusztigBilinearForm_eq_form : lusztigBilinearForm C = LusztigFree.form C := by
  classical
  have hform : LusztigFree.form C 1 1 = 1 ∧
      (∀ i j, LusztigFree.form C (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) =
        if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ else 0) ∧
      (∀ x y y', LusztigFree.form C x (y * y') =
        LinearMap.BilinForm.tmul (LusztigFree.form C) (LusztigFree.form C) (comul C x)
          (y ⊗ₜ[RatFunc ℚ] y')) ∧
      ∀ x x' y, LusztigFree.form C (x * x') y =
        LinearMap.BilinForm.tmul (LusztigFree.form C) (LusztigFree.form C)
          (x ⊗ₜ[RatFunc ℚ] x') (comul C y) := by
    refine ⟨LusztigFreeComulSanity.form_one_one C, LusztigFreeComulSanity.form_ι_ι C,
      fun x y y' => ?_, fun x x' y => ?_⟩
    · rw [tmul_apply_right]
      have h : ∀ z : FreeAlgebra (RatFunc ℚ) I,
          (LusztigFree.form C).flip z = LusztigFree.form C z :=
        fun z => LinearMap.ext fun w => LusztigFormSanity.form_symm C w z
      rw [h, h]
      exact LusztigFreeComulSanity.form_mul_eq_comul C x y y'
    · rw [tmul_apply_left]
      exact LusztigFreeComulSanity.form_mul_eq_comul' C x x' y
  exact ((LusztigFree.existsUnique_form_laws C
    fun i => (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹).choose_spec.2 _ hform).symm

/-- The recursion on monomials: `(θ_i x, y) = (1 - q_i²)⁻¹ (x, _i r (y))`. -/
theorem lusztigBilinearForm_ι_mul (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    lusztigBilinearForm C (ι (RatFunc ℚ) i * x) y =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * lusztigBilinearForm C x (der C i y) := by
  rw [lusztigBilinearForm_eq_form]
  exact LusztigFormSanity.form_ι_mul C i x y

/-- Two tensors are paired factor by factor: `(x₁ ⊗ x₂, y₁ ⊗ y₂) = (x₁, y₁) (x₂, y₂)`. -/
theorem lusztigBilinearForm_tmul_apply_tmul (x₁ x₂ y₁ y₂ : FreeAlgebra (RatFunc ℚ) I) :
    LinearMap.BilinForm.tmul (lusztigBilinearForm C) (lusztigBilinearForm C)
        (x₁ ⊗ₜ[RatFunc ℚ] x₂) (y₁ ⊗ₜ[RatFunc ℚ] y₂) =
      lusztigBilinearForm C x₁ y₁ * lusztigBilinearForm C x₂ y₂ :=
  tmul_apply_tmul _ x₁ x₂ y₁ y₂

/-! ### The four laws -/

/-- The first law: `(1, 1) = 1`. -/
theorem lusztigBilinearForm_one_one :
    lusztigBilinearForm C (1 : FreeAlgebra (RatFunc ℚ) I) 1 = 1 := by
  rw [lusztigBilinearForm_eq_form]
  exact LusztigFormSanity.form_one_one C

open Classical in
/-- The second law: `(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹`, with `q_i = q ^ d i`. -/
theorem lusztigBilinearForm_ι_ι (i j : I) :
    lusztigBilinearForm C (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) =
      if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ else 0 := by
  rw [lusztigBilinearForm_eq_form]
  exact LusztigFreeComulSanity.form_ι_ι C i j

/-- The form is symmetric. -/
theorem lusztigBilinearForm_symm (x y : FreeAlgebra (RatFunc ℚ) I) :
    lusztigBilinearForm C x y = lusztigBilinearForm C y x := by
  rw [lusztigBilinearForm_eq_form]
  exact LusztigFormSanity.form_symm C x y

/-- The third law: `(x, y y') = (r x, y ⊗ y')`. -/
theorem lusztigBilinearForm_mul_right (x y y' : FreeAlgebra (RatFunc ℚ) I) :
    lusztigBilinearForm C x (y * y') =
      LinearMap.BilinForm.tmul (lusztigBilinearForm C) (lusztigBilinearForm C) (comul C x)
        (y ⊗ₜ[RatFunc ℚ] y') := by
  rw [lusztigBilinearForm_eq_form, tmul_apply_right]
  have h : ∀ z : FreeAlgebra (RatFunc ℚ) I,
      (LusztigFree.form C).flip z = LusztigFree.form C z :=
    fun z => LinearMap.ext fun w => LusztigFormSanity.form_symm C w z
  rw [h, h]
  exact LusztigFreeComulSanity.form_mul_eq_comul C x y y'

/-- The fourth law: `(x x', y) = (x ⊗ x', r y)`. -/
theorem lusztigBilinearForm_mul_left (x x' y : FreeAlgebra (RatFunc ℚ) I) :
    lusztigBilinearForm C (x * x') y =
      LinearMap.BilinForm.tmul (lusztigBilinearForm C) (lusztigBilinearForm C)
        (x ⊗ₜ[RatFunc ℚ] x') (comul C y) := by
  rw [lusztigBilinearForm_eq_form, tmul_apply_left]
  exact LusztigFreeComulSanity.form_mul_eq_comul' C x x' y

/-! ### The last two laws with `r` given by its rules -/

/-- The last two laws in the words of the source, with the comultiplication fixed by its
rules.  There is a bilinear product `M` on `'f ⊗ 'f`, the twisted product, with
`(θ_u₁ ⊗ θ_u₂) (θ_v₁ ⊗ θ_v₂) = q^(-|u₂|·|v₁|) θ_u₁ θ_v₁ ⊗ θ_u₂ θ_v₂` for the monomials `θ_u` of
words `u`, where `|u₂|·|v₁|` is the sum of `a · b` over the letters `a` of `u₂` and `b` of
`v₁`; there is a linear map `r : 'f → 'f ⊗ 'f` with `r (1) = 1 ⊗ 1`,
`r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i` and `r (x y) = r (x) r (y)` for this product, and only one; and
for this `r` the form satisfies `(x, y y') = (r x, y ⊗ y')` and `(x x', y) = (x ⊗ x', r y)`. -/
theorem exists_twistedMul_comul_laws :
    ∃ M : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
        FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
          FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      (∀ u₁ u₂ v₁ v₂ : List I,
        M ((u₁.map (ι (RatFunc ℚ))).prod ⊗ₜ[RatFunc ℚ] (u₂.map (ι (RatFunc ℚ))).prod)
            ((v₁.map (ι (RatFunc ℚ))).prod ⊗ₜ[RatFunc ℚ] (v₂.map (ι (RatFunc ℚ))).prod) =
          ((RatFunc.X : RatFunc ℚ) ^
              (-(u₂.map fun a => (v₁.map fun b => C.pairing a b).sum).sum)) •
            (((u₁ ++ v₁).map (ι (RatFunc ℚ))).prod ⊗ₜ[RatFunc ℚ]
              ((u₂ ++ v₂).map (ι (RatFunc ℚ))).prod)) ∧
      ∃ r : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
          FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
        r 1 = (1 : FreeAlgebra (RatFunc ℚ) I) ⊗ₜ[RatFunc ℚ] 1 ∧
        (∀ i, r (ι (RatFunc ℚ) i) =
          ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] 1 + 1 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i) ∧
        (∀ x y, r (x * y) = M (r x) (r y)) ∧
        (∀ r' : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
            FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
          r' 1 = (1 : FreeAlgebra (RatFunc ℚ) I) ⊗ₜ[RatFunc ℚ] 1 →
          (∀ i, r' (ι (RatFunc ℚ) i) =
            ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] 1 + 1 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i) →
          (∀ x y, r' (x * y) = M (r' x) (r' y)) → r' = r) ∧
        (∀ x y y', lusztigBilinearForm C x (y * y') =
          LinearMap.BilinForm.tmul (lusztigBilinearForm C) (lusztigBilinearForm C) (r x)
            (y ⊗ₜ[RatFunc ℚ] y')) ∧
        ∀ x x' y, lusztigBilinearForm C (x * x') y =
          LinearMap.BilinForm.tmul (lusztigBilinearForm C) (lusztigBilinearForm C)
            (x ⊗ₜ[RatFunc ℚ] x') (r y) := by
  refine ⟨LusztigFreeComulSanity.twistedMul C, fun u₁ u₂ v₁ v₂ => ?_, comul C,
    LusztigFreeComulSanity.comul_one C, LusztigFreeComulSanity.comul_ι C,
    LusztigFreeComulSanity.comul_mul C,
    fun r' h1 hι hmul => LusztigFreeComulSanity.comul_unique C r' h1 hι hmul,
    lusztigBilinearForm_mul_right C, lusztigBilinearForm_mul_left C⟩
  have h := LusztigFreeComulSanity.twistedMul_word C u₁ u₂ v₁ v₂
  rw [← word_append, ← word_append] at h
  exact h

/-- The third law on a generator, where `r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i` is visible:
`(θ_i, y y') = (θ_i, y) (1, y') + (1, y) (θ_i, y')`. -/
theorem lusztigBilinearForm_ι_apply_mul (i : I) (y y' : FreeAlgebra (RatFunc ℚ) I) :
    lusztigBilinearForm C (ι (RatFunc ℚ) i) (y * y') =
      lusztigBilinearForm C (ι (RatFunc ℚ) i) y * lusztigBilinearForm C 1 y' +
        lusztigBilinearForm C 1 y * lusztigBilinearForm C (ι (RatFunc ℚ) i) y' := by
  rw [lusztigBilinearForm_mul_right, LusztigFreeComulSanity.comul_ι, map_add,
    LinearMap.add_apply, tmul_apply_tmul, tmul_apply_tmul]

/-- The twist in a value: `(θ_i θ_j, y y')` is the pairing of
`r (θ_i θ_j) = θ_i θ_j ⊗ 1 + θ_i ⊗ θ_j + q^(-i·j) θ_j ⊗ θ_i + 1 ⊗ θ_i θ_j` with `y ⊗ y'`, the
power of `q` standing at the term in which `θ_j` has passed `θ_i`. -/
theorem lusztigBilinearForm_ι_mul_ι_mul (i j : I) (y y' : FreeAlgebra (RatFunc ℚ) I) :
    lusztigBilinearForm C (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) (y * y') =
      lusztigBilinearForm C (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) y * lusztigBilinearForm C 1 y' +
        lusztigBilinearForm C (ι (RatFunc ℚ) i) y * lusztigBilinearForm C (ι (RatFunc ℚ) j) y' +
        (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) *
          (lusztigBilinearForm C (ι (RatFunc ℚ) j) y *
            lusztigBilinearForm C (ι (RatFunc ℚ) i) y') +
        lusztigBilinearForm C 1 y *
          lusztigBilinearForm C (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) y' := by
  rw [lusztigBilinearForm_mul_right, LusztigFreeComulSanity.comul_ι_mul_ι]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, tmul_apply_tmul,
    smul_eq_mul]

/-! ### The datum of a graph -/

open Classical in
/-- When all `d i` are `1`, as for the datum of a graph, the second law reads
`(θ_i, θ_j) = δ_ij (1 - q²)⁻¹`. -/
theorem lusztigBilinearForm_ι_ι_of_isSymmetric (h : C.IsSymmetric) (i j : I) :
    lusztigBilinearForm C (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) =
      if i = j then (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ else 0 := by
  rw [lusztigBilinearForm_ι_ι, h i, pow_one]

/-! ### Existence and uniqueness -/

open Classical in
/-- Uniqueness: a bilinear form that satisfies the four laws is `lusztigBilinearForm C`. -/
theorem eq_lusztigBilinearForm_of_laws
    (B : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ)
    (h1 : B 1 1 = 1)
    (h2 : ∀ i j, B (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) =
      if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ else 0)
    (h3 : ∀ x y y', B x (y * y') =
      LinearMap.BilinForm.tmul B B (comul C x) (y ⊗ₜ[RatFunc ℚ] y'))
    (h4 : ∀ x x' y, B (x * x') y =
      LinearMap.BilinForm.tmul B B (x ⊗ₜ[RatFunc ℚ] x') (comul C y)) :
    B = lusztigBilinearForm C := by
  rw [lusztigBilinearForm_eq_form]
  refine LusztigFreeComulSanity.form_unique C B h1 h2 (fun x y y' => ?_) (fun x x' y => ?_)
  · rw [h3, tmul_apply_right]
  · rw [h4, tmul_apply_left]

open Classical in
/-- Existence and uniqueness: exactly one bilinear form on `'f` satisfies the four laws. -/
theorem existsUnique_laws :
    ∃! B : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
        RatFunc ℚ,
      B 1 1 = 1 ∧
      (∀ i j, B (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) =
        if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ else 0) ∧
      (∀ x y y', B x (y * y') =
        LinearMap.BilinForm.tmul B B (comul C x) (y ⊗ₜ[RatFunc ℚ] y')) ∧
      ∀ x x' y, B (x * x') y =
        LinearMap.BilinForm.tmul B B (x ⊗ₜ[RatFunc ℚ] x') (comul C y) :=
  ⟨lusztigBilinearForm C,
    ⟨lusztigBilinearForm_one_one C, lusztigBilinearForm_ι_ι C, lusztigBilinearForm_mul_right C,
      lusztigBilinearForm_mul_left C⟩,
    fun B hB => eq_lusztigBilinearForm_of_laws C B hB.1 hB.2.1 hB.2.2.1 hB.2.2.2⟩

open Classical in
/-- Uniqueness with `r` given by its rules: for a bilinear product `M` on `'f ⊗ 'f` with
`(θ_u₁ ⊗ θ_u₂) (θ_v₁ ⊗ θ_v₂) = q^(-|u₂|·|v₁|) θ_u₁ θ_v₁ ⊗ θ_u₂ θ_v₂` on monomials and a linear
map `r` with `r (1) = 1 ⊗ 1`, `r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i` and `r (x y) = r (x) r (y)` for this
product, a bilinear form that satisfies the four laws with this `r` is
`lusztigBilinearForm C`. -/
theorem eq_lusztigBilinearForm_of_twistedMul_comul_laws
    (M : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
        FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
    (hM : ∀ u₁ u₂ v₁ v₂ : List I,
      M ((u₁.map (ι (RatFunc ℚ))).prod ⊗ₜ[RatFunc ℚ] (u₂.map (ι (RatFunc ℚ))).prod)
          ((v₁.map (ι (RatFunc ℚ))).prod ⊗ₜ[RatFunc ℚ] (v₂.map (ι (RatFunc ℚ))).prod) =
        ((RatFunc.X : RatFunc ℚ) ^
            (-(u₂.map fun a => (v₁.map fun b => C.pairing a b).sum).sum)) •
          (((u₁ ++ v₁).map (ι (RatFunc ℚ))).prod ⊗ₜ[RatFunc ℚ]
            ((u₂ ++ v₂).map (ι (RatFunc ℚ))).prod))
    (r : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
    (hr1 : r 1 = (1 : FreeAlgebra (RatFunc ℚ) I) ⊗ₜ[RatFunc ℚ] 1)
    (hrι : ∀ i, r (ι (RatFunc ℚ) i) =
      ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] 1 + 1 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i)
    (hrmul : ∀ x y, r (x * y) = M (r x) (r y))
    (B : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ)
    (h1 : B 1 1 = 1)
    (h2 : ∀ i j, B (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) =
      if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ else 0)
    (h3 : ∀ x y y', B x (y * y') = LinearMap.BilinForm.tmul B B (r x) (y ⊗ₜ[RatFunc ℚ] y'))
    (h4 : ∀ x x' y, B (x * x') y = LinearMap.BilinForm.tmul B B (x ⊗ₜ[RatFunc ℚ] x') (r y)) :
    B = lusztigBilinearForm C := by
  have hMeq : M = LusztigFreeComulSanity.twistedMul C := by
    refine LinearMap.ext fun s => LinearMap.ext fun t => ?_
    induction s using LusztigFreeComulSanity.tensor_induction_word with
    | hw u₁ u₂ =>
      induction t using LusztigFreeComulSanity.tensor_induction_word with
      | hw v₁ v₂ =>
        have h := LusztigFreeComulSanity.twistedMul_word C u₁ u₂ v₁ v₂
        rw [← word_append, ← word_append] at h
        rw [h]
        exact hM u₁ u₂ v₁ v₂
      | hadd t t' ht ht' => rw [map_add, map_add, ht, ht']
      | hsmul a t ht => rw [map_smul, map_smul, ht]
    | hadd s s' hs hs' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hs, hs']
    | hsmul a s hs => rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hs]
  subst hMeq
  have hr : r = comul C := LusztigFreeComulSanity.comul_unique C r hr1 hrι hrmul
  subst hr
  exact eq_lusztigBilinearForm_of_laws C B h1 h2 h3 h4

/-! ### The laws are needed -/

/-- Twice the form is not the form: it pairs `1` with `1` to `2`. -/
theorem two_smul_ne :
    (2 : RatFunc ℚ) • lusztigBilinearForm C ≠ lusztigBilinearForm C := by
  intro h
  have h1 := congrArg (fun B => B (1 : FreeAlgebra (RatFunc ℚ) I) 1) h
  simp only [LinearMap.smul_apply, lusztigBilinearForm_one_one, smul_eq_mul, mul_one] at h1
  norm_num at h1

/-- The product of the constant terms, `(x, y) ↦ ε (x) ε (y)`. -/
noncomputable def constantTermForm (I : Type*) :
    FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ :=
  (LinearMap.mul (RatFunc ℚ) (RatFunc ℚ)).compl₁₂
    (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
    (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap

/-- The value of the product of the constant terms. -/
theorem constantTermForm_apply (x y : FreeAlgebra (RatFunc ℚ) I) :
    constantTermForm I x y = FreeAlgebra.algebraMapInv x * FreeAlgebra.algebraMapInv y :=
  rfl

/-- The sum of the products of the constant terms of the two factors of `r (x)` is the constant
term of `x`. -/
theorem mul'_map_algebraMapInv_comul (x : FreeAlgebra (RatFunc ℚ) I) :
    LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map
        (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
        (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
        (comul C x)) = FreeAlgebra.algebraMapInv x := by
  have h : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
        (TensorProduct.map
          (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
          (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap t) =
        FreeAlgebra.algebraMapInv (TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
          (TensorProduct.map
            (FreeAlgebra.algebraMapInv :
              FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap LinearMap.id t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [h, LusztigFreeComulSanity.lid_map_algebraMapInv_comul]

/-- The product of the constant terms satisfies the first, the third and the fourth law. -/
theorem constantTermForm_laws :
    constantTermForm I 1 1 = 1 ∧
    (∀ x y y', constantTermForm I x (y * y') =
      LinearMap.BilinForm.tmul (constantTermForm I) (constantTermForm I) (comul C x)
        (y ⊗ₜ[RatFunc ℚ] y')) ∧
    ∀ x x' y, constantTermForm I (x * x') y =
      LinearMap.BilinForm.tmul (constantTermForm I) (constantTermForm I)
        (x ⊗ₜ[RatFunc ℚ] x') (comul C y) := by
  have key : ∀ (a b : RatFunc ℚ)
      (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
        (TensorProduct.map
          (a • (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap)
          (b • (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap) t) =
        a * b * LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
          (TensorProduct.map
            (FreeAlgebra.algebraMapInv :
              FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
            (FreeAlgebra.algebraMapInv :
              FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap t) := by
    intro a b t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
        LinearMap.mul'_apply, smul_eq_mul]
      ring
    | add s t hs ht => simp only [map_add, hs, ht, mul_add]
  refine ⟨by simp [constantTermForm_apply], fun x y y' => ?_, fun x x' y => ?_⟩
  · have hf : ∀ z : FreeAlgebra (RatFunc ℚ) I, (constantTermForm I).flip z =
        FreeAlgebra.algebraMapInv z • (FreeAlgebra.algebraMapInv :
          FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap := by
      intro z
      refine LinearMap.ext fun w => ?_
      simp [constantTermForm_apply, mul_comm]
    rw [tmul_apply_right, hf, hf, key, mul'_map_algebraMapInv_comul, constantTermForm_apply,
      map_mul]
    ring
  · have hf : ∀ z : FreeAlgebra (RatFunc ℚ) I, constantTermForm I z =
        FreeAlgebra.algebraMapInv z • (FreeAlgebra.algebraMapInv :
          FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap := by
      intro z
      refine LinearMap.ext fun w => ?_
      simp [constantTermForm_apply]
    rw [tmul_apply_left, hf x, hf x', key, mul'_map_algebraMapInv_comul, constantTermForm_apply,
      map_mul]

/-- The second law cannot be left out: the product of the constant terms satisfies the other
three laws, and it is not Lusztig's form, since it pairs every generator with itself to `0`. -/
theorem constantTermForm_ne (i : I) : constantTermForm I ≠ lusztigBilinearForm C := by
  intro h
  have h1 := congrArg (fun B => B (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) i)) h
  simp only [constantTermForm_apply] at h1
  rw [lusztigBilinearForm_eq_form] at h1
  exact LusztigFormSanity.form_ι_self_ne_zero C i (by rw [← h1]; simp [FreeAlgebra.algebraMapInv])

/-! ### Values -/

/-- `(1, θ_i) = 0`: the generators have no constant term. -/
theorem lusztigBilinearForm_one_ι (i : I) :
    lusztigBilinearForm C 1 (ι (RatFunc ℚ) i) = 0 := by
  have h := LusztigFormSanity.form_one C (ι (RatFunc ℚ) i)
  rw [lusztigBilinearForm_eq_form, h]
  simp [FreeAlgebra.algebraMapInv]

/-- `(θ_i, θ_j θ_k) = 0`: a generator is orthogonal to the monomials of length two. -/
theorem lusztigBilinearForm_ι_ι_mul_ι (i j k : I) :
    lusztigBilinearForm C (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j * ι (RatFunc ℚ) k) = 0 := by
  classical
  have h := LusztigFormSanity.form_ι_mul C i 1 (ι (RatFunc ℚ) j * ι (RatFunc ℚ) k)
  rw [mul_one, LusztigFormSanity.der_ι_mul, LusztigFormSanity.der_ι, map_add, map_smul,
    LusztigFormSanity.form_one, LusztigFormSanity.form_one] at h
  rw [lusztigBilinearForm_eq_form, h]
  split_ifs <;> simp [FreeAlgebra.algebraMapInv]

/-- No power of a generator is orthogonal to itself. -/
theorem lusztigBilinearForm_ι_pow_self_ne_zero (i : I) (n : ℕ) :
    lusztigBilinearForm C (ι (RatFunc ℚ) i ^ n) (ι (RatFunc ℚ) i ^ n) ≠ 0 := by
  rw [lusztigBilinearForm_eq_form]
  exact LusztigFormSanity.form_ι_pow_self_ne_zero C i n

/-- `(θ_i θ_j, θ_j θ_i) = q^(-i·j) (θ_i, θ_i) (θ_j, θ_j)` for `i ≠ j`: the power of `q` is the
twist of the product on `'f ⊗ 'f`. -/
theorem lusztigBilinearForm_ι_mul_ι_swap (i j : I) (h : j ≠ i) :
    lusztigBilinearForm C (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j)
        (ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) =
      (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) *
        lusztigBilinearForm C (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) i) *
        lusztigBilinearForm C (ι (RatFunc ℚ) j) (ι (RatFunc ℚ) j) := by
  classical
  rw [lusztigBilinearForm_ι_ι, lusztigBilinearForm_ι_ι, if_pos rfl, if_pos rfl,
    lusztigBilinearForm_eq_form]
  exact LusztigFormSanity.form_ι_mul_ι_swap C i j h

/-! ### The graph with two vertices and one edge -/

/-- For the graph with two vertices and one edge, `(1, 1) = 1`. -/
theorem typeA_two_one_one :
    lusztigBilinearForm (CartanDatum.typeA 2) (1 : FreeAlgebra (RatFunc ℚ) (Fin 2)) 1 = 1 :=
  lusztigBilinearForm_one_one _

/-- For the graph with two vertices and one edge, `(θ₁, θ₁) = (1 - q²)⁻¹`. -/
theorem typeA_two_ι_ι :
    lusztigBilinearForm (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0) (ι (RatFunc ℚ) 0) =
      (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ := by
  classical
  rw [lusztigBilinearForm_ι_ι_of_isSymmetric _ (fun _ => rfl), if_pos rfl]

/-- For the graph with two vertices and one edge, `(θ₁ θ₂, θ₁ θ₂) = (1 - q²)⁻²`. -/
theorem typeA_two_self :
    lusztigBilinearForm (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1)
        (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1) =
      ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) ^ 2 := by
  have h := LusztigFormSanity.form_ι_mul_ι_self (CartanDatum.typeA 2) 0 1 (by decide)
  have h0 : (CartanDatum.typeA 2).d 0 = 1 := rfl
  have h1 : (CartanDatum.typeA 2).d 1 = 1 := rfl
  rw [h0, h1, pow_one] at h
  rw [lusztigBilinearForm_eq_form, h]
  ring

/-- For the graph with two vertices and one edge, `(θ₁ θ₂, θ₂ θ₁) = q (1 - q²)⁻²`. -/
theorem typeA_two_swap :
    lusztigBilinearForm (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1)
        (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) =
      (RatFunc.X : RatFunc ℚ) * ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) ^ 2 := by
  rw [lusztigBilinearForm_eq_form]
  exact LusztigFormSanity.typeA_two_form_swap

/-- The value `(θ₁ θ₂, θ₂ θ₁)` is not the product `(θ₁, θ₁) (θ₂, θ₂)`, which a pairing without
the twist of the product on `'f ⊗ 'f` would give. -/
theorem typeA_two_swap_ne :
    lusztigBilinearForm (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1)
        (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) ≠
      lusztigBilinearForm (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0) (ι (RatFunc ℚ) 0) *
        lusztigBilinearForm (CartanDatum.typeA 2) (ι (RatFunc ℚ) 1) (ι (RatFunc ℚ) 1) := by
  classical
  rw [typeA_two_swap, lusztigBilinearForm_ι_ι_of_isSymmetric _ (fun _ => rfl),
    lusztigBilinearForm_ι_ι_of_isSymmetric _ (fun _ => rfl), if_pos rfl, if_pos rfl]
  have h := LusztigFormSanity.one_sub_sq_ne_zero (CartanDatum.typeA 2) 0
  have h0 : (CartanDatum.typeA 2).d 0 = 1 := rfl
  rw [h0, pow_one] at h
  intro he
  have h2 : (RatFunc.X : RatFunc ℚ) = 1 := by
    field_simp at he
    exact he
  exact LusztigFormSanity.X_pow_ne_one one_ne_zero (by rw [pow_one, h2])

/-- For the graph with two vertices and one edge, the commutator `θ₁ θ₂ - θ₂ θ₁` is not
orthogonal to `'f`: `(θ₁ θ₂, θ₁ θ₂ - θ₂ θ₁) = (1 - q) (1 - q²)⁻²`. -/
theorem typeA_two_commutator :
    lusztigBilinearForm (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1)
        (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1 - ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) =
      (1 - (RatFunc.X : RatFunc ℚ)) * ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) ^ 2 := by
  rw [lusztigBilinearForm_eq_form]
  exact LusztigFormSanity.typeA_two_form_commutator

/-- For the graph with two vertices and one edge, the quantum Serre element
`θ₁² θ₂ - (q + q⁻¹) θ₁ θ₂ θ₁ + θ₂ θ₁²` is orthogonal to all of `'f`: the form is degenerate. -/
theorem typeA_two_serre (y : FreeAlgebra (RatFunc ℚ) (Fin 2)) :
    lusztigBilinearForm (CartanDatum.typeA 2) y
      (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1 -
        ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
          (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) +
        ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0) = 0 := by
  rw [lusztigBilinearForm_eq_form]
  exact LusztigFormSanity.typeA_two_form_serre y

/-! ### A datum with two root lengths -/

/-- In the datum of type `B₂`, with `d = (1, 2)`, the short generator has
`(θ₁, θ₁) = (1 - q²)⁻¹`. -/
theorem typeB_two_ι_ι_short :
    lusztigBilinearForm CartanDatum.typeB2 (ι (RatFunc ℚ) 0) (ι (RatFunc ℚ) 0) =
      (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ := by
  classical
  have h0 : CartanDatum.typeB2.d 0 = 1 := rfl
  rw [lusztigBilinearForm_ι_ι, if_pos rfl, h0, pow_one]

/-- In the datum of type `B₂`, with `d = (1, 2)`, the long generator has
`(θ₂, θ₂) = (1 - q⁴)⁻¹`. -/
theorem typeB_two_ι_ι_long :
    lusztigBilinearForm CartanDatum.typeB2 (ι (RatFunc ℚ) 1) (ι (RatFunc ℚ) 1) =
      (1 - (RatFunc.X : RatFunc ℚ) ^ 4)⁻¹ := by
  classical
  have h1 : CartanDatum.typeB2.d 1 = 2 := rfl
  rw [lusztigBilinearForm_ι_ι, if_pos rfl, h1, ← pow_mul]

/-- In the datum of type `B₂`, `(θ₁ θ₂, θ₁ θ₂) = (1 - q²)⁻¹ (1 - q⁴)⁻¹`. -/
theorem typeB_two_self :
    lusztigBilinearForm CartanDatum.typeB2 (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1)
        (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1) =
      (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ * (1 - (RatFunc.X : RatFunc ℚ) ^ 4)⁻¹ := by
  have h := LusztigFormSanity.form_ι_mul_ι_self CartanDatum.typeB2 0 1 (by decide)
  have h0 : CartanDatum.typeB2.d 0 = 1 := rfl
  have h1 : CartanDatum.typeB2.d 1 = 2 := rfl
  rw [h0, h1, pow_one, ← pow_mul] at h
  rw [lusztigBilinearForm_eq_form, h]

/-- In the datum of type `B₂`, where `1 · 2 = -2`:
`(θ₁ θ₂, θ₂ θ₁) = q² (1 - q²)⁻¹ (1 - q⁴)⁻¹`. -/
theorem typeB_two_swap :
    lusztigBilinearForm CartanDatum.typeB2 (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1)
        (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) =
      (RatFunc.X : RatFunc ℚ) ^ 2 * (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ *
        (1 - (RatFunc.X : RatFunc ℚ) ^ 4)⁻¹ := by
  have h := LusztigFormSanity.form_ι_mul_ι_swap CartanDatum.typeB2 0 1 (by decide)
  have h0 : CartanDatum.typeB2.d 0 = 1 := rfl
  have h1 : CartanDatum.typeB2.d 1 = 2 := rfl
  have hp : CartanDatum.typeB2.pairing 0 1 = -2 := by decide
  rw [h0, h1, hp, pow_one, ← pow_mul, neg_neg, zpow_ofNat] at h
  rw [lusztigBilinearForm_eq_form, h]

end QuantumGroup.LusztigBilinearFormSanity
