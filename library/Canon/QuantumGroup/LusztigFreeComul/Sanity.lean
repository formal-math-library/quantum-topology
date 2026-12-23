/-
Tests for the comultiplication of the free algebra `'f`.
-/
import Canon.QuantumGroup.LusztigFreeComul
import Canon.Lemmas.QuantumGroup.LusztigForm
import Canon.Lemmas.QuantumGroup.RatFuncInv
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `LusztigFree.comul`

* The defining rules: `r (1) = 1 ⊗ 1`, `r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i`, the recursion for
  `r (θ_i x)`, and the closed value
  `r (θ_i θ_j) = θ_i θ_j ⊗ 1 + θ_i ⊗ θ_j + q^(-i·j) θ_j ⊗ θ_i + 1 ⊗ θ_i θ_j`, where the power is
  `v^(i·j)` in Lusztig's letter `v = q⁻¹`.
* The constant term is a counit on both sides, `r` is coassociative and commutes with the
  twists `τ_i`.
* The components of `r (x)` in `'f_i ⊗ 'f` and in `'f ⊗ 'f_i` are `θ_i ⊗ _i r (x)` and
  `r_i (x) ⊗ θ_i`, which ties `r` to the skew derivations.
* The adjunction with the product for Lusztig's form: `(x, y z) = (r (x), y ⊗ z)` and
  `(x x', y) = (x ⊗ x', r (y))`; with `(1, 1) = 1` and `(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹` these
  rules determine the form.
* The radical of the form is a two-sided ideal that `r` maps into the radical of the form of
  `'f ⊗ 'f`.  A primitive element without constant term that is orthogonal to the generators
  lies in the radical: so do the commutator `θ_i θ_j - θ_j θ_i` for `i · j = 0` and the Serre
  element `(q + q⁻¹) θ_i θ_j θ_i - θ_i² θ_j - θ_j θ_i²` for `i · i = 2`, `i · j = -1`.
* The twisted product of rule (3.1) on `'f ⊗ 'f`, built on the basis of monomials with the
  bilinear extension of the pairing to weights: it is associative with unit `1 ⊗ 1`, `r` is
  multiplicative for it, and `r` is the only unital multiplicative linear map with
  `r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i`.  `r` respects the grading by `ℕ[I]`.
* In type `A₂`: `r (θ₁ θ₂) = θ₁ θ₂ ⊗ 1 + θ₁ ⊗ θ₂ + q θ₂ ⊗ θ₁ + 1 ⊗ θ₁ θ₂`, which is not
  `θ₁ θ₂ ⊗ 1 + θ₁ ⊗ θ₂ + θ₂ ⊗ θ₁ + 1 ⊗ θ₁ θ₂`, the expression without the power of `q`, and `r`
  is not cocommutative; in type `A₁`, `r (θ²) = θ² ⊗ 1 + (1 + q⁻²) θ ⊗ θ + 1 ⊗ θ²` and
  `r (θ³) = θ³ ⊗ 1 + (1 + q⁻² + q⁻⁴) (θ² ⊗ θ + θ ⊗ θ²) + 1 ⊗ θ³`.
-/

namespace QuantumGroup.LusztigFreeComulSanity

open LusztigFree

open FreeAlgebra

open TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-! ### The defining rules -/

/-- On a monomial, `r` is given by the recursion `comulWord`. -/
theorem comul_word (w : List I) : comul C (word w) = comulWord C w := by
  have := (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr_basis (RatFunc ℚ)
    (fun w => comulWord C (FreeMonoid.toList w)) (FreeMonoid.ofList w)
  rw [basisFreeMonoid_eq_word] at this
  exact this

/-- `r (1) = 1 ⊗ 1`. -/
theorem comul_one : comul C 1 = (1 : FreeAlgebra (RatFunc ℚ) I) ⊗ₜ[RatFunc ℚ] 1 := by
  rw [← word_nil, comul_word]; rfl

/-- The recursion of `r` on all elements: `r (θ_i x)` is the sum of the images of `r (x)` under
`x₁ ⊗ x₂ ↦ θ_i x₁ ⊗ x₂` and under `x₁ ⊗ x₂ ↦ τ_i (x₁) ⊗ θ_i x₂`. -/
theorem comul_ι_mul (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    comul C (ι (RatFunc ℚ) i * x) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id
          (comul C x) +
        TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) (comul C x) := by
  induction x using induction_word with
  | hw w => rw [← word_cons, comul_word, comul_word]; rfl
  | hadd x y hx hy =>
    rw [mul_add, map_add, hx, hy, map_add, map_add, map_add]
    abel
  | hsmul a x hx =>
    rw [mul_smul_comm, map_smul, hx, map_smul, map_smul, map_smul, smul_add]

/-- `r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i`: the generators are primitive. -/
theorem comul_ι (i : I) : comul C (ι (RatFunc ℚ) i) =
    ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] 1 + 1 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i := by
  have h := comul_ι_mul C i 1
  rw [mul_one, comul_one] at h
  rw [h]
  simp

/-- `r (θ_i θ_j) = θ_i θ_j ⊗ 1 + θ_i ⊗ θ_j + q^(-i·j) θ_j ⊗ θ_i + 1 ⊗ θ_i θ_j`. -/
theorem comul_ι_mul_ι (i j : I) : comul C (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) =
    (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) ⊗ₜ[RatFunc ℚ] 1 +
      ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) j +
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) •
        (ι (RatFunc ℚ) j ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i) +
      1 ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) := by
  rw [comul_ι_mul, comul_ι]
  simp only [map_add, TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, twist_ι, map_one, mul_one, TensorProduct.smul_tmul']
  abel

/-- The same value in Lusztig's letter `v = q⁻¹`: the coefficient of `θ_j ⊗ θ_i` in `r (θ_i θ_j)` is
`v^(i·j)`, as in his book, where the product on `'f ⊗ 'f` has the factor `v^(|x₂|·|y₁|)`. -/
theorem comul_ι_mul_ι_of_mul_eq_one {v : RatFunc ℚ} (hv : v * RatFunc.X = 1) (i j : I) :
    comul C (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) =
      (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) ⊗ₜ[RatFunc ℚ] 1 +
        ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) j +
        v ^ C.pairing i j • (ι (RatFunc ℚ) j ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i) +
        1 ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) := by
  rw [comul_ι_mul_ι, zpow_neg, ← inv_zpow, eq_inv_of_mul_eq_one_left hv]

/-- `r (θ_i²) = θ_i² ⊗ 1 + (1 + q^(-i·i)) θ_i ⊗ θ_i + 1 ⊗ θ_i²`. -/
theorem comul_ι_sq (i : I) : comul C (ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) =
    (ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) ⊗ₜ[RatFunc ℚ] 1 +
      (1 + (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i)) •
        (ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i) +
      1 ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) := by
  rw [comul_ι_mul_ι, add_smul, one_smul]
  abel

/-- `r (θ_i³) = θ_i³ ⊗ 1 + c θ_i² ⊗ θ_i + c θ_i ⊗ θ_i² + 1 ⊗ θ_i³` with
`c = 1 + q^(-i·i) + q^(-2 i·i)`. -/
theorem comul_ι_cube (i : I) :
    comul C (ι (RatFunc ℚ) i * (ι (RatFunc ℚ) i * ι (RatFunc ℚ) i)) =
      (ι (RatFunc ℚ) i * (ι (RatFunc ℚ) i * ι (RatFunc ℚ) i)) ⊗ₜ[RatFunc ℚ] 1 +
        (1 + (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i) +
            (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i) *
              (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i)) •
          ((ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i) +
        (1 + (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i) +
            (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i) *
              (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i)) •
          (ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) i * ι (RatFunc ℚ) i)) +
        1 ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) i * (ι (RatFunc ℚ) i * ι (RatFunc ℚ) i)) := by
  rw [comul_ι_mul, comul_ι_sq]
  simp only [map_add, map_smul, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
    LinearMap.id_apply, AlgHom.toLinearMap_apply, twist_ι, map_one, mul_one, map_mul,
    smul_mul_smul_comm, ← TensorProduct.smul_tmul', smul_smul, add_smul, one_smul]
  abel

/-- The value of `r` on a monomial of degree three: `r (θ_a θ_b θ_c)` is the sum of
`θ_a θ_b θ_c ⊗ 1`, `θ_a θ_b ⊗ θ_c`, `q^(-b·c) θ_a θ_c ⊗ θ_b`, `q^(-a·b-a·c) θ_b θ_c ⊗ θ_a`,
`θ_a ⊗ θ_b θ_c`, `q^(-a·b) θ_b ⊗ θ_a θ_c`, `q^(-b·c-a·c) θ_c ⊗ θ_a θ_b` and `1 ⊗ θ_a θ_b θ_c`. -/
theorem comul_ι_mul_ι_mul_ι (a b c : I) :
    comul C (ι (RatFunc ℚ) a * ι (RatFunc ℚ) b * ι (RatFunc ℚ) c) =
      (ι (RatFunc ℚ) a * ι (RatFunc ℚ) b * ι (RatFunc ℚ) c) ⊗ₜ[RatFunc ℚ] 1 +
        (ι (RatFunc ℚ) a * ι (RatFunc ℚ) b) ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) c +
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing b c)) •
          ((ι (RatFunc ℚ) a * ι (RatFunc ℚ) c) ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) b) +
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing a b) * (RatFunc.X : RatFunc ℚ) ^ (-C.pairing a c)) •
          ((ι (RatFunc ℚ) b * ι (RatFunc ℚ) c) ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) a) +
        ι (RatFunc ℚ) a ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) b * ι (RatFunc ℚ) c) +
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing a b)) •
          (ι (RatFunc ℚ) b ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) a * ι (RatFunc ℚ) c)) +
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing b c) * (RatFunc.X : RatFunc ℚ) ^ (-C.pairing a c)) •
          (ι (RatFunc ℚ) c ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) a * ι (RatFunc ℚ) b)) +
        1 ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) a * ι (RatFunc ℚ) b * ι (RatFunc ℚ) c) := by
  rw [mul_assoc, comul_ι_mul, comul_ι_mul_ι]
  simp only [map_add, map_smul, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
    LinearMap.id_apply, AlgHom.toLinearMap_apply, twist_ι, map_one, mul_one, map_mul,
    smul_mul_smul_comm, ← TensorProduct.smul_tmul', smul_smul]
  abel

/-- For orthogonal `i` and `j` there is no twist:
`r (θ_i θ_j) = θ_i θ_j ⊗ 1 + θ_i ⊗ θ_j + θ_j ⊗ θ_i + 1 ⊗ θ_i θ_j`. -/
theorem comul_ι_mul_ι_of_pairing_eq_zero (i j : I) (h : C.pairing i j = 0) :
    comul C (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) =
      (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) ⊗ₜ[RatFunc ℚ] 1 +
        ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) j +
        ι (RatFunc ℚ) j ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i +
        1 ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) := by
  rw [comul_ι_mul_ι, h, neg_zero, zpow_zero, one_smul]

/-! ### The counit -/

/-- The constant term is a counit on the left: `(ε ⊗ 1) r (x) = x`. -/
theorem lid_map_algebraMapInv_comul (x : FreeAlgebra (RatFunc ℚ) I) :
    TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
      (TensorProduct.map
        (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
        LinearMap.id (comul C x)) = x := by
  have h1 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map
          (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap LinearMap.id
          (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t)) =
        0 := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [algebraMapInv_ι_mul]
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  have h2 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map
          (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap LinearMap.id
          (TensorProduct.map (twist C i).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t)) =
        ι (RatFunc ℚ) i * TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
          (TensorProduct.map
            (FreeAlgebra.algebraMapInv :
              FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap LinearMap.id t) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [algebraMapInv_twist]
    | add a b ha hb => simp only [map_add, ha, hb, mul_add]
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil, comul_one]
    | cons i w ih => rw [word_cons, comul_ι_mul, map_add, map_add, h1, h2, ih, zero_add]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]

/-- The constant term is a counit on the right: `(1 ⊗ ε) r (x) = x`. -/
theorem rid_map_algebraMapInv_comul (x : FreeAlgebra (RatFunc ℚ) I) :
    TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
      (TensorProduct.map LinearMap.id
        (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
        (comul C x)) = x := by
  have h1 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map LinearMap.id
          (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
          (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t)) =
        ι (RatFunc ℚ) i * TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
          (TensorProduct.map LinearMap.id
            (FreeAlgebra.algebraMapInv :
              FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap t) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp
    | add a b ha hb => simp only [map_add, ha, hb, mul_add]
  have h2 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map LinearMap.id
          (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
          (TensorProduct.map (twist C i).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t)) = 0 := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [algebraMapInv_ι_mul]
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil, comul_one]
    | cons i w ih => rw [word_cons, comul_ι_mul, map_add, map_add, h1, h2, ih, add_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]

/-! ### The skew derivations -/

/-- The pairing of a Cartan datum is symmetric. -/
theorem pairing_comm (i j : I) : C.pairing i j = C.pairing j i := by
  unfold CartanDatum.pairing; exact C.symm i j

open Classical in
/-- `_j r (θ_i) = δ_ij`. -/
theorem der_ι (i j : I) : der C j (ι (RatFunc ℚ) i) = if i = j then 1 else 0 := by
  have h := der_ι_mul C j i 1
  rw [mul_one, der_one, mul_zero, smul_zero, add_zero] at h
  exact h

open Classical in
/-- `(θ_i, θ_j x) = δ_ij (1 - q_i²)⁻¹ ε (x)`. -/
theorem form_ι_ι_mul (i j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    form C (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j * x) =
      if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * FreeAlgebra.algebraMapInv x
      else 0 := by
  rw [form_apply_ι_mul, der_ι]
  split_ifs with h
  · subst h; rw [form_one]
  · rw [map_zero, LinearMap.zero_apply, mul_zero]

/-- The component of `r (x)` in `'f_i ⊗ 'f` is `θ_i ⊗ _i r (x)`: contracting the first factor of
`r (x)` against `θ_i` by the form gives `(θ_i, θ_i) _i r (x)`. -/
theorem lid_map_form_comul (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
      (TensorProduct.map (form C (ι (RatFunc ℚ) i)) LinearMap.id (comul C x)) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ • der C i x := by
  classical
  have h1 : ∀ (j : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (form C (ι (RatFunc ℚ) i)) LinearMap.id
          (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) j)) LinearMap.id t)) =
        if j = i then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ •
          TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
            (TensorProduct.map
              (FreeAlgebra.algebraMapInv :
                FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap LinearMap.id t)
        else 0 := by
    intro j t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
        TensorProduct.lid_tmul, form_ι_ι_mul, AlgHom.toLinearMap_apply]
      by_cases h : j = i
      · subst h; simp [mul_smul]
      · have h' : ¬ i = j := fun e => h e.symm
        simp [h, h']
    | add a b ha hb =>
      simp only [map_add, ha, hb]
      split_ifs <;> simp
  have h2 : ∀ (j : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (form C (ι (RatFunc ℚ) i)) LinearMap.id
          (TensorProduct.map (twist C j).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) j)) t)) =
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (ι (RatFunc ℚ) j *
          TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
            (TensorProduct.map (form C (ι (RatFunc ℚ) i)) LinearMap.id t)) := by
    intro j t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
        TensorProduct.lid_tmul, AlgHom.toLinearMap_apply]
      rw [← form_twist, twist_ι, map_smul, LinearMap.smul_apply, pairing_comm C j i, smul_eq_mul,
        mul_smul, mul_smul_comm]
    | add a b ha hb => simp only [map_add, ha, hb, mul_add, smul_add]
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil, comul_one, form_apply_one, FreeAlgebra.algebraMapInv]
    | cons j w ih =>
      rw [word_cons, comul_ι_mul, map_add, map_add, h1, h2, ih, lid_map_algebraMapInv_comul,
        der_ι_mul, smul_add, mul_smul_comm, smul_comm]
      split_ifs <;> simp
  | hadd a b ha hb => simp only [map_add, ha, hb, smul_add]
  | hsmul c a ha => simp only [map_smul, ha, smul_comm c]

/-- The component of `r (x)` in `'f ⊗ 'f_i` is `r_i (x) ⊗ θ_i`: contracting the second factor
of `r (x)` against `θ_i` by the form gives `(θ_i, θ_i) r_i (x)`. -/
theorem rid_map_form_comul (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
      (TensorProduct.map LinearMap.id (form C (ι (RatFunc ℚ) i)) (comul C x)) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ • derRight C i x := by
  classical
  have h1 : ∀ (j : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map LinearMap.id (form C (ι (RatFunc ℚ) i))
          (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) j)) LinearMap.id t)) =
        ι (RatFunc ℚ) j * TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
          (TensorProduct.map LinearMap.id (form C (ι (RatFunc ℚ) i)) t) := by
    intro j t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp
    | add a b ha hb => simp only [map_add, ha, hb, mul_add]
  have h2 : ∀ (j : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map LinearMap.id (form C (ι (RatFunc ℚ) i))
          (TensorProduct.map (twist C j).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) j)) t)) =
        if j = i then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ •
          twist C i (TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
            (TensorProduct.map LinearMap.id
              (FreeAlgebra.algebraMapInv :
                FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap t))
        else 0 := by
    intro j t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
        TensorProduct.rid_tmul, form_ι_ι_mul, AlgHom.toLinearMap_apply]
      by_cases h : j = i
      · subst h; simp [mul_smul]
      · have h' : ¬ i = j := fun e => h e.symm
        simp [h, h']
    | add a b ha hb =>
      simp only [map_add, ha, hb]
      split_ifs <;> simp
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil, comul_one, form_apply_one, FreeAlgebra.algebraMapInv]
    | cons j w ih =>
      rw [word_cons, comul_ι_mul, map_add, map_add, h1, h2, ih, rid_map_algebraMapInv_comul,
        derRight_ι_mul, smul_add, mul_smul_comm]
      split_ifs <;> simp [add_comm]
  | hadd a b ha hb => simp only [map_add, ha, hb, smul_add]
  | hsmul c a ha => simp only [map_smul, ha, smul_comm c]

/-! ### The adjunction with the product -/

/-- The adjunction of `r` with the product for Lusztig's form: `(x, y z) = (r (x), y ⊗ z)`,
where the pairing of `x₁ ⊗ x₂` with `y ⊗ z` is `(x₁, y) (x₂, z)`. -/
theorem form_mul_eq_comul (x y z : FreeAlgebra (RatFunc ℚ) I) :
    form C x (y * z) = LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (form C y) (form C z) (comul C x)) := by
  have h1 : ∀ (i : I) (y z : FreeAlgebra (RatFunc ℚ) I)
      (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ) (TensorProduct.map (form C y) (form C z)
        (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t)) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
        (TensorProduct.map (form C (der C i y)) (form C z) t) := by
    intro i y z t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
        LinearMap.mul'_apply, form_apply_ι_mul, mul_assoc]
    | add a b ha hb => simp only [map_add, ha, hb, mul_add]
  have h2 : ∀ (i : I) (y z : FreeAlgebra (RatFunc ℚ) I)
      (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ) (TensorProduct.map (form C y) (form C z)
        (TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t)) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
        (TensorProduct.map (form C (twist C i y)) (form C (der C i z)) t) := by
    intro i y z t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply,
        LinearMap.mul'_apply, form_apply_ι_mul, AlgHom.toLinearMap_apply, form_twist]
      ring
    | add a b ha hb => simp only [map_add, ha, hb, mul_add]
  induction x using induction_word generalizing y z with
  | hw w =>
    induction w generalizing y z with
    | nil => simp [word_nil, comul_one, form_apply_one]
    | cons i w ih =>
      rw [word_cons, comul_ι_mul, map_add, map_add, h1, h2, ← ih, ← ih, form_ι_mul, der_mul,
        map_add, mul_add]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The adjunction in the other variable: `(x x', y) = (x ⊗ x', r (y))`. -/
theorem form_mul_eq_comul' (x x' y : FreeAlgebra (RatFunc ℚ) I) :
    form C (x * x') y = LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (form C x) (form C x') (comul C y)) := by
  rw [form_symm, form_mul_eq_comul]

/-! ### The form is determined by `r` -/

/-- `(1, 1) = 1`. -/
theorem form_one_one : form C (1 : FreeAlgebra (RatFunc ℚ) I) 1 = 1 := by
  rw [form_one, map_one]

open Classical in
/-- `(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹`. -/
theorem form_ι_ι (i j : I) : form C (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) =
    if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ else 0 := by
  have h := form_ι_ι_mul C i j 1
  rw [mul_one, map_one, mul_one] at h
  exact h

open Classical in
/-- Lusztig's form is the only bilinear form on `'f` with `(1, 1) = 1`,
`(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹`, `(x, y y') = (r (x), y ⊗ y')` and
`(x x', y) = (x ⊗ x', r (y))`, where the pairing of `x₁ ⊗ x₂` with `y ⊗ y'` is
`(x₁, y) (x₂, y')`. -/
theorem form_unique
    (B : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      RatFunc ℚ)
    (h11 : B 1 1 = 1)
    (hθ : ∀ i j, B (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) =
      if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ else 0)
    (hr : ∀ x y y', B x (y * y') = LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (B.flip y) (B.flip y') (comul C x)))
    (hl : ∀ x x' y, B (x * x') y = LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (B x) (B x') (comul C y))) : B = form C := by
  -- `(1, θ_j) = 0` and `(θ_i, 1) = 0`
  have h1θ : ∀ j, B 1 (ι (RatFunc ℚ) j) = 0 := by
    intro j
    have h := hl 1 1 (ι (RatFunc ℚ) j)
    rw [mul_one, comul_ι, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, h11, mul_one, one_mul] at h
    exact left_eq_add.mp h
  have hθ1 : ∀ i, B (ι (RatFunc ℚ) i) 1 = 0 := by
    intro i
    have h := hr (ι (RatFunc ℚ) i) 1 1
    rw [mul_one, comul_ι, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, LinearMap.flip_apply, LinearMap.flip_apply,
      h11, mul_one, one_mul] at h
    exact left_eq_add.mp h
  -- `(1, y)` is the constant term of `y`
  have h1 : ∀ y, B 1 y = form C 1 y := by
    intro y
    induction y using induction_word with
    | hw w =>
      induction w with
      | nil => rw [word_nil, h11, form_one_one]
      | cons j w _ =>
        rw [word_cons, hr, comul_one, TensorProduct.map_tmul, LinearMap.mul'_apply,
          LinearMap.flip_apply, h1θ, zero_mul, form_one, algebraMapInv_ι_mul]
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul c a ha => simp only [map_smul, ha]
  -- `(θ_i, y)`
  have h2 : ∀ i y, B (ι (RatFunc ℚ) i) y = form C (ι (RatFunc ℚ) i) y := by
    intro i y
    induction y using induction_word with
    | hw w =>
      induction w with
      | nil =>
        rw [word_nil, hθ1, form_apply_one]
        simp [FreeAlgebra.algebraMapInv]
      | cons j w _ =>
        rw [word_cons, hr, comul_ι, map_add, map_add, TensorProduct.map_tmul,
          TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply,
          LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.flip_apply,
          LinearMap.flip_apply, h1θ, zero_mul, add_zero, hθ, h1, form_one, form_ι_ι_mul]
        split_ifs <;> simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul c a ha => simp only [map_smul, ha]
  refine linearMap_ext_word fun w => ?_
  induction w with
  | nil => exact LinearMap.ext fun y => by rw [word_nil, h1]
  | cons i w ih =>
    refine LinearMap.ext fun y => ?_
    have hi : B (ι (RatFunc ℚ) i) = form C (ι (RatFunc ℚ) i) := LinearMap.ext (h2 i)
    rw [word_cons, hl, hi, ih, ← form_mul_eq_comul']

/-! ### The radical of the form -/

/-- For orthogonal `i` and `j` the commutator `θ_i θ_j - θ_j θ_i` is primitive:
`r (θ_i θ_j - θ_j θ_i) = (θ_i θ_j - θ_j θ_i) ⊗ 1 + 1 ⊗ (θ_i θ_j - θ_j θ_i)`. -/
theorem comul_commutator_of_pairing_eq_zero (i j : I) (h : C.pairing i j = 0) :
    comul C (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j - ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) =
      (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j - ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) ⊗ₜ[RatFunc ℚ] 1 +
        1 ⊗ₜ[RatFunc ℚ]
          (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j - ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) := by
  have h' : C.pairing j i = 0 := by rw [← pairing_comm C i j, h]
  rw [map_sub, comul_ι_mul_ι_of_pairing_eq_zero C i j h,
    comul_ι_mul_ι_of_pairing_eq_zero C j i h', TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- `r` maps the radical of the form into the radical of the form of `'f ⊗ 'f`: if `x` is
orthogonal to everything, then `(r (x), y ⊗ z) = 0` for all `y` and `z`.  This is why `r`
descends to the quotient of `'f` by the radical. -/
theorem mul'_map_form_comul_eq_zero {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : ∀ y, form C x y = 0) (y z : FreeAlgebra (RatFunc ℚ) I) :
    LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (form C y) (form C z) (comul C x)) = 0 := by
  rw [← form_mul_eq_comul, hx]

/-- The radical of the form is a left ideal, by the adjunction with `r`. -/
theorem form_mul_eq_zero_of_right {x : FreeAlgebra (RatFunc ℚ) I} (hx : ∀ y, form C x y = 0)
    (a y : FreeAlgebra (RatFunc ℚ) I) : form C (a * x) y = 0 := by
  have h0 : form C x = 0 := LinearMap.ext hx
  rw [form_mul_eq_comul', h0, TensorProduct.map_zero_right, LinearMap.zero_apply, map_zero]

/-- The radical of the form is a right ideal, by the adjunction with `r`. -/
theorem form_mul_eq_zero_of_left {x : FreeAlgebra (RatFunc ℚ) I} (hx : ∀ y, form C x y = 0)
    (a y : FreeAlgebra (RatFunc ℚ) I) : form C (x * a) y = 0 := by
  have h0 : form C x = 0 := LinearMap.ext hx
  rw [form_mul_eq_comul', h0, TensorProduct.map_zero_left, LinearMap.zero_apply, map_zero]

/-- A primitive element with zero constant term that is orthogonal to the generators lies in
the radical of the form: if `r (x) = x ⊗ 1 + 1 ⊗ x`, then `(x, θ_j y) = (x, θ_j) ε (y)`. -/
theorem form_eq_zero_of_primitive {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : comul C x = x ⊗ₜ[RatFunc ℚ] 1 + 1 ⊗ₜ[RatFunc ℚ] x)
    (h0 : FreeAlgebra.algebraMapInv x = 0) (hθ : ∀ j, form C x (ι (RatFunc ℚ) j) = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) : form C x y = 0 := by
  induction y using induction_word with
  | hw w =>
    cases w with
    | nil => rw [word_nil, form_apply_one, h0]
    | cons j w =>
      rw [word_cons, form_mul_eq_comul, hx, map_add, map_add, TensorProduct.map_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply,
        form_symm C _ x, hθ, zero_mul, form_apply_one (C := C) (ι (RatFunc ℚ) j), zero_add]
      simp [FreeAlgebra.algebraMapInv]
  | hadd a b ha hb => rw [map_add, ha, hb, add_zero]
  | hsmul c a ha => rw [map_smul, ha, smul_zero]

/-- For orthogonal `i` and `j` the commutator `θ_i θ_j - θ_j θ_i` lies in the radical of the
form, because it is primitive. -/
theorem form_commutator_eq_zero (i j : I) (h : C.pairing i j = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) :
    form C (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j - ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) y = 0 := by
  classical
  refine form_eq_zero_of_primitive C (comul_commutator_of_pairing_eq_zero C i j h) ?_ ?_ y
  · simp [FreeAlgebra.algebraMapInv]
  · intro k
    rw [map_sub, LinearMap.sub_apply, form_ι_mul, form_ι_mul, der_ι, der_ι]
    split_ifs <;> simp [form_apply_one, FreeAlgebra.algebraMapInv]

/-- For `i · i = 2` and `i · j = -1` the Serre element
`(q + q⁻¹) θ_i θ_j θ_i - θ_i² θ_j - θ_j θ_i²` is primitive. -/
theorem comul_serre (i j : I) (hi : C.pairing i i = 2) (hij : C.pairing i j = -1) :
    comul C (((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
        (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) -
        ι (RatFunc ℚ) i * ι (RatFunc ℚ) i * ι (RatFunc ℚ) j -
        ι (RatFunc ℚ) j * ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) =
      (((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
        (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) -
        ι (RatFunc ℚ) i * ι (RatFunc ℚ) i * ι (RatFunc ℚ) j -
        ι (RatFunc ℚ) j * ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) ⊗ₜ[RatFunc ℚ] 1 +
      1 ⊗ₜ[RatFunc ℚ] (((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
        (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) -
        ι (RatFunc ℚ) i * ι (RatFunc ℚ) i * ι (RatFunc ℚ) j -
        ι (RatFunc ℚ) j * ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) := by
  have hji : C.pairing j i = -1 := by rw [pairing_comm, hij]
  have e1 : (RatFunc.X : RatFunc ℚ) ^ (-(-1 : ℤ)) = RatFunc.X := by simp
  have e2 : (RatFunc.X : RatFunc ℚ) ^ (-(2 : ℤ)) = RatFunc.X⁻¹ * RatFunc.X⁻¹ := by
    rw [zpow_neg, zpow_ofNat, sq, mul_inv]
  have hX : (RatFunc.X : RatFunc ℚ) * RatFunc.X⁻¹ = 1 := mul_inv_cancel₀ RatFunc.X_ne_zero
  rw [map_sub, map_sub, map_smul, comul_ι_mul_ι_mul_ι, comul_ι_mul_ι_mul_ι, comul_ι_mul_ι_mul_ι,
    hi, hij, hji, e1, e2]
  generalize (RatFunc.X : RatFunc ℚ)⁻¹ = p at hX ⊢
  generalize (RatFunc.X : RatFunc ℚ) = q at hX ⊢
  simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]
  let _ : Algebra ℕ (RatFunc ℚ) := Semiring.toNatAlgebra
  let _ : Algebra ℤ (RatFunc ℚ) := Ring.toIntAlgebra _
  linear_combination (norm := module)
    hX • ((ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) j) -
      (p * hX) • ((ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i) +
      ((q * p + 1 + p * p) * hX) •
        ((ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i) -
      (p * hX) • (ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) j * ι (RatFunc ℚ) i)) +
      hX • (ι (RatFunc ℚ) j ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) i * ι (RatFunc ℚ) i)) +
      ((q * p + 1 + p * p) * hX) •
        (ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j))

/-- For `i · i = 2` and `i · j = -1` the Serre element
`(q + q⁻¹) θ_i θ_j θ_i - θ_i² θ_j - θ_j θ_i²` lies in the radical of the form, because it is
primitive. -/
theorem form_serre_eq_zero (i j : I) (hi : C.pairing i i = 2) (hij : C.pairing i j = -1)
    (y : FreeAlgebra (RatFunc ℚ) I) :
    form C (((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
        (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) -
        ι (RatFunc ℚ) i * ι (RatFunc ℚ) i * ι (RatFunc ℚ) j -
        ι (RatFunc ℚ) j * ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) y = 0 := by
  classical
  refine form_eq_zero_of_primitive C (comul_serre C i j hi hij) ?_ ?_ y
  · simp [FreeAlgebra.algebraMapInv]
  · intro k
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, mul_assoc,
      form_ι_mul, der_ι]
    split_ifs <;> simp

/-! ### The twisted product and multiplicativity -/

/-- The pairing `|u| · |v|` of the weights of two words: the sum of `a · b` over the letters `a`
of `u` and `b` of `v`. -/
def pairingWord (u v : List I) : ℤ :=
  (u.map fun a => (v.map fun b => C.pairing a b).sum).sum

/-- On words of one letter, the pairing of weights is the pairing of the Cartan datum. -/
theorem pairingWord_singleton (i j : I) : pairingWord C [i] [j] = C.pairing i j := by
  simp [pairingWord]

/-- The pairing of weights is additive in the first word. -/
theorem pairingWord_append_left (u u' v : List I) :
    pairingWord C (u ++ u') v = pairingWord C u v + pairingWord C u' v := by
  simp [pairingWord]

/-- The pairing of weights is additive in the second word. -/
theorem pairingWord_append_right (u v v' : List I) :
    pairingWord C u (v ++ v') = pairingWord C u v + pairingWord C u v' := by
  induction u with
  | nil => simp [pairingWord]
  | cons a u ih =>
    simp only [pairingWord, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢
    rw [ih]
    ring

/-- The pairing of weights with the empty word vanishes. -/
theorem pairingWord_nil_left (v : List I) : pairingWord C [] v = 0 := by
  simp [pairingWord]

/-- The pairing of weights with the empty word vanishes. -/
theorem pairingWord_nil_right (u : List I) : pairingWord C u [] = 0 := by
  simp [pairingWord]

/-- The weight of `j :: w` is `j + |w|`. -/
theorem weight_cons (j : I) (w : List I) : weight (j :: w) = Finsupp.single j 1 + weight w := by
  simp [weight]

/-- The pairing of words is the bilinear extension of the pairing of the Cartan datum to
`ℕ[I]`, evaluated at the weights: `|u| · |v| = ∑ a b, |u|_a |v|_b (a · b)`. -/
theorem pairingWord_eq_sum_weight (u v : List I) :
    pairingWord C u v = (weight u).sum fun a m => (weight v).sum fun b n =>
      (m : ℤ) * (n : ℤ) * C.pairing a b := by
  have hv : ∀ (a : I) (v : List I), pairingWord C [a] v =
      (weight v).sum fun b n => (n : ℤ) * C.pairing a b := by
    intro a v
    induction v with
    | nil => simp [pairingWord, weight]
    | cons b v ih =>
      have h : pairingWord C [a] (b :: v) = C.pairing a b + pairingWord C [a] v := by
        simp [pairingWord]
      rw [h, ih, weight_cons, Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
        Finsupp.sum_single_index (by simp)]
      simp
  induction u with
  | nil => simp [pairingWord, weight]
  | cons a u ih =>
    have h : pairingWord C (a :: u) v = pairingWord C [a] v + pairingWord C u v := by
      simp [pairingWord]
    rw [h, ih, hv, weight_cons, Finsupp.sum_add_index' (by simp)
      (by intros; simp only [Finsupp.sum, ← Finset.sum_add_distrib]; congr 1; ext; push_cast; ring),
      Finsupp.sum_single_index (by simp)]
    simp

/-- The pairing of words depends only on their weights. -/
theorem pairingWord_congr {u u' v v' : List I} (hu : weight u = weight u')
    (hv : weight v = weight v') : pairingWord C u v = pairingWord C u' v' := by
  rw [pairingWord_eq_sum_weight, pairingWord_eq_sum_weight, hu, hv]

/-- `τ_i` multiplies the monomial of a word `w` by `q^(-i·|w|)`. -/
theorem twist_word (i : I) (w : List I) :
    twist C i (word w) = ((RatFunc.X : RatFunc ℚ) ^ (-pairingWord C [i] w)) • word w := by
  induction w with
  | nil => simp [word_nil, pairingWord_nil_right]
  | cons j w ih =>
    have h : pairingWord C [i] (j :: w) = C.pairing i j + pairingWord C [i] w := by
      simp [pairingWord]
    rw [word_cons, map_mul, twist_ι, ih, smul_mul_smul_comm, h, neg_add,
      zpow_add₀ RatFunc.X_ne_zero]

/-- The twisted product of rule (3.1) on `'f ⊗ 'f`: the bilinear map given on monomials by
`(θ_u₁ ⊗ θ_u₂) (θ_v₁ ⊗ θ_v₂) = q^(-|u₂|·|v₁|) θ_u₁ θ_v₁ ⊗ θ_u₂ θ_v₂`. -/
noncomputable def twistedMul :
    FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
        FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I :=
  ((FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).tensorProduct
    (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I)).constr (RatFunc ℚ) fun p =>
      ((FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).tensorProduct
        (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I)).constr (RatFunc ℚ) fun p' =>
          ((RatFunc.X : RatFunc ℚ) ^
              (-pairingWord C (FreeMonoid.toList p.2) (FreeMonoid.toList p'.1))) •
            ((word (FreeMonoid.toList p.1) * word (FreeMonoid.toList p'.1)) ⊗ₜ[RatFunc ℚ]
              (word (FreeMonoid.toList p.2) * word (FreeMonoid.toList p'.2)))

/-- Rule (3.1) on monomials:
`(θ_u₁ ⊗ θ_u₂) (θ_v₁ ⊗ θ_v₂) = q^(-|u₂|·|v₁|) θ_u₁ θ_v₁ ⊗ θ_u₂ θ_v₂`. -/
theorem twistedMul_word (u₁ u₂ v₁ v₂ : List I) :
    twistedMul C (word u₁ ⊗ₜ[RatFunc ℚ] word u₂) (word v₁ ⊗ₜ[RatFunc ℚ] word v₂) =
      ((RatFunc.X : RatFunc ℚ) ^ (-pairingWord C u₂ v₁)) •
        ((word u₁ * word v₁) ⊗ₜ[RatFunc ℚ] (word u₂ * word v₂)) := by
  have h : ∀ u v : List I, word u ⊗ₜ[RatFunc ℚ] word v =
      ((FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).tensorProduct
        (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I)) (FreeMonoid.ofList u, FreeMonoid.ofList v) := by
    intro u v
    rw [Module.Basis.tensorProduct_apply, basisFreeMonoid_eq_word, basisFreeMonoid_eq_word]
    rfl
  rw [h u₁ u₂, h v₁ v₂]
  unfold twistedMul
  rw [Module.Basis.constr_basis, Module.Basis.constr_basis]
  rfl

/-- Induction principle: a property of tensors in `'f ⊗ 'f` that holds for tensors of monomials
and is stable under sums and scalar multiples holds everywhere. -/
theorem tensor_induction_word
    {P : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I → Prop}
    (hw : ∀ u v : List I, P (word u ⊗ₜ[RatFunc ℚ] word v))
    (hadd : ∀ s t, P s → P t → P (s + t)) (hsmul : ∀ (a : RatFunc ℚ) s, P s → P (a • s))
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) : P t := by
  induction t using TensorProduct.induction_on with
  | zero => simpa using hsmul 0 _ (hw [] [])
  | tmul x y =>
    induction x using induction_word with
    | hw u =>
      induction y using induction_word with
      | hw v => exact hw u v
      | hadd y y' hy hy' => rw [TensorProduct.tmul_add]; exact hadd _ _ hy hy'
      | hsmul a y hy => rw [TensorProduct.tmul_smul]; exact hsmul a _ hy
    | hadd x x' hx hx' => rw [TensorProduct.add_tmul]; exact hadd _ _ hx hx'
    | hsmul a x hx => rw [← TensorProduct.smul_tmul']; exact hsmul a _ hx
  | add s t hs ht => exact hadd s t hs ht

/-- `1 ⊗ 1` is a left unit for the twisted product. -/
theorem twistedMul_one_left
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    twistedMul C ((1 : FreeAlgebra (RatFunc ℚ) I) ⊗ₜ[RatFunc ℚ] 1) t = t := by
  induction t using tensor_induction_word with
  | hw u v =>
    have h := twistedMul_word C [] [] u v
    rw [word_nil, pairingWord_nil_left, neg_zero, zpow_zero, one_smul, one_mul, one_mul] at h
    exact h
  | hadd s t hs ht => rw [map_add, hs, ht]
  | hsmul a s hs => rw [map_smul, hs]

/-- `1 ⊗ 1` is a right unit for the twisted product. -/
theorem twistedMul_one_right
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    twistedMul C t ((1 : FreeAlgebra (RatFunc ℚ) I) ⊗ₜ[RatFunc ℚ] 1) = t := by
  induction t using tensor_induction_word with
  | hw u v =>
    have h := twistedMul_word C u v [] []
    rw [word_nil, pairingWord_nil_right, neg_zero, zpow_zero, one_smul, mul_one, mul_one] at h
    exact h
  | hadd s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht]
  | hsmul a s hs => rw [map_smul, LinearMap.smul_apply, hs]

/-- The twisted product is associative. -/
theorem twistedMul_assoc
    (s t u : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    twistedMul C (twistedMul C s t) u = twistedMul C s (twistedMul C t u) := by
  induction s using tensor_induction_word with
  | hw a₁ a₂ =>
    induction t using tensor_induction_word with
    | hw b₁ b₂ =>
      induction u using tensor_induction_word with
      | hw c₁ c₂ =>
        rw [twistedMul_word, twistedMul_word, map_smul, LinearMap.smul_apply, map_smul,
          ← word_append, ← word_append, ← word_append, ← word_append, twistedMul_word,
          twistedMul_word, smul_smul, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero,
          ← zpow_add₀ RatFunc.X_ne_zero, pairingWord_append_left, pairingWord_append_right,
          word_append, word_append, word_append, word_append, mul_assoc, mul_assoc]
        congr 2
        ring
      | hadd u u' hu hu' => simp only [map_add, hu, hu']
      | hsmul a u hu => simp only [map_smul, hu]
    | hadd t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
    | hsmul a t ht => simp only [map_smul, LinearMap.smul_apply, ht]
  | hadd s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | hsmul a s hs => simp only [map_smul, LinearMap.smul_apply, hs]

/-- Left multiplication by `θ_i ⊗ 1` for the twisted product is `x₁ ⊗ x₂ ↦ θ_i x₁ ⊗ x₂`. -/
theorem twistedMul_ι_tmul_one (i : I)
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    twistedMul C (ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] 1) t =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t := by
  induction t using tensor_induction_word with
  | hw u v =>
    have h := twistedMul_word C [i] [] u v
    rw [word_nil, pairingWord_nil_left, neg_zero, zpow_zero, one_smul, one_mul, word_cons,
      word_nil, mul_one] at h
    rw [h, TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply]
  | hadd s t hs ht => rw [map_add, hs, ht, map_add]
  | hsmul a s hs => rw [map_smul, hs, map_smul]

/-- Left multiplication by `1 ⊗ θ_i` for the twisted product is
`x₁ ⊗ x₂ ↦ τ_i (x₁) ⊗ θ_i x₂`. -/
theorem twistedMul_one_tmul_ι (i : I)
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    twistedMul C (1 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i) t =
      TensorProduct.map (twist C i).toLinearMap
        (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t := by
  induction t using tensor_induction_word with
  | hw u v =>
    have h := twistedMul_word C [] [i] u v
    rw [word_nil, one_mul, word_cons, word_nil, mul_one] at h
    rw [h, TensorProduct.map_tmul, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
      twist_word, TensorProduct.smul_tmul']
  | hadd s t hs ht => rw [map_add, hs, ht, map_add]
  | hsmul a s hs => rw [map_smul, hs, map_smul]

/-- The defining rule of `r` in the words of the source:
`r (θ_i x) = (θ_i ⊗ 1 + 1 ⊗ θ_i) r (x)` for the twisted product. -/
theorem comul_ι_mul_eq_twistedMul (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    comul C (ι (RatFunc ℚ) i * x) =
      twistedMul C (ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] 1 + 1 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i)
        (comul C x) := by
  rw [map_add, LinearMap.add_apply, twistedMul_ι_tmul_one, twistedMul_one_tmul_ι, comul_ι_mul]

/-- `r` is multiplicative for the twisted product: `r (x y) = r (x) r (y)`. -/
theorem comul_mul (x y : FreeAlgebra (RatFunc ℚ) I) :
    comul C (x * y) = twistedMul C (comul C x) (comul C y) := by
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => rw [word_nil, one_mul, comul_one, twistedMul_one_left]
    | cons i w ih =>
      rw [word_cons, mul_assoc, comul_ι_mul_eq_twistedMul, ih, comul_ι_mul_eq_twistedMul,
        twistedMul_assoc]
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb, LinearMap.add_apply]
  | hsmul c a ha => simp only [smul_mul_assoc, map_smul, ha, LinearMap.smul_apply]

/-- `r` is the only linear map that is unital and multiplicative for the twisted product and
sends `θ_i` to `θ_i ⊗ 1 + 1 ⊗ θ_i`. -/
theorem comul_unique
    (r' : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
    (h1 : r' 1 = (1 : FreeAlgebra (RatFunc ℚ) I) ⊗ₜ[RatFunc ℚ] 1)
    (hι : ∀ i, r' (ι (RatFunc ℚ) i) =
      ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] 1 + 1 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i)
    (hmul : ∀ x y, r' (x * y) = twistedMul C (r' x) (r' y)) : r' = comul C := by
  refine linearMap_ext_word fun w => ?_
  induction w with
  | nil => rw [word_nil, h1, comul_one]
  | cons i w ih => rw [word_cons, hmul, hι, ih, comul_ι_mul_eq_twistedMul]

/-! ### The grading -/

/-- `r` respects the grading by `ℕ[I]`: the image of a monomial of weight `ν` is a combination
of tensors `θ_u ⊗ θ_v` of monomials with `|u| + |v| = ν`. -/
theorem comul_word_mem_span (w : List I) :
    comul C (word w) ∈ Submodule.span (RatFunc ℚ)
      {t | ∃ u v : List I, weight u + weight v = weight w ∧
        t = word u ⊗ₜ[RatFunc ℚ] word v} := by
  induction w with
  | nil =>
    refine Submodule.subset_span ⟨[], [], by simp [weight], ?_⟩
    rw [word_nil, comul_one]
  | cons i w ih =>
    rw [word_cons, comul_ι_mul]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_induction (p := fun t _ =>
        TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t ∈
          Submodule.span (RatFunc ℚ) {t | ∃ u v : List I, weight u + weight v = weight (i :: w) ∧
            t = word u ⊗ₜ[RatFunc ℚ] word v}) ?_ ?_ ?_ ?_ ih
      · rintro _ ⟨u, v, huv, rfl⟩
        refine Submodule.subset_span ⟨i :: u, v, ?_, ?_⟩
        · rw [weight_cons, weight_cons, add_assoc, huv]
        · rw [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply, word_cons]
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro s t _ _ hs ht; rw [map_add]; exact Submodule.add_mem _ hs ht
      · intro a s _ hs; rw [map_smul]; exact Submodule.smul_mem _ a hs
    · refine Submodule.span_induction (p := fun t _ =>
        TensorProduct.map (twist C i).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t ∈
          Submodule.span (RatFunc ℚ) {t | ∃ u v : List I, weight u + weight v = weight (i :: w) ∧
            t = word u ⊗ₜ[RatFunc ℚ] word v}) ?_ ?_ ?_ ?_ ih
      · rintro _ ⟨u, v, huv, rfl⟩
        rw [TensorProduct.map_tmul, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, twist_word,
          ← TensorProduct.smul_tmul', ← word_cons]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, i :: v, ?_, rfl⟩)
        rw [weight_cons, weight_cons, add_left_comm, huv]
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro s t _ _ hs ht; rw [map_add]; exact Submodule.add_mem _ hs ht
      · intro a s _ hs; rw [map_smul]; exact Submodule.smul_mem _ a hs

/-! ### Coassociativity -/

/-- The twists commute. -/
theorem twist_twist_comm (i j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    twist C i (twist C j x) = twist C j (twist C i x) := by
  have h : (twist C i).comp (twist C j) = (twist C j).comp (twist C i) := by
    ext k
    simp [twist_ι, smul_smul, mul_comm]
  exact congrArg (fun f => f x) h

/-- `r` commutes with the twists: `r (τ_i x) = (τ_i ⊗ τ_i) r (x)`. -/
theorem comul_twist (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    comul C (twist C i x) =
      TensorProduct.map (twist C i).toLinearMap (twist C i).toLinearMap (comul C x) := by
  have h1 : ∀ (j : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.map (twist C i).toLinearMap (twist C i).toLinearMap
        (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) j)) LinearMap.id t) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) •
        TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) j)) LinearMap.id
          (TensorProduct.map (twist C i).toLinearMap (twist C i).toLinearMap t) := by
    intro j t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [twist_ι, TensorProduct.smul_tmul']
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  have h2 : ∀ (j : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.map (twist C i).toLinearMap (twist C i).toLinearMap
        (TensorProduct.map (twist C j).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) j)) t) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) •
        TensorProduct.map (twist C j).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) j))
          (TensorProduct.map (twist C i).toLinearMap (twist C i).toLinearMap t) := by
    intro j t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [twist_ι, twist_twist_comm C i j, TensorProduct.tmul_smul]
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil, comul_one]
    | cons j w ih =>
      rw [word_cons, map_mul, twist_ι, smul_mul_assoc, map_smul, comul_ι_mul, ih, comul_ι_mul,
        map_add, h1, h2, smul_add]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]

/-- `r` is coassociative: `(r ⊗ 1) r (x)` and `(1 ⊗ r) r (x)` agree in `'f ⊗ 'f ⊗ 'f`. -/
theorem comul_coassoc (x : FreeAlgebra (RatFunc ℚ) I) :
    TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
        (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (comul C) LinearMap.id (comul C x)) =
      TensorProduct.map LinearMap.id (comul C) (comul C x) := by
  -- the three ways in which `θ_i` multiplies a tensor of `'f ⊗ ('f ⊗ 'f)` from the left
  have hA : ∀ (i : I) (s : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
      (y : FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
        (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id s
          ⊗ₜ[RatFunc ℚ] y) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id
        (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
          (FreeAlgebra (RatFunc ℚ) I) (s ⊗ₜ[RatFunc ℚ] y)) := by
    intro i s y
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  have hB : ∀ (i : I) (s : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
      (y : FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
        (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) s ⊗ₜ[RatFunc ℚ] y) =
      TensorProduct.map (twist C i).toLinearMap
        (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id)
        (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
          (FreeAlgebra (RatFunc ℚ) I) (s ⊗ₜ[RatFunc ℚ] y)) := by
    intro i s y
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  have hC : ∀ (i : I) (s : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
      (y : FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
        (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (twist C i).toLinearMap (twist C i).toLinearMap s
          ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) i * y)) =
      TensorProduct.map (twist C i).toLinearMap
        (TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)))
        (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
          (FreeAlgebra (RatFunc ℚ) I) (s ⊗ₜ[RatFunc ℚ] y)) := by
    intro i s y
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  have h1 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
        (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (comul C) LinearMap.id
          (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t)) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id
          (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
            (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
            (TensorProduct.map (comul C) LinearMap.id t)) +
        TensorProduct.map (twist C i).toLinearMap
          (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id)
          (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
            (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
            (TensorProduct.map (comul C) LinearMap.id t)) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
        comul_ι_mul, TensorProduct.add_tmul, map_add, hA, hB]
    | add a b ha hb => simp only [map_add, ha, hb]; abel
  have h2 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
        (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (comul C) LinearMap.id
          (TensorProduct.map (twist C i).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t)) =
      TensorProduct.map (twist C i).toLinearMap
        (TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)))
        (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
          (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
          (TensorProduct.map (comul C) LinearMap.id t)) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, comul_twist, hC]
    | add a b ha hb => simp only [map_add, ha, hb]
  have h3 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.map LinearMap.id (comul C)
        (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id
        (TensorProduct.map LinearMap.id (comul C) t) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have h4 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.map LinearMap.id (comul C)
        (TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t) =
      TensorProduct.map (twist C i).toLinearMap
          (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id)
          (TensorProduct.map LinearMap.id (comul C) t) +
        TensorProduct.map (twist C i).toLinearMap
          (TensorProduct.map (twist C i).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)))
          (TensorProduct.map LinearMap.id (comul C) t) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, comul_ι_mul, TensorProduct.tmul_add]
    | add a b ha hb => simp only [map_add, ha, hb]; abel
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil, comul_one]
    | cons i w ih =>
      rw [word_cons, comul_ι_mul, map_add, map_add, map_add, h1, h2, h3, h4, ih]
      abel
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]

/-! ### Types `A₁` and `A₂` -/

/-- In type `A₂`, `r (θ₁ θ₂) = θ₁ θ₂ ⊗ 1 + θ₁ ⊗ θ₂ + q θ₂ ⊗ θ₁ + 1 ⊗ θ₁ θ₂`. -/
theorem typeA_two_comul_ι_mul_ι :
    comul (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1) =
      (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1) ⊗ₜ[RatFunc ℚ] 1 +
        ι (RatFunc ℚ) 0 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) 1 +
        (RatFunc.X : RatFunc ℚ) • (ι (RatFunc ℚ) 1 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) 0) +
        1 ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1) := by
  have hp : (CartanDatum.typeA 2).pairing 0 1 = -1 := by decide
  rw [comul_ι_mul_ι, hp, neg_neg, zpow_one]

/-- In type `A₂`, `r (θ₂ θ₁) = θ₂ θ₁ ⊗ 1 + θ₂ ⊗ θ₁ + q θ₁ ⊗ θ₂ + 1 ⊗ θ₂ θ₁`. -/
theorem typeA_two_comul_ι_mul_ι' :
    comul (CartanDatum.typeA 2) (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) =
      (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) ⊗ₜ[RatFunc ℚ] 1 +
        ι (RatFunc ℚ) 1 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) 0 +
        (RatFunc.X : RatFunc ℚ) • (ι (RatFunc ℚ) 0 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) 1) +
        1 ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) := by
  have hp : (CartanDatum.typeA 2).pairing 1 0 = -1 := by decide
  rw [comul_ι_mul_ι, hp, neg_neg, zpow_one]

/-- In type `A₁`, `r (θ²) = θ² ⊗ 1 + (1 + q⁻²) θ ⊗ θ + 1 ⊗ θ²`. -/
theorem typeA_one_comul_ι_sq :
    comul (CartanDatum.typeA 1) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0) =
      (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0) ⊗ₜ[RatFunc ℚ] 1 +
        (1 + (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ)) •
          (ι (RatFunc ℚ) 0 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) 0) +
        1 ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0) := by
  have hp : (CartanDatum.typeA 1).pairing 0 0 = 2 := by decide
  rw [comul_ι_sq, hp]

/-- In type `A₁`, `r (θ³) = θ³ ⊗ 1 + (1 + q⁻² + q⁻⁴) (θ² ⊗ θ + θ ⊗ θ²) + 1 ⊗ θ³`; the
coefficient is `q⁻²` times the quantum integer `q² + 1 + q⁻²`. -/
theorem typeA_one_comul_ι_cube :
    comul (CartanDatum.typeA 1) (ι (RatFunc ℚ) 0 * (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0)) =
      (ι (RatFunc ℚ) 0 * (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0)) ⊗ₜ[RatFunc ℚ] 1 +
        (1 + (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ) + (RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ)) •
          ((ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0) ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) 0 +
            ι (RatFunc ℚ) 0 ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0)) +
        1 ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) 0 * (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0)) := by
  have hp : (CartanDatum.typeA 1).pairing 0 0 = 2 := by decide
  have hq : (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ) * (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ) =
      (RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ) := by
    rw [← zpow_add₀ RatFunc.X_ne_zero]
    norm_num
  rw [comul_ι_cube, hp, hq, smul_add]
  abel

/-- The linear functional `x₁ ⊗ x₂ ↦ φ (x₁) ψ (x₂)` on `'f ⊗ 'f`, where `φ` and `ψ` are the
algebra maps to `ℚ(q)` with `φ (θ_i) = a i` and `ψ (θ_i) = b i`. -/
noncomputable def evalTensor (a b : I → RatFunc ℚ) :
    FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ :=
  LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ) ∘ₗ
    TensorProduct.map (FreeAlgebra.lift (RatFunc ℚ) a).toLinearMap
      (FreeAlgebra.lift (RatFunc ℚ) b).toLinearMap

/-- The value of `evalTensor` on a pure tensor. -/
theorem evalTensor_tmul (a b : I → RatFunc ℚ) (x y : FreeAlgebra (RatFunc ℚ) I) :
    evalTensor a b (x ⊗ₜ[RatFunc ℚ] y) =
      FreeAlgebra.lift (RatFunc ℚ) a x * FreeAlgebra.lift (RatFunc ℚ) b y := by
  simp [evalTensor]

/-- In type `A₂` the twist is visible: the coefficient of `θ₂ ⊗ θ₁` in `r (θ₁ θ₂)` is `q`, so
`r (θ₁ θ₂)` is not `θ₁ θ₂ ⊗ 1 + θ₁ ⊗ θ₂ + θ₂ ⊗ θ₁ + 1 ⊗ θ₁ θ₂`. -/
theorem typeA_two_comul_ne_untwisted :
    comul (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1) ≠
      (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1) ⊗ₜ[RatFunc ℚ] 1 +
        ι (RatFunc ℚ) 0 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) 1 +
        ι (RatFunc ℚ) 1 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) 0 +
        1 ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1) := by
  intro h
  rw [typeA_two_comul_ι_mul_ι] at h
  have h2 := congrArg (evalTensor (I := Fin 2) ![0, 1] ![1, 0]) h
  simp only [map_add, map_smul, evalTensor_tmul, map_mul, FreeAlgebra.lift_ι_apply, map_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h2
  norm_num at h2
  exact ratFunc_X_pow_ne_one one_ne_zero (by simpa using h2)

/-- In type `A₂` the comultiplication is not cocommutative: exchanging the two factors of
`r (θ₁ θ₂)` changes it. -/
theorem typeA_two_comm_comul_ne :
    TensorProduct.comm (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) (Fin 2))
        (FreeAlgebra (RatFunc ℚ) (Fin 2))
        (comul (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1)) ≠
      comul (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1) := by
  intro h
  rw [typeA_two_comul_ι_mul_ι] at h
  have h2 := congrArg (evalTensor (I := Fin 2) ![0, 1] ![1, 0]) h
  simp only [map_add, map_smul, TensorProduct.comm_tmul, evalTensor_tmul, map_mul,
    FreeAlgebra.lift_ι_apply, map_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul] at h2
  norm_num at h2
  exact ratFunc_X_pow_ne_one one_ne_zero (by simpa using h2.symm)

/-- In type `A₂` the Serre element `(q + q⁻¹) θ₁ θ₂ θ₁ - θ₁² θ₂ - θ₂ θ₁²` is primitive. -/
theorem typeA_two_comul_serre :
    comul (CartanDatum.typeA 2) (((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
        (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) -
        ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1 -
        ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0) =
      (((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
        (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) -
        ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1 -
        ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0) ⊗ₜ[RatFunc ℚ] 1 +
      1 ⊗ₜ[RatFunc ℚ] (((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
        (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) -
        ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1 -
        ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0) :=
  comul_serre _ 0 1 (by decide) (by decide)

end QuantumGroup.LusztigFreeComulSanity
