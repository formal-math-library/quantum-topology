/-
Tests for the skew derivations, the bar involution and Lusztig's form on the free algebra.
-/
import Canon.QuantumGroup.LusztigForm
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Module

/-!
# Tests for `LusztigFree.der`, `LusztigFree.derRight`, `LusztigFree.form`, `LusztigFree.bar`

* The defining rules of `_i r`, `r_i` and of the form as identities on all elements; the values
  on `1`, on the generators and on words of length two.
* The Leibniz rules `_i r (x y) = _i r (x) y + τ_i (x) _i r (y)` and
  `r_i (x y) = r_i (x) τ_i (y) + x r_i (y)`, and the commutation of `_i r` with `r_j`.
* The form is symmetric, `(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹`, the adjunctions
  `(θ_i x, y) = (1 - q_i²)⁻¹ (x, _i r (y))` and `(x θ_i, y) = (1 - q_i²)⁻¹ (x, r_i (y))`, and
  the radical of the form is stable under multiplication, under `_i r`, `r_i`, the twists and
  the bar involution.
* The bar involution fixes the generators and all monomials, is semilinear over the bar
  involution of `ℚ(q)` and is an involution.
* In type `A₂`: `(θ₁ θ₂, θ₂ θ₁) = q (1 - q²)⁻²`, the quantum Serre element
  `θ₁² θ₂ - (q + q⁻¹) θ₁ θ₂ θ₁ + θ₂ θ₁²` is killed by both `_i r` and lies in the radical of the
  form, and the commutator `θ₁ θ₂ - θ₂ θ₁` does not.
* Powers of a generator: `_i r (θ_i^(n+1)) = r_i (θ_i^(n+1)) = (1 + q^(-i·i) + ⋯ + q^(-n (i·i)))
  θ_i^n`; for the long root of type `B₂` the quantum integer is taken at `q⁴`.
* Orthogonal simple roots: for `i ≠ j` with `i · j = 0` the commutator `θ_i θ_j - θ_j θ_i` lies
  in the radical of the form; in type `A₃` this holds for the first and the third simple roots,
  while `θ₁ θ₃` itself is not in the radical.
* Powers of a generator are not in the radical: `(θ_i^n, θ_i^n)` is the product over `s < n` of
  `(1 + q^(-i·i) + ⋯ + q^(-s (i·i))) (1 - q_i²)⁻¹`, which is not zero.
* The kernel criterion: an element lies in the radical exactly when its constant term vanishes
  and every `_i r` maps it into the radical.
* Uniqueness: the form is the only bilinear form with `(1, y)` the constant term of `y` and
  `(θ_i x, y) = (1 - q_i²)⁻¹ (x, _i r (y))`.
* The quantum Serre element of any Cartan datum: for `i · i = 2` and `i · j = -1` the element
  `(q + q⁻¹) θ_i θ_j θ_i - θ_i² θ_j - θ_j θ_i²` is killed by every `_k r` and lies in the radical.
* Uniqueness of the bar involution: it is the only ring endomorphism that fixes the generators
  and acts on the scalars by the bar involution of `ℚ(q)`; it is not `ℚ(q)`-linear.
* The kernel criterion for the right derivations: an element lies in the radical exactly when
  its constant term vanishes and every `r_i` maps it into the radical; so in the quotient by the
  radical the common kernel of the `r_i` consists of the scalars.
* The descent: the form does not change when its arguments are changed by elements of the
  radical.
* The two laws with the comultiplication: there is exactly one linear map `r : 'f → 'f ⊗ 'f`
  with `r (1) = 1 ⊗ 1` and `r (θ_i x) = (θ_i ⊗ 1) r (x) + (1 ⊗ θ_i) r (x)` for the twisted
  product; for it `(x, y z) = (r (x), y ⊗ z)` and `(x x', y) = (x ⊗ x', r (y))`, and the form is
  the only bilinear form with these two laws, `(1, 1) = 1` and `(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹`.
* Uniqueness of the skew derivations: `_i r` and `r_i` are the only linear maps with the value
  `δ_ij` on `θ_j` and their Leibniz rules.
* The form induced on the quotient of `'f` by the radical exists and is nondegenerate.
* The quantum Serre element of any Cartan datum is killed by every `r_k` as well.
* The weight spaces are orthogonal: monomials of different weight pair to zero, and
  `(1, θ_i) = 0`.
* Further closed values: `(θ₁ θ₂, θ₂ θ₁) = q² (1 - q²)⁻¹ (1 - q⁴)⁻¹` in type `B₂`; in type `A₂`
  `(θ₁² θ₂, θ₂ θ₁²) = (1 + q²) (1 - q²)⁻³` and the Gram determinant of the monomials of weight
  `α₁ + α₂` is `(1 - q²)⁻³`.
-/

namespace QuantumGroup.LusztigFormSanity

open LusztigFree


open FreeAlgebra

variable {I : Type*} (C : CartanDatum I)

/-- The monomial of the empty word is `1`. -/
theorem word_nil : word ([] : List I) = 1 := by simp [word]

/-- The monomial of `j :: w` is `θ_j` times the monomial of `w`. -/
theorem word_cons (j : I) (w : List I) : word (j :: w) = ι (RatFunc ℚ) j * word w := by
  simp [word]

/-- The monomial of a concatenation is the product of the monomials. -/
theorem word_append (u w : List I) : word (u ++ w) = word u * word w := by
  simp [word]

/-- The basis of the free algebra indexed by the free monoid consists of the monomials. -/
theorem basisFreeMonoid_eq_word (w : FreeMonoid I) :
    FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I w = word (FreeMonoid.toList w) := by
  unfold FreeAlgebra.basisFreeMonoid
  simp [word, equivMonoidAlgebraFreeMonoid, FreeMonoid.lift_apply]

/-- Two linear maps on the free algebra that agree on all monomials are equal. -/
theorem linearMap_ext_word {M : Type*} [AddCommMonoid M] [Module (RatFunc ℚ) M]
    {f g : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] M} (h : ∀ w : List I, f (word w) = g (word w)) :
    f = g := by
  refine (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).ext fun w => ?_
  rw [basisFreeMonoid_eq_word]
  exact h _

/-- Induction principle: a property of elements of the free algebra that holds for monomials and
is stable under sums and scalar multiples holds everywhere. -/
theorem induction_word {P : FreeAlgebra (RatFunc ℚ) I → Prop} (hw : ∀ w : List I, P (word w))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (a : RatFunc ℚ) x, P x → P (a • x))
    (x : FreeAlgebra (RatFunc ℚ) I) : P x := by
  have h0 : P 0 := by simpa using hsmul 0 _ (hw [])
  have := (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).mem_span x
  refine Submodule.span_induction (p := fun x _ => P x) ?_ h0 (fun x y _ _ => hadd x y)
    (fun a x _ => hsmul a x) this
  rintro _ ⟨w, rfl⟩
  rw [basisFreeMonoid_eq_word]
  exact hw _

/-- On a monomial, `_i r` is given by the recursion `derWord`. -/
theorem der_word (i : I) (w : List I) : der C i (word w) = derWord C i w := by
  have := (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr_basis (RatFunc ℚ)
    (fun w => derWord C i (FreeMonoid.toList w)) (FreeMonoid.ofList w)
  rw [basisFreeMonoid_eq_word] at this
  exact this

/-- On a monomial, `r_i` is given by the recursion `derRightWord`. -/
theorem derRight_word (i : I) (w : List I) : derRight C i (word w) = derRightWord C i w := by
  have := (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr_basis (RatFunc ℚ)
    (fun w => derRightWord C i (FreeMonoid.toList w)) (FreeMonoid.ofList w)
  rw [basisFreeMonoid_eq_word] at this
  exact this

/-- Against a monomial in the first variable, the form is the functional `formWord`. -/
theorem form_word (w : List I) : form C (word w) = formWord C w := by
  have := (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr_basis (RatFunc ℚ)
    (fun w => formWord C (FreeMonoid.toList w)) (FreeMonoid.ofList w)
  rw [basisFreeMonoid_eq_word] at this
  exact this

/-- `_i r (1) = 0`. -/
@[simp] theorem der_one (i : I) : der C i 1 = 0 := by
  rw [← word_nil, der_word]; rfl

/-- `r_i (1) = 0`. -/
@[simp] theorem derRight_one (i : I) : derRight C i 1 = 0 := by
  rw [← word_nil, derRight_word]; rfl

open Classical in
/-- The defining rule of `_i r`: `_i r (θ_j x) = δ_ij x + q^(-i·j) θ_j _i r (x)`. -/
theorem der_ι_mul (i j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    der C i (ι (RatFunc ℚ) j * x) = (if j = i then x else 0) +
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (ι (RatFunc ℚ) j * der C i x) := by
  induction x using induction_word with
  | hw w => rw [← word_cons, der_word, der_word]; rfl
  | hadd x y hx hy =>
    rw [mul_add, map_add, hx, hy, map_add, mul_add, smul_add]
    split_ifs <;> abel
  | hsmul a x hx =>
    rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm, smul_add, smul_comm a]
    split_ifs <;> simp

open Classical in
/-- The defining rule of `r_i` on left multiples: `r_i (θ_j x) = δ_ij τ_i (x) + θ_j r_i (x)`. -/
theorem derRight_ι_mul (i j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    derRight C i (ι (RatFunc ℚ) j * x) = (if j = i then twist C i x else 0) +
      ι (RatFunc ℚ) j * derRight C i x := by
  induction x using induction_word with
  | hw w => rw [← word_cons, derRight_word, derRight_word]; rfl
  | hadd x y hx hy =>
    rw [mul_add, map_add, hx, hy, map_add, map_add, mul_add]
    split_ifs <;> abel
  | hsmul a x hx =>
    rw [mul_smul_comm, map_smul, hx, map_smul, map_smul, mul_smul_comm, smul_add]
    split_ifs <;> simp

/-- `τ_i θ_j = q^(-i·j) θ_j`. -/
@[simp] theorem twist_ι (i j : I) : twist C i (ι (RatFunc ℚ) j) =
    ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • ι (RatFunc ℚ) j := by
  simp [twist]

/-- The constant term is unchanged by `τ_i`. -/
theorem algebraMapInv_twist (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.algebraMapInv (twist C i x) = FreeAlgebra.algebraMapInv x := by
  have : (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).comp
      (twist C i) = FreeAlgebra.algebraMapInv := by
    ext j
    simp [FreeAlgebra.algebraMapInv]
  exact congrArg (fun f => f x) this

/-- The constant term of a left multiple of a generator vanishes. -/
theorem algebraMapInv_ι_mul (j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.algebraMapInv (ι (RatFunc ℚ) j * x) = 0 := by
  simp [FreeAlgebra.algebraMapInv]

/-- `_i r τ_j = q^(-j·i) τ_j _i r`. -/
theorem der_twist (i j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    der C i (twist C j x) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing j i)) • twist C j (der C i x) := by
  classical
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons k w ih =>
      rw [word_cons, map_mul, twist_ι, smul_mul_assoc, map_smul, der_ι_mul, ih, der_ι_mul,
        map_add, map_smul, map_mul, twist_ι]
      by_cases h : k = i
      · subst h
        simp only [if_true, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc]
      · simp only [if_neg h, zero_add, smul_smul, mul_smul_comm, smul_mul_assoc, map_zero]
        congr 1
        ring
  | hadd x y hx hy => simp only [map_add, hx, hy, smul_add]
  | hsmul a x hx => simp only [map_smul, hx, smul_comm a]


/-- The skew derivations `_i r` and `r_j` commute. -/
theorem der_derRight_comm (i j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    der C i (derRight C j x) = derRight C j (der C i x) := by
  classical
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons k w ih =>
      rw [word_cons, derRight_ι_mul, map_add, der_ι_mul, ih, der_ι_mul, map_add, map_smul,
        derRight_ι_mul]
      have hsymm : C.pairing j i = C.pairing i j := by
        unfold CartanDatum.pairing; exact C.symm j i
      by_cases hj : k = j
      · subst hj
        by_cases hi : k = i
        · subst hi
          simp only [if_true, der_twist, smul_add]
          abel
        · simp only [if_true, if_neg hi, der_twist, smul_add, zero_add, map_zero, hsymm]
      · by_cases hi : k = i
        · subst hi
          simp only [if_true, if_neg hj, zero_add, map_zero]
        · simp only [if_neg hj, if_neg hi, zero_add, map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, hx]

/-- `_j r` and `r_j` have the same constant term. -/
theorem algebraMapInv_der (j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.algebraMapInv (der C j x) = FreeAlgebra.algebraMapInv (derRight C j x) := by
  classical
  induction x using induction_word with
  | hw w =>
    cases w with
    | nil => simp [word_nil]
    | cons k w =>
      rw [word_cons, der_ι_mul, derRight_ι_mul, map_add, map_add, map_smul, algebraMapInv_ι_mul,
        algebraMapInv_ι_mul]
      split_ifs <;> simp [algebraMapInv_twist]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, hx]

/-- `(1, y)` is the constant term of `y`. -/
@[simp] theorem form_one (y : FreeAlgebra (RatFunc ℚ) I) :
    form C 1 y = FreeAlgebra.algebraMapInv y := by
  rw [← word_nil, form_word]; rfl

/-- The defining rule of the form: `(θ_i x, y) = (1 - q_i²)⁻¹ (x, _i r (y))`. -/
theorem form_ι_mul (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    form C (ι (RatFunc ℚ) i * x) y =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * form C x (der C i y) := by
  induction x using induction_word with
  | hw w => rw [← word_cons, form_word, form_word]; rfl
  | hadd x y hx hy => simp only [mul_add, map_add, LinearMap.add_apply, hx, hy]
  | hsmul a x hx =>
    simp only [mul_smul_comm, map_smul, LinearMap.smul_apply, hx, smul_eq_mul]
    ring

/-- The form against right multiples: `(x θ_j, y) = (1 - q_j²)⁻¹ (x, r_j (y))`. -/
theorem form_mul_ι (j : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    form C (x * ι (RatFunc ℚ) j) y =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹ * form C x (derRight C j y) := by
  induction x using induction_word generalizing y with
  | hw w =>
    induction w generalizing y with
    | nil =>
      rw [word_nil, one_mul, form_one, ← mul_one (ι (RatFunc ℚ) j), form_ι_mul, form_one,
        algebraMapInv_der]
    | cons k w ih =>
      rw [word_cons, mul_assoc, form_ι_mul, ih, form_ι_mul, der_derRight_comm]
      ring
  | hadd x y hx hy => simp only [add_mul, map_add, LinearMap.add_apply, hx, hy, mul_add]
  | hsmul a x hx =>
    simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, hx, smul_eq_mul]
    ring

/-- The form against left multiples in the second variable:
`(y, θ_i x) = (1 - q_i²)⁻¹ (_i r (y), x)`. -/
theorem form_apply_ι_mul (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    form C y (ι (RatFunc ℚ) i * x) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * form C (der C i y) x := by
  classical
  induction y using induction_word generalizing x with
  | hw w =>
    induction w generalizing x with
    | nil => simp [word_nil, algebraMapInv_ι_mul]
    | cons k w ih =>
      rw [word_cons, form_ι_mul, der_ι_mul, der_ι_mul, map_add, map_smul, ih, map_add,
        LinearMap.add_apply, map_smul, LinearMap.smul_apply, form_ι_mul]
      have hsymm : C.pairing k i = C.pairing i k := by
        unfold CartanDatum.pairing; exact C.symm k i
      by_cases hi : i = k
      · subst hi
        simp only [if_true, smul_eq_mul]
      · have hi' : ¬ k = i := fun h => hi h.symm
        simp only [if_neg hi, if_neg hi', map_zero, LinearMap.zero_apply, zero_add, smul_eq_mul,
          hsymm]
        ring
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
  | hsmul a x hx =>
    simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul]
    ring

/-- `(y, 1)` is the constant term of `y`. -/
theorem form_apply_one (y : FreeAlgebra (RatFunc ℚ) I) :
    form C y 1 = FreeAlgebra.algebraMapInv y := by
  induction y using induction_word with
  | hw w =>
    cases w with
    | nil => simp [word_nil]
    | cons k w => rw [word_cons, form_ι_mul, der_one, map_zero, mul_zero, algebraMapInv_ι_mul]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul a x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- Lusztig's form on the free algebra is symmetric. -/
theorem form_symm (x y : FreeAlgebra (RatFunc ℚ) I) : form C x y = form C y x := by
  induction x using induction_word generalizing y with
  | hw w =>
    induction w generalizing y with
    | nil => rw [word_nil, form_one, form_apply_one]
    | cons k w ih => rw [word_cons, form_ι_mul, ih, form_apply_ι_mul]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul a x hx => simp only [map_smul, LinearMap.smul_apply, hx]


/-- A positive power of `q` is not `1` in `ℚ(q)`. -/
theorem X_pow_ne_one {n : ℕ} (hn : n ≠ 0) : (RatFunc.X : RatFunc ℚ) ^ n ≠ 1 := by
  intro h
  have h2 : (Polynomial.X : Polynomial ℚ) ^ n = 1 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_pow, RatFunc.algebraMap_X, h, map_one]
  have := congrArg Polynomial.natDegree h2
  simp at this
  exact hn this

/-- The normalising constant `1 - q_i²` of the form is nonzero. -/
theorem one_sub_sq_ne_zero (i : I) : (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) ≠ 0 := by
  rw [← pow_mul, sub_ne_zero]
  exact fun h => X_pow_ne_one (Nat.mul_ne_zero (C.d_pos i).ne' two_ne_zero) h.symm

/-- The radical of the form is stable under left multiplication by a generator. -/
theorem form_ι_mul_eq_zero (i : I) {x : FreeAlgebra (RatFunc ℚ) I} (hx : ∀ y, form C x y = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) : form C (ι (RatFunc ℚ) i * x) y = 0 := by
  rw [form_ι_mul, hx, mul_zero]

/-- The radical of the form is stable under right multiplication by a generator. -/
theorem form_mul_ι_eq_zero (i : I) {x : FreeAlgebra (RatFunc ℚ) I} (hx : ∀ y, form C x y = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) : form C (x * ι (RatFunc ℚ) i) y = 0 := by
  rw [form_mul_ι, hx, mul_zero]

/-- The radical of the form is a left ideal. -/
theorem form_mul_eq_zero_left (a : FreeAlgebra (RatFunc ℚ) I) {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : ∀ y, form C x y = 0) (y : FreeAlgebra (RatFunc ℚ) I) : form C (a * x) y = 0 := by
  induction a using induction_word generalizing x y with
  | hw w =>
    induction w generalizing x y with
    | nil => simpa [word_nil] using hx y
    | cons k w ih => rw [word_cons, mul_assoc]; exact form_ι_mul_eq_zero C k (ih hx) y
  | hadd a b ha hb => rw [add_mul, map_add, LinearMap.add_apply, ha hx, hb hx, add_zero]
  | hsmul c a ha => rw [smul_mul_assoc, map_smul, LinearMap.smul_apply, ha hx, smul_zero]

/-- The radical of the form is a right ideal. -/
theorem form_mul_eq_zero_right (a : FreeAlgebra (RatFunc ℚ) I) {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : ∀ y, form C x y = 0) (y : FreeAlgebra (RatFunc ℚ) I) : form C (x * a) y = 0 := by
  induction a using induction_word generalizing x y with
  | hw w =>
    induction w generalizing x y with
    | nil => simpa [word_nil] using hx y
    | cons k w ih => rw [word_cons, ← mul_assoc]; exact ih (form_mul_ι_eq_zero C k hx) y
  | hadd a b ha hb => rw [mul_add, map_add, LinearMap.add_apply, ha hx, hb hx, add_zero]
  | hsmul c a ha => rw [mul_smul_comm, map_smul, LinearMap.smul_apply, ha hx, smul_zero]

/-- The radical of the form is stable under `_i r`. -/
theorem form_der_eq_zero (i : I) {x : FreeAlgebra (RatFunc ℚ) I} (hx : ∀ y, form C x y = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) : form C (der C i x) y = 0 := by
  have h := form_apply_ι_mul C i y x
  rw [hx] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (one_sub_sq_ne_zero C i))

/-- The radical of the form is stable under `r_i`. -/
theorem form_derRight_eq_zero (i : I) {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : ∀ y, form C x y = 0) (y : FreeAlgebra (RatFunc ℚ) I) :
    form C (derRight C i x) y = 0 := by
  have h := form_mul_ι C i y x
  rw [form_symm, hx, form_symm] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (one_sub_sq_ne_zero C i))

/-- `τ_i` is self-adjoint for the form. -/
theorem form_twist (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    form C (twist C i x) y = form C x (twist C i y) := by
  induction x using induction_word generalizing y with
  | hw w =>
    induction w generalizing y with
    | nil => simp [word_nil, algebraMapInv_twist]
    | cons k w ih =>
      rw [word_cons, map_mul, twist_ι, smul_mul_assoc, map_smul, LinearMap.smul_apply, form_ι_mul,
        ih, form_ι_mul, der_twist, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The radical of the form is stable under `τ_i`. -/
theorem form_twist_eq_zero (i : I) {x : FreeAlgebra (RatFunc ℚ) I} (hx : ∀ y, form C x y = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) : form C (twist C i x) y = 0 := by
  rw [form_twist, hx]


/-- The bar involution fixes the generators. -/
@[simp] theorem bar_ι (i : I) : bar (ι (RatFunc ℚ) i) = ι (RatFunc ℚ) i := by
  simp [bar, equivMonoidAlgebraFreeMonoid]

/-- The bar involution acts on scalars by the bar involution of `ℚ(q)`. -/
theorem bar_algebraMap (a : RatFunc ℚ) :
    bar (algebraMap (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) a) =
      algebraMap (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (ratFuncBar a) := by
  simp [bar, equivMonoidAlgebraFreeMonoid]
  rw [Algebra.algebraMap_eq_smul_one]

/-- The bar involution is semilinear for the bar involution of `ℚ(q)`. -/
theorem bar_smul (a : RatFunc ℚ) (x : FreeAlgebra (RatFunc ℚ) I) :
    bar (a • x) = ratFuncBar a • bar x := by
  rw [Algebra.smul_def, map_mul, bar_algebraMap, Algebra.smul_def]

/-- The bar involution fixes the monomials. -/
@[simp] theorem bar_word (w : List I) : bar (word w) = word w := by
  induction w with
  | nil => simp [word_nil]
  | cons k w ih => rw [word_cons, map_mul, bar_ι, ih]

/-- The bar involution of the free algebra is an involution. -/
@[simp] theorem bar_bar (x : FreeAlgebra (RatFunc ℚ) I) : bar (bar x) = x := by
  induction x using induction_word with
  | hw w => rw [bar_word, bar_word]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul a x hx => rw [bar_smul, bar_smul, hx, ratFuncBar_ratFuncBar]

/-- The constant term of the bar of `x` is the bar of the constant term of `x`. -/
theorem algebraMapInv_bar (x : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.algebraMapInv (bar x) = ratFuncBar (FreeAlgebra.algebraMapInv x) := by
  induction x using induction_word with
  | hw w =>
    cases w with
    | nil => simp [word_nil]
    | cons k w => rw [bar_word, word_cons, algebraMapInv_ι_mul, map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => rw [bar_smul, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul, map_mul]

/-- The inverse `τ_i⁻¹` of the twist `τ_i`: the algebra endomorphism with `θ_j ↦ q^(i·j) θ_j`. -/
noncomputable def twistInv (i : I) :
    FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I :=
  FreeAlgebra.lift (RatFunc ℚ) fun j =>
    ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) • FreeAlgebra.ι (RatFunc ℚ) j

/-- `τ_i⁻¹ θ_j = q^(i·j) θ_j`. -/
@[simp] theorem twistInv_ι (i j : I) : twistInv C i (ι (RatFunc ℚ) j) =
    ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) • ι (RatFunc ℚ) j := by
  simp [twistInv]

/-- `τ_i τ_i⁻¹ = id`. -/
@[simp] theorem twist_twistInv (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    twist C i (twistInv C i x) = x := by
  have h : (twist C i).comp (twistInv C i) = AlgHom.id _ _ := by
    ext j
    have hX : ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
    simp [smul_smul, mul_inv_cancel₀ hX]
  exact congrArg (fun f => f x) h

/-- The constant term is unchanged by `τ_i⁻¹`. -/
theorem algebraMapInv_twistInv (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.algebraMapInv (twistInv C i x) = FreeAlgebra.algebraMapInv x := by
  have : (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).comp
      (twistInv C i) = FreeAlgebra.algebraMapInv := by
    ext j
    simp [FreeAlgebra.algebraMapInv]
  exact congrArg (fun f => f x) this

/-- `_i r τ_j⁻¹ = q^(j·i) τ_j⁻¹ _i r`. -/
theorem der_twistInv (i j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    der C i (twistInv C j x) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.pairing j i)) • twistInv C j (der C i x) := by
  classical
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons k w ih =>
      rw [word_cons, map_mul, twistInv_ι, smul_mul_assoc, map_smul, der_ι_mul, ih, der_ι_mul,
        map_add, map_smul, map_mul, twistInv_ι]
      by_cases h : k = i
      · subst h
        simp only [if_true, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc]
      · simp only [if_neg h, zero_add, smul_smul, mul_smul_comm, smul_mul_assoc, map_zero]
        congr 1
        ring
  | hadd x y hx hy => simp only [map_add, hx, hy, smul_add]
  | hsmul a x hx => simp only [map_smul, hx, smul_comm a]

/-- `τ_i⁻¹` is self-adjoint for the form. -/
theorem form_twistInv (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    form C (twistInv C i x) y = form C x (twistInv C i y) := by
  induction x using induction_word generalizing y with
  | hw w =>
    induction w generalizing y with
    | nil => simp [word_nil, algebraMapInv_twistInv]
    | cons k w ih =>
      rw [word_cons, map_mul, twistInv_ι, smul_mul_assoc, map_smul, LinearMap.smul_apply,
        form_ι_mul, ih, form_ι_mul, der_twistInv, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The radical of the form is stable under `τ_i⁻¹`. -/
theorem form_twistInv_eq_zero (i : I) {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : ∀ y, form C x y = 0) (y : FreeAlgebra (RatFunc ℚ) I) :
    form C (twistInv C i x) y = 0 := by
  rw [form_twistInv, hx]

/-- Conjugating `_i r` by the bar involution gives `q^(-i·i) r_i τ_i⁻¹`. -/
theorem bar_der_bar (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    bar (der C i (bar x)) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i)) • derRight C i (twistInv C i x) := by
  classical
  induction x using induction_word with
  | hw w =>
    rw [bar_word]
    induction w with
    | nil => simp [word_nil]
    | cons k w ih =>
      rw [word_cons, der_ι_mul, map_add, bar_smul, map_mul, bar_ι, ih, ratFuncBar_X_zpow, neg_neg,
        map_mul, twistInv_ι, smul_mul_assoc, map_smul, derRight_ι_mul]
      by_cases h : k = i
      · subst h
        simp only [if_true, bar_word, twist_twistInv, smul_add, smul_smul, mul_smul_comm]
        congr 1
        · rw [← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_smul]
        · congr 1
          ring
      · simp only [if_neg h, map_zero, zero_add, smul_smul, mul_smul_comm]
        congr 1
        ring
  | hadd x y hx hy => simp only [map_add, hx, hy, smul_add]
  | hsmul a x hx =>
    rw [bar_smul, map_smul, bar_smul, ratFuncBar_ratFuncBar, hx, map_smul, map_smul, smul_comm]

/-- The radical of the form is stable under the bar involution. -/
theorem form_bar_eq_zero {x : FreeAlgebra (RatFunc ℚ) I} (hx : ∀ y, form C x y = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) : form C (bar x) y = 0 := by
  rw [form_symm]
  induction y using induction_word generalizing x with
  | hw w =>
    induction w generalizing x with
    | nil =>
      rw [word_nil, form_one, algebraMapInv_bar, ← form_one C, form_symm, hx, map_zero]
    | cons k w ih =>
      rw [word_cons, form_ι_mul]
      have h1 : ∀ y, form C (((RatFunc.X : RatFunc ℚ) ^ (-C.pairing k k)) •
          derRight C k (twistInv C k x)) y = 0 := by
        intro y
        rw [map_smul, LinearMap.smul_apply,
          form_derRight_eq_zero C k (form_twistInv_eq_zero C k hx) y, smul_zero]
      have h2 := ih h1
      rw [← bar_der_bar, bar_bar] at h2
      rw [h2, mul_zero]
  | hadd a b ha hb => rw [map_add, LinearMap.add_apply, ha hx, hb hx, add_zero]
  | hsmul c a ha => rw [map_smul, LinearMap.smul_apply, ha hx, smul_zero]


/-! ### Leibniz rules and values on the generators -/

/-- The Leibniz rule of `_i r`: `_i r (x y) = _i r (x) y + τ_i (x) _i r (y)`. -/
theorem der_mul (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    der C i (x * y) = der C i x * y + twist C i x * der C i y := by
  classical
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons j w ih =>
      rw [word_cons, mul_assoc, der_ι_mul, ih, der_ι_mul, map_mul, twist_ι]
      by_cases h : j = i
      · subst h
        simp only [if_true, smul_mul_assoc, mul_add, smul_add, add_mul, mul_assoc]
        abel
      · simp only [if_neg h, zero_add, smul_mul_assoc, mul_add, smul_add, mul_assoc]
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]; abel
  | hsmul c a ha => simp only [smul_mul_assoc, map_smul, ha, smul_add]

/-- The Leibniz rule of `r_i`: `r_i (x y) = r_i (x) τ_i (y) + x r_i (y)`. -/
theorem derRight_mul (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    derRight C i (x * y) = derRight C i x * twist C i y + x * derRight C i y := by
  classical
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons j w ih =>
      rw [word_cons, mul_assoc, derRight_ι_mul, ih, derRight_ι_mul, map_mul]
      by_cases h : j = i
      · subst h
        simp only [if_true, mul_add, add_mul, mul_assoc]
        abel
      · simp only [if_neg h, zero_add, mul_add, mul_assoc]
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]; abel
  | hsmul c a ha => simp only [smul_mul_assoc, map_smul, ha, smul_add]

open Classical in
/-- `_i r (θ_j) = δ_ij`. -/
theorem der_ι (i j : I) : der C i (ι (RatFunc ℚ) j) = if j = i then 1 else 0 := by
  have h := der_ι_mul C i j 1
  rw [mul_one, der_one, mul_zero, smul_zero, add_zero] at h
  exact h

open Classical in
/-- `r_i (θ_j) = δ_ij`. -/
theorem derRight_ι (i j : I) : derRight C i (ι (RatFunc ℚ) j) = if j = i then 1 else 0 := by
  have h := derRight_ι_mul C i j 1
  rw [mul_one, derRight_one, mul_zero, add_zero, map_one] at h
  exact h

/-- `(1, 1) = 1`. -/
theorem form_one_one : form C (1 : FreeAlgebra (RatFunc ℚ) I) 1 = 1 := by
  rw [form_one, map_one]

open Classical in
/-- `(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹`. -/
theorem form_ι_ι (i j : I) : form C (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) =
    if j = i then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ else 0 := by
  have h := form_ι_mul C i 1 (ι (RatFunc ℚ) j)
  rw [mul_one, der_ι, form_one] at h
  rw [h]
  split_ifs <;> simp

/-- The generators have nonzero square length: `(θ_i, θ_i) ≠ 0`. -/
theorem form_ι_self_ne_zero (i : I) : form C (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) i) ≠ 0 := by
  classical
  rw [form_ι_ι, if_pos rfl]
  exact inv_ne_zero (one_sub_sq_ne_zero C i)

/-- `_i r (θ_j θ_i) = q^(-i·j) θ_j` for `i ≠ j`. -/
theorem der_ι_mul_ι (i j : I) (h : j ≠ i) :
    der C i (ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • ι (RatFunc ℚ) j := by
  classical
  rw [der_ι_mul, der_ι, if_neg h, if_pos rfl, mul_one, zero_add]

/-- `(θ_i θ_j, θ_j θ_i) = q^(-i·j) (1 - q_i²)⁻¹ (1 - q_j²)⁻¹` for `i ≠ j`. -/
theorem form_ι_mul_ι_swap (i j : I) (h : j ≠ i) :
    form C (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) (ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) =
      (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) *
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ *
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹ := by
  classical
  rw [form_ι_mul, der_ι_mul_ι C i j h, map_smul, form_ι_ι, if_pos rfl, smul_eq_mul]
  ring

/-- `(θ_i θ_j, θ_i θ_j) = (1 - q_i²)⁻¹ (1 - q_j²)⁻¹` for `i ≠ j`. -/
theorem form_ι_mul_ι_self (i j : I) (h : j ≠ i) :
    form C (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ *
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹ := by
  classical
  rw [form_ι_mul, der_ι_mul, if_pos rfl, der_ι, if_neg h, mul_zero, smul_zero, add_zero, form_ι_ι,
    if_pos rfl]

/-- `(θ_i², θ_i²) = (1 + q_i⁻²)(1 - q_i²)⁻²`, where `q_i⁻² = q^(-i·i)`. -/
theorem form_ι_sq (i : I) :
    form C (ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) (ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) =
      (1 + (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i)) *
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 := by
  classical
  rw [form_ι_mul, der_ι_mul, if_pos rfl, der_ι, if_pos rfl, mul_one, map_add, map_smul, form_ι_ι,
    if_pos rfl, smul_eq_mul]
  ring

/-- An element without constant term that is killed by every `_i r` is orthogonal to
everything. -/
theorem form_eq_zero_of_der_eq_zero {x : FreeAlgebra (RatFunc ℚ) I}
    (h0 : FreeAlgebra.algebraMapInv x = 0) (h : ∀ i, der C i x = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) : form C y x = 0 := by
  induction y using induction_word with
  | hw w =>
    cases w with
    | nil => rw [word_nil, form_one, h0]
    | cons k w => rw [word_cons, form_ι_mul, h k, map_zero, mul_zero]
  | hadd a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | hsmul c a ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-! ### Type `A₂` -/

/-- In type `A₂` the pairing of the two simple roots is `-1`. -/
theorem typeA_two_pairing : (CartanDatum.typeA 2).pairing 0 1 = -1 := by
  decide

/-- In type `A₂` the pairing of the two simple roots is `-1`. -/
theorem typeA_two_pairing' : (CartanDatum.typeA 2).pairing 1 0 = -1 := by
  decide

/-- In type `A₂` the pairing of a simple root with itself is `2`. -/
theorem typeA_two_pairing_self (i : Fin 2) : (CartanDatum.typeA 2).pairing i i = 2 := by
  fin_cases i <;> decide

/-- In type `A₂`, `_1 r (θ₂ θ₁) = q θ₂`. -/
theorem typeA_two_der_word :
    der (CartanDatum.typeA 2) 0 (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) =
      (RatFunc.X : RatFunc ℚ) • ι (RatFunc ℚ) 1 := by
  rw [der_ι_mul_ι _ _ _ (by decide), typeA_two_pairing]
  simp

/-- In type `A₂`, `(θ₁ θ₂, θ₂ θ₁) = q (1 - q²)⁻²`. -/
theorem typeA_two_form_swap :
    form (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1)
        (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) =
      (RatFunc.X : RatFunc ℚ) * ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) ^ 2 := by
  rw [form_ι_mul_ι_swap _ _ _ (by decide), typeA_two_pairing]
  have h0 : (CartanDatum.typeA 2).d 0 = 1 := rfl
  have h1 : (CartanDatum.typeA 2).d 1 = 1 := rfl
  rw [h0, h1]
  simp only [neg_neg, zpow_one, pow_one]
  ring

/-- The quantum Serre element `θ₁² θ₂ - (q + q⁻¹) θ₁ θ₂ θ₁ + θ₂ θ₁²` of type `A₂`. -/
noncomputable def serreA2 : FreeAlgebra (RatFunc ℚ) (Fin 2) :=
  ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1 -
    ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
      (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) +
    ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0

/-- In type `A₂` the quantum Serre element is killed by `_1 r`. -/
theorem typeA_two_der_zero_serre : der (CartanDatum.typeA 2) 0 serreA2 = 0 := by
  classical
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [serreA2, map_add, map_sub, map_smul, mul_assoc, der_ι_mul, der_ι, typeA_two_pairing,
    typeA_two_pairing_self, if_true, h10, if_false, mul_one, mul_zero, smul_zero, add_zero,
    zero_add, smul_add, smul_smul, mul_smul_comm]
  have e1 : (RatFunc.X : RatFunc ℚ) ^ (-(-1 : ℤ)) = RatFunc.X := by simp
  have e2 : (RatFunc.X : RatFunc ℚ) ^ (-(2 : ℤ)) = (RatFunc.X ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
  rw [e1, e2, mul_add, mul_smul_comm]
  generalize ι (RatFunc ℚ) (0 : Fin 2) * ι (RatFunc ℚ) 1 = a
  generalize ι (RatFunc ℚ) (1 : Fin 2) * ι (RatFunc ℚ) 0 = b
  have key : ∀ (c1 c2 : RatFunc ℚ), c1 = 0 → c2 = 0 → c1 • a + c2 • b = 0 := by
    intro c1 c2 h1 h2; rw [h1, h2, zero_smul, zero_smul, add_zero]
  rw [← key (1 + (RatFunc.X ^ 2)⁻¹ - (RatFunc.X + RatFunc.X⁻¹) * ((RatFunc.X ^ 2)⁻¹ * RatFunc.X))
    (-(RatFunc.X + RatFunc.X⁻¹) + RatFunc.X * (1 + (RatFunc.X ^ 2)⁻¹))
    (by field_simp; ring) (by field_simp; ring)]
  simp only [add_smul, sub_smul, neg_smul, one_smul, mul_smul, smul_add]
  abel

/-- In type `A₂` the quantum Serre element is killed by `_2 r`. -/
theorem typeA_two_der_one_serre : der (CartanDatum.typeA 2) 1 serreA2 = 0 := by
  classical
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  simp only [serreA2, map_add, map_sub, map_smul, mul_assoc, der_ι_mul, der_ι, typeA_two_pairing',
    typeA_two_pairing_self, if_true, h01, if_false, mul_one, mul_zero, smul_zero, add_zero,
    zero_add, smul_smul, mul_smul_comm]
  have e1 : (RatFunc.X : RatFunc ℚ) ^ (-(-1 : ℤ)) = RatFunc.X := by simp
  rw [e1]
  generalize ι (RatFunc ℚ) (0 : Fin 2) * ι (RatFunc ℚ) 0 = a
  have key : ∀ c : RatFunc ℚ, c = 0 → c • a = 0 := by
    intro c h; rw [h, zero_smul]
  rw [← key (RatFunc.X * RatFunc.X - (RatFunc.X + RatFunc.X⁻¹) * RatFunc.X + 1)
    (by field_simp; ring)]
  simp only [add_smul, sub_smul, one_smul]

/-- In type `A₂` the quantum Serre element lies in the radical of the form. -/
theorem typeA_two_form_serre (y : FreeAlgebra (RatFunc ℚ) (Fin 2)) :
    form (CartanDatum.typeA 2) y serreA2 = 0 := by
  refine form_eq_zero_of_der_eq_zero _ ?_ ?_ y
  · simp [serreA2, FreeAlgebra.algebraMapInv]
  · intro i
    fin_cases i
    · exact typeA_two_der_zero_serre
    · exact typeA_two_der_one_serre

/-- In type `A₂` the commutator `θ₁ θ₂ - θ₂ θ₁` is not in the radical of the form:
`(θ₁ θ₂, θ₁ θ₂ - θ₂ θ₁) = (1 - q) (1 - q²)⁻² ≠ 0`. -/
theorem typeA_two_form_commutator :
    form (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1)
        (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1 - ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) =
      (1 - (RatFunc.X : RatFunc ℚ)) * ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) ^ 2 := by
  rw [map_sub, typeA_two_form_swap, form_ι_mul_ι_self _ _ _ (by decide)]
  have h0 : (CartanDatum.typeA 2).d 0 = 1 := rfl
  have h1 : (CartanDatum.typeA 2).d 1 = 1 := rfl
  rw [h0, h1]
  ring

/-! ### Closed values in types `A₂` and `B₂` -/

/-- In type `A₂`, `r_1 (θ₁ θ₂) = q θ₂`: the twist acts on the factor to the right. -/
theorem typeA_two_derRight_word :
    derRight (CartanDatum.typeA 2) 0 (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1) =
      (RatFunc.X : RatFunc ℚ) • ι (RatFunc ℚ) 1 := by
  rw [derRight_ι_mul, derRight_ι, twist_ι, typeA_two_pairing]
  simp

/-- In type `B₂`, `_2 r (θ₁ θ₂) = q² θ₁`: the twist is by the symmetrised pairing `2 · 1 = -2`,
not by the entry `-1` of the Cartan matrix. -/
theorem typeB2_der_word :
    der CartanDatum.typeB2 1 (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1) =
      (RatFunc.X : RatFunc ℚ) ^ 2 • ι (RatFunc ℚ) 0 := by
  have hp : CartanDatum.typeB2.pairing 1 0 = -2 := by decide
  rw [der_ι_mul_ι _ _ _ (by decide), hp]
  simp

/-- In type `A₂`, `(1 - q²) (θ₁, θ₁) = 1`. -/
theorem typeA_two_form_ι_ι :
    (1 - (RatFunc.X : RatFunc ℚ) ^ 2) *
      form (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0) (ι (RatFunc ℚ) 0) = 1 := by
  rw [form_ι_ι, if_pos rfl]
  have h := one_sub_sq_ne_zero (CartanDatum.typeA 2) 0
  have h0 : (CartanDatum.typeA 2).d 0 = 1 := rfl
  rw [h0, pow_one] at h ⊢
  exact mul_inv_cancel₀ h

/-- In type `B₂` the second simple root is long, `q_2 = q²`, and `(1 - q⁴) (θ₂, θ₂) = 1`. -/
theorem typeB2_form_ι_ι :
    (1 - (RatFunc.X : RatFunc ℚ) ^ 4) *
      form CartanDatum.typeB2 (ι (RatFunc ℚ) 1) (ι (RatFunc ℚ) 1) = 1 := by
  rw [form_ι_ι, if_pos rfl]
  have h := one_sub_sq_ne_zero CartanDatum.typeB2 1
  have h1 : CartanDatum.typeB2.d 1 = 2 := rfl
  have e : ((RatFunc.X : RatFunc ℚ) ^ 2) ^ 2 = RatFunc.X ^ 4 := by ring
  rw [h1, e] at h ⊢
  exact mul_inv_cancel₀ h

/-- In type `A₂`, `(1 - q²)² (θ₁ θ₂, θ₂ θ₁) = q`. -/
theorem typeA_two_form_swap_cleared :
    (1 - (RatFunc.X : RatFunc ℚ) ^ 2) ^ 2 *
      form (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1)
        (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) = RatFunc.X := by
  rw [typeA_two_form_swap]
  have h := one_sub_sq_ne_zero (CartanDatum.typeA 2) 0
  have h0 : (CartanDatum.typeA 2).d 0 = 1 := rfl
  rw [h0, pow_one] at h
  field_simp

/-- The bar involution is semilinear: it sends `q θ₁` to `q⁻¹ θ₁`. -/
theorem bar_X_smul_ι :
    bar ((RatFunc.X : RatFunc ℚ) • ι (RatFunc ℚ) (0 : Fin 2)) =
      (RatFunc.X : RatFunc ℚ)⁻¹ • ι (RatFunc ℚ) (0 : Fin 2) := by
  rw [bar_smul, bar_ι, ratFuncBar_X]

/-! ### Values on the powers of a generator -/

/-- `τ_i (θ_i^n) = q^(-n (i·i)) θ_i^n`. -/
theorem twist_ι_pow (i : I) (n : ℕ) : twist C i (ι (RatFunc ℚ) i ^ n) =
    ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ) * C.pairing i i)) • ι (RatFunc ℚ) i ^ n := by
  rw [map_pow, twist_ι, smul_pow, ← zpow_natCast, ← zpow_mul]
  congr 2
  ring

/-- `_i r (θ_i^(n+1)) = (1 + q^(-i·i) + ⋯ + q^(-n (i·i))) θ_i^n`: the skew derivation sends a
power of the generator to a quantum integer times the preceding power. -/
theorem der_ι_pow (i : I) (n : ℕ) : der C i (ι (RatFunc ℚ) i ^ (n + 1)) =
    (∑ k ∈ Finset.range (n + 1), (RatFunc.X : RatFunc ℚ) ^ (-(k : ℤ) * C.pairing i i)) •
      ι (RatFunc ℚ) i ^ n := by
  classical
  induction n with
  | zero => simp [der_ι]
  | succ n ih =>
    rw [pow_succ', der_ι_mul, if_pos rfl, ih, mul_smul_comm, ← pow_succ', smul_smul,
      Finset.sum_range_succ' _ (n + 1), add_smul, Finset.mul_sum]
    simp only [Nat.cast_zero, neg_zero, zero_mul, zpow_zero, one_smul, Nat.cast_add, Nat.cast_one]
    rw [add_comm]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← zpow_add₀ RatFunc.X_ne_zero]
    congr 1
    ring

/-- `r_i (θ_i^(n+1)) = (1 + q^(-i·i) + ⋯ + q^(-n (i·i))) θ_i^n`. -/
theorem derRight_ι_pow (i : I) (n : ℕ) : derRight C i (ι (RatFunc ℚ) i ^ (n + 1)) =
    (∑ k ∈ Finset.range (n + 1), (RatFunc.X : RatFunc ℚ) ^ (-(k : ℤ) * C.pairing i i)) •
      ι (RatFunc ℚ) i ^ n := by
  classical
  induction n with
  | zero => simp [derRight_ι]
  | succ n ih =>
    rw [pow_succ', derRight_ι_mul, if_pos rfl, ih, mul_smul_comm, ← pow_succ', twist_ι_pow,
      Finset.sum_range_succ _ (n + 1), add_smul, add_comm]

/-- In type `B₂`, for the long root, `r_2 (θ₂³) = (1 + q⁻⁴ + q⁻⁸) θ₂²`: the quantum integer is
taken at `q_2² = q⁴`. -/
theorem typeB2_derRight_ι_pow :
    derRight CartanDatum.typeB2 1 (ι (RatFunc ℚ) 1 ^ 3) =
      (1 + ((RatFunc.X : RatFunc ℚ) ^ 4)⁻¹ + ((RatFunc.X : RatFunc ℚ) ^ 8)⁻¹) •
        ι (RatFunc ℚ) 1 ^ 2 := by
  have hp : CartanDatum.typeB2.pairing 1 1 = 4 := by decide
  rw [derRight_ι_pow, hp]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, neg_zero,
    zero_mul, zpow_zero, Nat.cast_one, Nat.cast_ofNat]
  norm_num [zpow_neg]

/-! ### Orthogonal simple roots -/

/-- For `i ≠ j` with `i · j = 0` the commutator `θ_i θ_j - θ_j θ_i` is killed by every `_k r`. -/
theorem der_commutator {i j : I} (h : j ≠ i) (h0 : C.pairing i j = 0) (k : I) :
    der C k (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j - ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) = 0 := by
  classical
  have h0' : C.pairing j i = 0 := by
    rw [← h0]
    exact (C.symm i j).symm
  rw [map_sub, der_ι_mul, der_ι_mul, der_ι, der_ι]
  by_cases hi : i = k
  · subst hi
    simp [h, h0]
  · by_cases hj : j = k
    · subst hj
      simp [hi, h0']
    · simp [hi, hj]

/-- For `i ≠ j` with `i · j = 0` the commutator `θ_i θ_j - θ_j θ_i` is orthogonal to everything:
it lies in the radical of the form. -/
theorem form_commutator_eq_zero {i j : I} (h : j ≠ i) (h0 : C.pairing i j = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) :
    form C y (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j - ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) = 0 := by
  refine form_eq_zero_of_der_eq_zero C ?_ (der_commutator C h h0) y
  simp [FreeAlgebra.algebraMapInv]

/-- In type `A₃` the first and the third simple roots are orthogonal, and the commutator
`θ₁ θ₃ - θ₃ θ₁` is orthogonal to everything. -/
theorem typeA_three_form_commutator (y : FreeAlgebra (RatFunc ℚ) (Fin 3)) :
    form (CartanDatum.typeA 3) y
      (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 2 - ι (RatFunc ℚ) 2 * ι (RatFunc ℚ) 0) = 0 :=
  form_commutator_eq_zero _ (by decide) (by decide) y

/-- In type `A₃` the monomial `θ₁ θ₃` is not orthogonal to everything:
`(1 - q²)² (θ₁ θ₃, θ₁ θ₃) = 1`. -/
theorem typeA_three_form_ι_mul_ι :
    (1 - (RatFunc.X : RatFunc ℚ) ^ 2) ^ 2 *
      form (CartanDatum.typeA 3) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 2)
        (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 2) = 1 := by
  rw [form_ι_mul_ι_self _ _ _ (by decide)]
  have h := one_sub_sq_ne_zero (CartanDatum.typeA 3) 0
  have h0 : (CartanDatum.typeA 3).d 0 = 1 := rfl
  have h2 : (CartanDatum.typeA 3).d 2 = 1 := rfl
  rw [h0, pow_one] at h
  rw [h0, h2, pow_one]
  field_simp

/-! ### Powers of a generator are not in the radical -/

/-- The quantum integer `1 + q^(-i·i) + ⋯ + q^(-n (i·i))` is not zero. -/
theorem sum_zpow_pairing_ne_zero (i : I) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (RatFunc.X : RatFunc ℚ) ^ (-(k : ℤ) * C.pairing i i)) ≠ 0 := by
  have hp : C.pairing i i = ((2 * C.d i : ℕ) : ℤ) := by
    rw [CartanDatum.pairing, C.cartan_diag]
    push_cast
    ring
  have ht : ∀ k : ℕ, (RatFunc.X : RatFunc ℚ) ^ (-(k : ℤ) * C.pairing i i) =
      (((RatFunc.X : RatFunc ℚ) ^ (2 * C.d i))⁻¹) ^ k := by
    intro k
    rw [hp, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
    congr 1
    push_cast
    ring
  intro h0
  rw [Finset.sum_congr rfl fun k _ => ht k] at h0
  have h1 := mul_geom_sum (((RatFunc.X : RatFunc ℚ) ^ (2 * C.d i))⁻¹) (n + 1)
  rw [h0, mul_zero, eq_comm, sub_eq_zero, inv_pow, inv_eq_one, ← pow_mul] at h1
  exact X_pow_ne_one (Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero (C.d_pos i).ne')
    (Nat.succ_ne_zero n)) h1

/-- `(θ_i^n, θ_i^n)` is the product over `s < n` of
`(1 + q^(-i·i) + ⋯ + q^(-s (i·i))) (1 - q_i²)⁻¹`. -/
theorem form_ι_pow_self (i : I) (n : ℕ) :
    form C (ι (RatFunc ℚ) i ^ n) (ι (RatFunc ℚ) i ^ n) =
      ∏ s ∈ Finset.range n,
        ((∑ k ∈ Finset.range (s + 1), (RatFunc.X : RatFunc ℚ) ^ (-(k : ℤ) * C.pairing i i)) *
          (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) := by
  induction n with
  | zero => rw [pow_zero, form_one_one, Finset.prod_range_zero]
  | succ n ih =>
    have h := form_ι_mul C i (ι (RatFunc ℚ) i ^ n) (ι (RatFunc ℚ) i ^ (n + 1))
    rw [← pow_succ', der_ι_pow, map_smul, smul_eq_mul, ih] at h
    rw [h, Finset.prod_range_succ]
    ring

/-- No power of a generator lies in the radical of the form: `(θ_i^n, θ_i^n) ≠ 0`. -/
theorem form_ι_pow_self_ne_zero (i : I) (n : ℕ) :
    form C (ι (RatFunc ℚ) i ^ n) (ι (RatFunc ℚ) i ^ n) ≠ 0 := by
  rw [form_ι_pow_self, Finset.prod_ne_zero_iff]
  intro s _
  exact mul_ne_zero (sum_zpow_pairing_ne_zero C i s) (inv_ne_zero (one_sub_sq_ne_zero C i))

/-! ### The kernel criterion -/

/-- The kernel criterion for the radical of the form: an element lies in the radical exactly
when its constant term vanishes and every `_i r` maps it into the radical. -/
theorem forall_form_eq_zero_iff (x : FreeAlgebra (RatFunc ℚ) I) :
    (∀ y, form C x y = 0) ↔
      FreeAlgebra.algebraMapInv x = 0 ∧ ∀ i y, form C (der C i x) y = 0 := by
  constructor
  · intro hx
    refine ⟨?_, fun i y => form_der_eq_zero C i hx y⟩
    rw [← form_one, form_symm]
    exact hx 1
  · rintro ⟨h0, h⟩ y
    rw [form_symm]
    induction y using induction_word with
    | hw w =>
      cases w with
      | nil => rw [word_nil, form_one, h0]
      | cons k w => rw [word_cons, form_ι_mul, form_symm, h k, mul_zero]
    | hadd a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | hsmul c a ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-! ### Uniqueness -/

/-- Lusztig's form is the only bilinear form `B` on `'f` with `B (1, y)` the constant term of
`y` and `B (θ_i x, y) = (1 - q_i²)⁻¹ B (x, _i r (y))`. -/
theorem eq_form_of_recursion
    (B : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      RatFunc ℚ)
    (h1 : ∀ y, B 1 y = FreeAlgebra.algebraMapInv y)
    (hι : ∀ (i : I) (x y : FreeAlgebra (RatFunc ℚ) I), B (ι (RatFunc ℚ) i * x) y =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * B x (der C i y)) :
    B = form C := by
  refine linearMap_ext_word fun w => ?_
  ext y
  induction w generalizing y with
  | nil => rw [word_nil, h1, form_one]
  | cons k w ih => rw [word_cons, hι, ih, form_ι_mul]

/-! ### The quantum Serre element of any Cartan datum -/

/-- For `i · i = 2` and `i · j = -1`, in any Cartan datum, the quantum Serre element
`(q + q⁻¹) θ_i θ_j θ_i - θ_i² θ_j - θ_j θ_i²` is killed by every `_k r`. -/
theorem der_serre (i j : I) (hi : C.pairing i i = 2) (hij : C.pairing i j = -1) (k : I) :
    der C k (((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
        (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) -
      ι (RatFunc ℚ) i * ι (RatFunc ℚ) i * ι (RatFunc ℚ) j -
      ι (RatFunc ℚ) j * ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) = 0 := by
  classical
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hji : C.pairing j i = -1 := by
    rw [← hij]
    exact (C.symm i j).symm
  have hne : j ≠ i := by
    rintro rfl
    rw [hi] at hij
    exact absurd hij (by norm_num)
  have e1 : (RatFunc.X : RatFunc ℚ) ^ (-(-1 : ℤ)) = RatFunc.X := by simp
  have e2 : (RatFunc.X : RatFunc ℚ) ^ (-(2 : ℤ)) = (RatFunc.X : RatFunc ℚ)⁻¹ ^ 2 := by
    rw [zpow_neg, zpow_ofNat, inv_pow]
  by_cases hk : k = i
  · subst hk
    simp only [map_sub, map_smul, mul_assoc, der_ι_mul, der_ι, hi, hij, hne, if_true, if_false,
      mul_one, mul_zero, smul_zero, add_zero, zero_add, e1, e2]
    have c1 : ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) *
        ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2 * RatFunc.X) - (1 + (RatFunc.X : RatFunc ℚ)⁻¹ ^ 2) = 0 := by
      field_simp
      ring
    have c2 : ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) -
        (RatFunc.X : RatFunc ℚ) * (1 + (RatFunc.X : RatFunc ℚ)⁻¹ ^ 2) = 0 := by
      field_simp
      ring
    calc _ = (((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) *
            ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2 * RatFunc.X) - (1 + (RatFunc.X : RatFunc ℚ)⁻¹ ^ 2)) •
              (ι (RatFunc ℚ) k * ι (RatFunc ℚ) j) +
          (((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) -
            (RatFunc.X : RatFunc ℚ) * (1 + (RatFunc.X : RatFunc ℚ)⁻¹ ^ 2)) •
              (ι (RatFunc ℚ) j * ι (RatFunc ℚ) k) := by
          simp only [mul_smul_comm, mul_add, smul_add, smul_smul, add_smul, sub_smul, one_smul,
            mul_one]
          abel
      _ = 0 := by rw [c1, c2, zero_smul, zero_smul, add_zero]
  · by_cases hkj : k = j
    · subst hkj
      have hne' : i ≠ k := fun h => hne h.symm
      simp only [map_sub, map_smul, mul_assoc, der_ι_mul, der_ι, hji, hne', if_true, if_false,
        mul_one, mul_zero, smul_zero, add_zero, zero_add, e1]
      have c1 : ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) * RatFunc.X -
          RatFunc.X * RatFunc.X - 1 = 0 := by
        field_simp
        ring
      calc _ = (((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) * RatFunc.X -
              RatFunc.X * RatFunc.X - 1) • (ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) := by
            simp only [mul_smul_comm, smul_smul, sub_smul, one_smul]
        _ = 0 := by rw [c1, zero_smul]
    · have h1 : i ≠ k := fun h => hk h.symm
      have h2 : j ≠ k := fun h => hkj h.symm
      simp only [map_sub, map_smul, mul_assoc, der_ι_mul, der_ι, h1, h2, if_false, mul_zero,
        smul_zero, add_zero, sub_zero]

/-- For `i · i = 2` and `i · j = -1`, in any Cartan datum, the quantum Serre element
`(q + q⁻¹) θ_i θ_j θ_i - θ_i² θ_j - θ_j θ_i²` lies in the radical of the form. -/
theorem form_serre_eq_zero (i j : I) (hi : C.pairing i i = 2) (hij : C.pairing i j = -1)
    (y : FreeAlgebra (RatFunc ℚ) I) :
    form C y (((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
        (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) -
      ι (RatFunc ℚ) i * ι (RatFunc ℚ) i * ι (RatFunc ℚ) j -
      ι (RatFunc ℚ) j * ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) = 0 := by
  refine form_eq_zero_of_der_eq_zero C ?_ (der_serre C i j hi hij) y
  simp [FreeAlgebra.algebraMapInv]

/-! ### Uniqueness of the bar involution -/

/-- The bar involution is the only ring endomorphism of `'f` that fixes the generators and acts
on the scalars by the bar involution of `ℚ(q)`. -/
theorem eq_bar_of_ι_of_algebraMap
    (f : FreeAlgebra (RatFunc ℚ) I →+* FreeAlgebra (RatFunc ℚ) I)
    (hι : ∀ i : I, f (ι (RatFunc ℚ) i) = ι (RatFunc ℚ) i)
    (hs : ∀ a : RatFunc ℚ, f (algebraMap (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) a) =
      algebraMap (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (ratFuncBar a)) :
    f = bar := by
  refine RingHom.ext fun x => ?_
  induction x using induction_word with
  | hw w =>
    rw [bar_word]
    induction w with
    | nil => rw [word_nil, map_one]
    | cons k w ih => rw [word_cons, map_mul, hι, ih]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsmul c a ha => rw [bar_smul, Algebra.smul_def, map_mul, hs, ha, Algebra.smul_def]

/-- The bar involution is not `ℚ(q)`-linear: it does not commute with multiplication by `q`. -/
theorem bar_X_smul_ι_ne :
    bar ((RatFunc.X : RatFunc ℚ) • ι (RatFunc ℚ) (0 : Fin 2)) ≠
      (RatFunc.X : RatFunc ℚ) • bar (ι (RatFunc ℚ) (0 : Fin 2)) := by
  rw [bar_X_smul_ι, bar_ι]
  intro h
  have h2 := congrArg (form (CartanDatum.typeA 2) (ι (RatFunc ℚ) (0 : Fin 2))) h
  rw [map_smul, map_smul, form_ι_ι, if_pos rfl, smul_eq_mul, smul_eq_mul] at h2
  have h3 := mul_right_cancel₀ (inv_ne_zero (one_sub_sq_ne_zero (CartanDatum.typeA 2) 0)) h2
  have h4 : (RatFunc.X : RatFunc ℚ) ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 1 [← h3]
    exact inv_mul_cancel₀ RatFunc.X_ne_zero
  exact X_pow_ne_one two_ne_zero h4

/-! ### The kernel criterion for the right derivations -/

/-- An element without constant term that is killed by every `r_i` is orthogonal to
everything. -/
theorem form_eq_zero_of_derRight_eq_zero {x : FreeAlgebra (RatFunc ℚ) I}
    (h0 : FreeAlgebra.algebraMapInv x = 0) (h : ∀ i, derRight C i x = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) : form C y x = 0 := by
  induction y using induction_word with
  | hw w =>
    rcases List.eq_nil_or_concat w with rfl | ⟨u, k, rfl⟩
    · rw [word_nil, form_one, h0]
    · rw [List.concat_eq_append, word_append, word_cons, word_nil, mul_one, form_mul_ι, h k,
        map_zero, mul_zero]
  | hadd a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | hsmul c a ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- The kernel criterion with the right derivations: an element lies in the radical exactly when
its constant term vanishes and every `r_i` maps it into the radical. -/
theorem forall_form_eq_zero_iff_derRight (x : FreeAlgebra (RatFunc ℚ) I) :
    (∀ y, form C x y = 0) ↔
      FreeAlgebra.algebraMapInv x = 0 ∧ ∀ i y, form C (derRight C i x) y = 0 := by
  constructor
  · intro hx
    refine ⟨?_, fun i y => form_derRight_eq_zero C i hx y⟩
    rw [← form_one, form_symm]
    exact hx 1
  · rintro ⟨h0, h⟩ y
    rw [form_symm]
    induction y using induction_word with
    | hw w =>
      rcases List.eq_nil_or_concat w with rfl | ⟨u, k, rfl⟩
      · rw [word_nil, form_one, h0]
      · rw [List.concat_eq_append, word_append, word_cons, word_nil, mul_one, form_mul_ι,
          form_symm, h k, mul_zero]
    | hadd a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | hsmul c a ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- `r_i` kills the scalars. -/
theorem derRight_algebraMap (i : I) (a : RatFunc ℚ) :
    derRight C i (algebraMap (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) a) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, derRight_one, smul_zero]

/-- In the quotient of `'f` by the radical of the form the common kernel of the `r_i` consists
of the scalars: an element that every `r_i` maps into the radical differs from its constant term
by an element of the radical. -/
theorem form_sub_algebraMap_eq_zero_of_derRight {x : FreeAlgebra (RatFunc ℚ) I}
    (h : ∀ i y, form C (derRight C i x) y = 0) (y : FreeAlgebra (RatFunc ℚ) I) :
    form C (x - algebraMap (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
      (FreeAlgebra.algebraMapInv x)) y = 0 := by
  refine (forall_form_eq_zero_iff_derRight C _).mpr ⟨?_, fun i z => ?_⟩ y
  · rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  · rw [map_sub, derRight_algebraMap, sub_zero]
    exact h i z

/-! ### The descent to the quotient by the radical -/

/-- The form descends to the quotient of `'f` by its radical: its value does not change when
the two arguments are changed by elements of the radical. -/
theorem form_eq_of_sub_mem_radical {x x' y y' : FreeAlgebra (RatFunc ℚ) I}
    (hx : ∀ z, form C (x - x') z = 0) (hy : ∀ z, form C (y - y') z = 0) :
    form C x y = form C x' y' := by
  have h1 := hx y
  have h2 := hy x'
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1 h2
  rw [h1, form_symm C x' y, h2, form_symm]

section Comultiplication

open TensorProduct

/-! ### The two laws with the comultiplication -/

/-- Lusztig's comultiplication is determined by its recursion: there is exactly one linear map
`r : 'f → 'f ⊗ 'f` with `r (1) = 1 ⊗ 1` and `r (θ_i x) = (θ_i ⊗ 1) r (x) + (1 ⊗ θ_i) r (x)` for
the twisted product of `'f ⊗ 'f`, that is, the sum of the images of `r (x)` under
`x₁ ⊗ x₂ ↦ θ_i x₁ ⊗ x₂` and under `x₁ ⊗ x₂ ↦ τ_i (x₁) ⊗ θ_i x₂`. -/
theorem existsUnique_comul_recursion :
    ∃! r : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
        FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      r 1 = 1 ⊗ₜ[RatFunc ℚ] 1 ∧
      ∀ (i : I) (x : FreeAlgebra (RatFunc ℚ) I), r (ι (RatFunc ℚ) i * x) =
        TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id (r x) +
          TensorProduct.map (twist C i).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) (r x) := by
  let F : List I → FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I :=
    fun w => w.foldr (fun i t =>
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t +
        TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t) (1 ⊗ₜ[RatFunc ℚ] 1)
  let r : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I :=
    (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr (RatFunc ℚ)
      fun w => F (FreeMonoid.toList w)
  have hrw : ∀ w : List I, r (word w) = F w := by
    intro w
    have := (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr_basis (RatFunc ℚ)
      (fun w => F (FreeMonoid.toList w)) (FreeMonoid.ofList w)
    rw [basisFreeMonoid_eq_word] at this
    exact this
  refine ⟨r, ⟨?_, fun i x => ?_⟩, ?_⟩
  · rw [← word_nil, hrw]
    rfl
  · induction x using induction_word with
    | hw w =>
      rw [← word_cons, hrw, hrw]
      rfl
    | hadd x y hx hy =>
      rw [mul_add, map_add, hx, hy, map_add, map_add, map_add]
      abel
    | hsmul a x hx =>
      rw [mul_smul_comm, map_smul, hx, map_smul, map_smul, map_smul, smul_add]
  · rintro r' ⟨h1, hι⟩
    refine linearMap_ext_word fun w => ?_
    induction w with
    | nil => rw [word_nil, h1, ← word_nil, hrw]; rfl
    | cons i w ih =>
      rw [word_cons, hι, ih, ← word_cons, hrw, hrw]
      rfl

/-- A linear map `r : 'f → 'f ⊗ 'f` with `r (1) = 1 ⊗ 1` and
`r (θ_i x) = (θ_i ⊗ 1) r (x) + (1 ⊗ θ_i) r (x)` for the twisted product of `'f ⊗ 'f` has
`r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i`. -/
theorem comul_ι_of_recursion
    (r : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
    (hr1 : r 1 = 1 ⊗ₜ[RatFunc ℚ] 1)
    (hrι : ∀ (i : I) (x : FreeAlgebra (RatFunc ℚ) I), r (ι (RatFunc ℚ) i * x) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id (r x) +
        TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) (r x))
    (i : I) : r (ι (RatFunc ℚ) i) =
      ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] 1 + 1 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i := by
  have h := hrι i 1
  rw [mul_one, hr1] at h
  rw [h]
  simp

/-- The first law of the form with Lusztig's comultiplication `r`, the linear map
`'f → 'f ⊗ 'f` with `r (1) = 1 ⊗ 1` and `r (θ_i x) = (θ_i ⊗ 1) r (x) + (1 ⊗ θ_i) r (x)` for the
twisted product (the sum of the images of `r (x)` under `x₁ ⊗ x₂ ↦ θ_i x₁ ⊗ x₂` and under
`x₁ ⊗ x₂ ↦ τ_i (x₁) ⊗ θ_i x₂`): `(x, y z) = (r (x), y ⊗ z)`, where the pairing of `x₁ ⊗ x₂`
with `y ⊗ z` is `(x₁, y) (x₂, z)`. -/
theorem form_mul_eq_of_comul
    (r : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
    (hr1 : r 1 = 1 ⊗ₜ[RatFunc ℚ] 1)
    (hrι : ∀ (i : I) (x : FreeAlgebra (RatFunc ℚ) I), r (ι (RatFunc ℚ) i * x) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id (r x) +
        TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) (r x))
    (x y z : FreeAlgebra (RatFunc ℚ) I) :
    form C x (y * z) = LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (form C y) (form C z) (r x)) := by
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
    | nil => simp [word_nil, hr1, form_apply_one]
    | cons i w ih =>
      rw [word_cons, hrι, map_add, map_add, h1, h2, ← ih, ← ih, form_ι_mul, der_mul,
        map_add, mul_add]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The second law of the form with Lusztig's comultiplication `r` (given by its recursion as in
`form_mul_eq_of_comul`): `(x x', y) = (x ⊗ x', r (y))`. -/
theorem form_mul_eq_of_comul'
    (r : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
    (hr1 : r 1 = 1 ⊗ₜ[RatFunc ℚ] 1)
    (hrι : ∀ (i : I) (x : FreeAlgebra (RatFunc ℚ) I), r (ι (RatFunc ℚ) i * x) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id (r x) +
        TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) (r x))
    (x x' y : FreeAlgebra (RatFunc ℚ) I) :
    form C (x * x') y = LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (form C x) (form C x') (r y)) := by
  rw [form_symm, form_mul_eq_of_comul C r hr1 hrι]

/-- Lusztig's comultiplication exists and gives the two laws of the form: there is a linear map
`r : 'f → 'f ⊗ 'f` with `r (1) = 1 ⊗ 1` and `r (θ_i x) = (θ_i ⊗ 1) r (x) + (1 ⊗ θ_i) r (x)` for
the twisted product (the sum of the images of `r (x)` under `x₁ ⊗ x₂ ↦ θ_i x₁ ⊗ x₂` and under
`x₁ ⊗ x₂ ↦ τ_i (x₁) ⊗ θ_i x₂`) such that `(x, y z) = (r (x), y ⊗ z)` and
`(x x', y) = (x ⊗ x', r (y))`, where the pairing of `x₁ ⊗ x₂` with `y ⊗ z` is `(x₁, y) (x₂, z)`. -/
theorem exists_comul_form_mul :
    ∃ r : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
        FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      r 1 = 1 ⊗ₜ[RatFunc ℚ] 1 ∧
      (∀ (i : I) (x : FreeAlgebra (RatFunc ℚ) I), r (ι (RatFunc ℚ) i * x) =
        TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id (r x) +
          TensorProduct.map (twist C i).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) (r x)) ∧
      (∀ x y z : FreeAlgebra (RatFunc ℚ) I, form C x (y * z) =
        LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
          (TensorProduct.map (form C y) (form C z) (r x))) ∧
      ∀ x x' y : FreeAlgebra (RatFunc ℚ) I, form C (x * x') y =
        LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
          (TensorProduct.map (form C x) (form C x') (r y)) := by
  obtain ⟨r, ⟨hr1, hrι⟩, -⟩ := existsUnique_comul_recursion C
  exact ⟨r, hr1, hrι, form_mul_eq_of_comul C r hr1 hrι, form_mul_eq_of_comul' C r hr1 hrι⟩

open Classical in
/-- Lusztig's form is the only bilinear form on `'f` with the four laws `(1, 1) = 1`,
`(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹`, `(x, y y') = (r (x), y ⊗ y')` and
`(x x', y) = (x ⊗ x', r (y))`, where `r` is Lusztig's comultiplication (given by its recursion
as in `form_mul_eq_of_comul`) and the pairing of `x₁ ⊗ x₂` with `y ⊗ y'` is `(x₁, y) (x₂, y')`. -/
theorem eq_form_of_four_laws
    (r : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
    (hr1 : r 1 = 1 ⊗ₜ[RatFunc ℚ] 1)
    (hrι : ∀ (i : I) (x : FreeAlgebra (RatFunc ℚ) I), r (ι (RatFunc ℚ) i * x) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id (r x) +
        TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) (r x))
    (B : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      RatFunc ℚ)
    (h11 : B 1 1 = 1)
    (hθ : ∀ i j, B (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) =
      if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ else 0)
    (hr : ∀ x y y', B x (y * y') = LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (B.flip y) (B.flip y') (r x)))
    (hl : ∀ x x' y, B (x * x') y = LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (B x) (B x') (r y))) : B = form C := by
  have hrθ := comul_ι_of_recursion C r hr1 hrι
  -- `(1, θ_j) = 0` and `(θ_i, 1) = 0`
  have h1θ : ∀ j, B 1 (ι (RatFunc ℚ) j) = 0 := by
    intro j
    have h := hl 1 1 (ι (RatFunc ℚ) j)
    rw [mul_one, hrθ, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, h11, mul_one, one_mul] at h
    exact left_eq_add.mp h
  have hθ1 : ∀ i, B (ι (RatFunc ℚ) i) 1 = 0 := by
    intro i
    have h := hr (ι (RatFunc ℚ) i) 1 1
    rw [mul_one, hrθ, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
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
        rw [word_cons, hr, hr1, TensorProduct.map_tmul, LinearMap.mul'_apply,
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
        rw [word_cons, hr, hrθ, map_add, map_add, TensorProduct.map_tmul,
          TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply,
          LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.flip_apply,
          LinearMap.flip_apply, h1θ, zero_mul, add_zero, hθ, h1, form_one, form_apply_ι_mul,
          der_ι]
        by_cases h : i = j
        · subst h
          simp only [if_true, form_one]
        · simp only [if_neg h, map_zero, LinearMap.zero_apply, mul_zero, zero_mul]
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul c a ha => simp only [map_smul, ha]
  refine linearMap_ext_word fun w => ?_
  induction w with
  | nil => exact LinearMap.ext fun y => by rw [word_nil, h1]
  | cons i w ih =>
    refine LinearMap.ext fun y => ?_
    have hi : B (ι (RatFunc ℚ) i) = form C (ι (RatFunc ℚ) i) := LinearMap.ext (h2 i)
    rw [word_cons, hl, hi, ih, ← form_mul_eq_of_comul' C r hr1 hrι]

end Comultiplication

/-! ### Uniqueness of the skew derivations -/

open Classical in
/-- `_i r` is the only linear map `D` on `'f` with `D (θ_j) = δ_ij` and
`D (x y) = D (x) y + τ_i (x) D (y)`. -/
theorem eq_der_of_leibniz (i : I)
    (D : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
    (hι : ∀ j, D (ι (RatFunc ℚ) j) = if j = i then 1 else 0)
    (hmul : ∀ x y, D (x * y) = D x * y + twist C i x * D y) : D = der C i := by
  have h1 : D 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, mul_one, map_one (twist C i), one_mul] at h
    exact left_eq_add.mp h
  refine linearMap_ext_word fun w => ?_
  induction w with
  | nil => rw [word_nil, h1, der_one]
  | cons j w ih =>
    rw [word_cons, hmul, hι, ih, der_ι_mul, twist_ι, smul_mul_assoc]
    split_ifs <;> simp

open Classical in
/-- `r_i` is the only linear map `D` on `'f` with `D (θ_j) = δ_ij` and
`D (x y) = D (x) τ_i (y) + x D (y)`. -/
theorem eq_derRight_of_leibniz (i : I)
    (D : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
    (hι : ∀ j, D (ι (RatFunc ℚ) j) = if j = i then 1 else 0)
    (hmul : ∀ x y, D (x * y) = D x * twist C i y + x * D y) : D = derRight C i := by
  have h1 : D 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, map_one (twist C i), mul_one, one_mul] at h
    exact left_eq_add.mp h
  refine linearMap_ext_word fun w => ?_
  induction w with
  | nil => rw [word_nil, h1, derRight_one]
  | cons j w ih =>
    rw [word_cons, hmul, hι, ih, derRight_ι_mul]
    split_ifs <;> simp

/-! ### The form on the quotient by the radical -/

/-- The form induced on the quotient of `'f` by the radical: on the quotient by the kernel of
`x ↦ (x, ·)` there is a bilinear form whose value on the classes of `x` and `y` is `(x, y)`, and
this form is nondegenerate. -/
theorem exists_form_quotient_radical :
    ∃ B : (FreeAlgebra (RatFunc ℚ) I ⧸ LinearMap.ker (form C)) →ₗ[RatFunc ℚ]
        (FreeAlgebra (RatFunc ℚ) I ⧸ LinearMap.ker (form C)) →ₗ[RatFunc ℚ] RatFunc ℚ,
      (∀ x y : FreeAlgebra (RatFunc ℚ) I,
        B (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = form C x y) ∧
      ∀ a, (∀ b, B a b = 0) → a = 0 := by
  let B₁ : (FreeAlgebra (RatFunc ℚ) I ⧸ LinearMap.ker (form C)) →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ :=
    (LinearMap.ker (form C)).liftQ (form C) le_rfl
  have hR : LinearMap.ker (form C) ≤ LinearMap.ker B₁.flip := by
    intro y hy
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun a => ?_
    induction a using Submodule.Quotient.induction_on with
    | _ x =>
      change form C x y = 0
      rw [form_symm]
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hy) x
  refine ⟨((LinearMap.ker (form C)).liftQ B₁.flip hR).flip, fun x y => rfl, fun a ha => ?_⟩
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    refine LinearMap.ext fun y => ?_
    exact ha (Submodule.Quotient.mk y)

/-! ### The right derivations of the quantum Serre element -/

/-- For `i · i = 2` and `i · j = -1`, in any Cartan datum, the quantum Serre element
`(q + q⁻¹) θ_i θ_j θ_i - θ_i² θ_j - θ_j θ_i²` is killed by every `r_k`. -/
theorem derRight_serre (i j : I) (hi : C.pairing i i = 2) (hij : C.pairing i j = -1) (k : I) :
    derRight C k (((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
        (ι (RatFunc ℚ) i * ι (RatFunc ℚ) j * ι (RatFunc ℚ) i) -
      ι (RatFunc ℚ) i * ι (RatFunc ℚ) i * ι (RatFunc ℚ) j -
      ι (RatFunc ℚ) j * ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) = 0 := by
  classical
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hji : C.pairing j i = -1 := by
    rw [← hij]
    exact (C.symm i j).symm
  have hne : j ≠ i := by
    rintro rfl
    rw [hi] at hij
    exact absurd hij (by norm_num)
  have e1 : (RatFunc.X : RatFunc ℚ) ^ (-(-1 : ℤ)) = RatFunc.X := by simp
  have e2 : (RatFunc.X : RatFunc ℚ) ^ (-(2 : ℤ)) = (RatFunc.X : RatFunc ℚ)⁻¹ ^ 2 := by
    rw [zpow_neg, zpow_ofNat, inv_pow]
  by_cases hk : k = i
  · subst hk
    simp only [map_sub, map_smul, mul_assoc, derRight_ι_mul, derRight_ι, map_mul, twist_ι, hi,
      hij, hne, if_true, if_false, mul_one, mul_zero, zero_add, add_zero, e1, e2]
    have c1 : ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) *
        ((RatFunc.X : RatFunc ℚ) * (RatFunc.X : RatFunc ℚ)⁻¹ ^ 2) -
          ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2 + 1) = 0 := by
      field_simp
      ring
    have c2 : ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) -
        ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2 * RatFunc.X + RatFunc.X) = 0 := by
      field_simp
      ring
    calc _ = (((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) *
            ((RatFunc.X : RatFunc ℚ) * (RatFunc.X : RatFunc ℚ)⁻¹ ^ 2) -
              ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2 + 1)) • (ι (RatFunc ℚ) j * ι (RatFunc ℚ) k) +
          (((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) -
            ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2 * RatFunc.X + RatFunc.X)) •
              (ι (RatFunc ℚ) k * ι (RatFunc ℚ) j) := by
          simp only [smul_mul_assoc, mul_smul_comm, mul_add]
          let _ : Algebra ℕ (RatFunc ℚ) := Semiring.toNatAlgebra
          let _ : Algebra ℤ (RatFunc ℚ) := Ring.toIntAlgebra _
          module
      _ = 0 := by rw [c1, c2, zero_smul, zero_smul, add_zero]
  · by_cases hkj : k = j
    · subst hkj
      have hne' : i ≠ k := fun h => hne h.symm
      simp only [map_sub, map_smul, mul_assoc, derRight_ι_mul, derRight_ι, map_mul, twist_ι, hji,
        hne', if_true, if_false, mul_one, mul_zero, zero_add, add_zero, e1]
      have c1 : ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) * RatFunc.X - 1 -
          RatFunc.X * RatFunc.X = 0 := by
        field_simp
        ring
      calc _ = (((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) * RatFunc.X - 1 -
              RatFunc.X * RatFunc.X) • (ι (RatFunc ℚ) i * ι (RatFunc ℚ) i) := by
            simp only [smul_mul_assoc, mul_smul_comm]
            let _ : Algebra ℕ (RatFunc ℚ) := Semiring.toNatAlgebra
            let _ : Algebra ℤ (RatFunc ℚ) := Ring.toIntAlgebra _
            module
        _ = 0 := by rw [c1, zero_smul]
    · have h1 : i ≠ k := fun h => hk h.symm
      have h2 : j ≠ k := fun h => hkj h.symm
      simp only [map_sub, map_smul, mul_assoc, derRight_ι_mul, derRight_ι, h1, h2, if_false,
        mul_zero, smul_zero, add_zero, sub_zero]

/-! ### Orthogonality of the weight spaces and further closed values -/

/-- The weight of `j :: w` is the weight of `w` plus the simple root of `j`. -/
theorem weight_cons (j : I) (w : List I) :
    weight (j :: w) = Finsupp.single j 1 + weight w := by
  simp [weight]

/-- A linear functional that vanishes on the monomials of weight `|w| - i` vanishes on
`_i r` of the monomial of `w`: the skew derivation lowers the weight by `i`. -/
theorem apply_derWord_eq_zero (i : I) (w : List I)
    (φ : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ)
    (h : ∀ v : List I, Finsupp.single i 1 + weight v = weight w → φ (word v) = 0) :
    φ (derWord C i w) = 0 := by
  classical
  induction w generalizing φ with
  | nil => exact map_zero φ
  | cons j w ih =>
    have h2 := ih (φ ∘ₗ LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) j)) fun v hv => by
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← word_cons]
      refine h _ ?_
      rw [weight_cons, weight_cons, add_left_comm, hv]
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h2
    change φ ((if j = i then word w else 0) +
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (ι (RatFunc ℚ) j * derWord C i w)) = 0
    rw [map_add, map_smul, h2, smul_zero, add_zero]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl]
      exact h w (weight_cons j w).symm
    · rw [if_neg hji, map_zero]

/-- Monomials of different weight are orthogonal for the form. -/
theorem form_word_eq_zero_of_weight_ne (u w : List I) (h : weight u ≠ weight w) :
    form C (word u) (word w) = 0 := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => exact absurd rfl h
    | cons k w => rw [word_nil, form_one, word_cons, algebraMapInv_ι_mul]
  | cons k u ih =>
    rw [word_cons, form_ι_mul, der_word, apply_derWord_eq_zero C k w _ ?_, mul_zero]
    intro v hv
    refine ih v fun huv => h ?_
    rw [weight_cons, huv, hv]

/-- `(1, θ_i) = 0`: the empty word pairs to zero with a generator. -/
theorem typeA_two_form_one_ι :
    form (CartanDatum.typeA 2) 1 (ι (RatFunc ℚ) 0) = 0 := by
  rw [form_one]
  simp [FreeAlgebra.algebraMapInv]

/-- In type `B₂`, `(1 - q²) (1 - q⁴) (θ₁ θ₂, θ₂ θ₁) = q²`: the exponent is the symmetrised
pairing `-i·j = 2` and the two normalisations are those of the short and of the long root. -/
theorem typeB2_form_swap_cleared :
    (1 - (RatFunc.X : RatFunc ℚ) ^ 2) * (1 - (RatFunc.X : RatFunc ℚ) ^ 4) *
      form CartanDatum.typeB2 (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1)
        (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) = (RatFunc.X : RatFunc ℚ) ^ 2 := by
  have hp : CartanDatum.typeB2.pairing 0 1 = -2 := by decide
  have hd0 : CartanDatum.typeB2.d 0 = 1 := rfl
  have hd1 : CartanDatum.typeB2.d 1 = 2 := rfl
  have n0 := one_sub_sq_ne_zero CartanDatum.typeB2 0
  have n1 := one_sub_sq_ne_zero CartanDatum.typeB2 1
  rw [hd0, pow_one] at n0
  rw [hd1, ← pow_mul] at n1
  rw [form_ι_mul_ι_swap _ _ _ (by decide), hp, hd0, hd1, pow_one, ← pow_mul, neg_neg, zpow_ofNat]
  field_simp

/-- In type `A₂`, `(1 - q²)³ (θ₁² θ₂, θ₂ θ₁²) = 1 + q²`. -/
theorem typeA_two_form_three_cleared :
    (1 - (RatFunc.X : RatFunc ℚ) ^ 2) ^ 3 *
      form (CartanDatum.typeA 2)
        (ι (RatFunc ℚ) 0 * (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1))
        (ι (RatFunc ℚ) 1 * (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 0)) =
      1 + (RatFunc.X : RatFunc ℚ) ^ 2 := by
  classical
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have hd0 : (CartanDatum.typeA 2).d 0 = 1 := rfl
  have hd1 : (CartanDatum.typeA 2).d 1 = 1 := rfl
  have e1 : (RatFunc.X : RatFunc ℚ) ^ (-(-1 : ℤ)) = RatFunc.X := by simp
  have e2 : (RatFunc.X : RatFunc ℚ) ^ (-(2 : ℤ)) = (RatFunc.X ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
  have n0 := one_sub_sq_ne_zero (CartanDatum.typeA 2) 0
  rw [hd0, pow_one] at n0
  rw [form_ι_mul, der_ι_mul, if_neg (by decide), zero_add, typeA_two_pairing, e1, der_ι_mul,
    if_pos rfl, der_ι, if_pos rfl, mul_one, typeA_two_pairing_self, e2, mul_add, mul_smul_comm,
    map_smul, map_add, map_smul, typeA_two_form_swap, hd0, pow_one, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- In type `A₂` the Gram determinant of `θ₁ θ₂, θ₂ θ₁` is `(1 - q²)⁻³`; in particular the form
is nondegenerate on the weight space of `α₁ + α₂`. -/
theorem typeA_two_gram_det :
    form (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1)
          (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1) *
        form (CartanDatum.typeA 2) (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0)
          (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) -
      form (CartanDatum.typeA 2) (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1)
          (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0) *
        form (CartanDatum.typeA 2) (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0)
          (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1) =
      ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) ^ 3 := by
  have hd0 : (CartanDatum.typeA 2).d 0 = 1 := rfl
  have hd1 : (CartanDatum.typeA 2).d 1 = 1 := rfl
  have n0 := one_sub_sq_ne_zero (CartanDatum.typeA 2) 0
  rw [hd0, pow_one] at n0
  rw [form_symm (CartanDatum.typeA 2) (ι (RatFunc ℚ) 1 * ι (RatFunc ℚ) 0)
      (ι (RatFunc ℚ) 0 * ι (RatFunc ℚ) 1), typeA_two_form_swap,
    form_ι_mul_ι_self _ _ _ (by decide), form_ι_mul_ι_self _ _ _ (by decide), hd0, hd1, pow_one]
  field_simp

end QuantumGroup.LusztigFormSanity
