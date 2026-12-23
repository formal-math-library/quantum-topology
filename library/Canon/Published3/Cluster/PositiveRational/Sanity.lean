/-
Tests for positive rational functions on a split torus, given on points.
-/
import Canon.Published3.Cluster.PositiveRational
import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for positive rational functions

* The coordinates and the number `1` are positive rational functions, and so are sums, products and
  quotients of positive rational functions.
* The example `x² - x + 1 = (x³ + 1) / (x + 1)` of Fock and Goncharov.
* A positive rational function has positive values at the points with positive real coordinates, so
  `x - y` and `0` are none.
* The converse fails: `(x - y)² + z²` has positive values there and is no positive rational
  function.
* At a generic point the value of a positive rational function is a positive fraction of Laurent
  polynomials, `AlgebraicGeometry.IsPositiveFraction`.
-/

namespace Published3.PositiveRationalSanity

open MvPolynomial

variable {I : Type*}

/-- The coordinates are positive rational functions. -/
theorem isPositiveRational_coordinate (i : I) : IsPositiveRational fun K _ (x : I → K) => x i :=
  ⟨X i, 1, X_ne_zero i, one_ne_zero, fun K _ _ x _ _ => by simp⟩

/-- A sum of polynomials with coefficients in the natural numbers vanishes only if both do. -/
theorem add_ne_zero_of_left {a : MvPolynomial I ℕ} (ha : a ≠ 0) (b : MvPolynomial I ℕ) :
    a + b ≠ 0 := fun h => ha <| by
  ext m
  have h' := congrArg (coeff m) h
  rw [coeff_add, coeff_zero, Nat.add_eq_zero_iff] at h'
  rw [h'.1, coeff_zero]

/-- The sum of two positive rational functions is one. -/
theorem isPositiveRational_add {f g : ∀ (K : Type) [Field K], (I → K) → K}
    (hf : IsPositiveRational f) (hg : IsPositiveRational g) :
    IsPositiveRational fun K _ x => f K x + g K x := by
  obtain ⟨a, b, ha, hb, h⟩ := hf
  obtain ⟨c, d, hc, hd, h'⟩ := hg
  refine ⟨a * d + c * b, b * d, add_ne_zero_of_left (mul_ne_zero ha hd) _, mul_ne_zero hb hd,
    fun K _ _ x hx hbd => ?_⟩
  rw [map_mul] at hbd
  have h1 := left_ne_zero_of_mul hbd
  have h2 := right_ne_zero_of_mul hbd
  beta_reduce
  rw [h K x hx h1, h' K x hx h2, map_add, map_mul, map_mul, map_mul]
  field_simp

/-- The product of two positive rational functions is one. -/
theorem isPositiveRational_mul {f g : ∀ (K : Type) [Field K], (I → K) → K}
    (hf : IsPositiveRational f) (hg : IsPositiveRational g) :
    IsPositiveRational fun K _ x => f K x * g K x := by
  obtain ⟨a, b, ha, hb, h⟩ := hf
  obtain ⟨c, d, hc, hd, h'⟩ := hg
  refine ⟨a * c, b * d, mul_ne_zero ha hc, mul_ne_zero hb hd, fun K _ _ x hx hbd => ?_⟩
  rw [map_mul] at hbd
  beta_reduce
  rw [h K x hx (left_ne_zero_of_mul hbd), h' K x hx (right_ne_zero_of_mul hbd), map_mul, map_mul,
    div_mul_div_comm]

/-- The inverse of a positive rational function is one. -/
theorem isPositiveRational_inv {f : ∀ (K : Type) [Field K], (I → K) → K}
    (hf : IsPositiveRational f) : IsPositiveRational fun K _ x => (f K x)⁻¹ := by
  obtain ⟨a, b, ha, hb, h⟩ := hf
  refine ⟨b * b, a * b, mul_ne_zero hb hb, mul_ne_zero ha hb, fun K _ _ x hx hab => ?_⟩
  rw [map_mul] at hab
  have h1 := left_ne_zero_of_mul hab
  have h2 := right_ne_zero_of_mul hab
  beta_reduce
  rw [h K x hx h2, map_mul, map_mul]
  field_simp

/-- The function `x² - x + 1` is positive, as it is `(x³ + 1) / (x + 1)`. -/
theorem isPositiveRational_sq_sub_add :
    IsPositiveRational fun K _ (x : Unit → K) => x () ^ 2 - x () + 1 := by
  refine ⟨X () ^ 3 + 1, X () + 1, add_ne_zero_of_left (pow_ne_zero _ (X_ne_zero _)) _,
    add_ne_zero_of_left (X_ne_zero _) _, fun K _ _ x _ hb => ?_⟩
  simp only [map_add, map_pow, aeval_X, map_one] at hb ⊢
  field_simp
  ring

/-- A non-zero polynomial with coefficients in the natural numbers has positive values at the points
with positive real coordinates. -/
theorem aeval_pos {a : MvPolynomial I ℕ} (ha : a ≠ 0) {x : I → ℝ} (hx : ∀ i, 0 < x i) :
    0 < aeval x a := by
  rw [aeval_def, eval₂_eq]
  obtain ⟨m, hm⟩ := support_nonempty.2 ha
  refine Finset.sum_pos (fun m hm => mul_pos ?_ (Finset.prod_pos fun i _ => pow_pos (hx i) _))
    ⟨m, hm⟩
  rw [eq_natCast, Nat.cast_pos]
  exact Nat.pos_of_ne_zero (mem_support_iff.1 hm)

/-- A positive rational function has positive values at the points with positive real coordinates.
-/
theorem pos_of_isPositiveRational {f : ∀ (K : Type) [Field K], (I → K) → K}
    (hf : IsPositiveRational f) {x : I → ℝ} (hx : ∀ i, 0 < x i) : 0 < f ℝ x := by
  obtain ⟨a, b, ha, hb, h⟩ := hf
  rw [h ℝ x (fun i => (hx i).ne') (aeval_pos hb hx).ne']
  exact div_pos (aeval_pos ha hx) (aeval_pos hb hx)

/-- The difference of two coordinates is no positive rational function. -/
theorem not_isPositiveRational_sub :
    ¬ IsPositiveRational fun K _ (x : Fin 2 → K) => x 0 - x 1 := fun h => by
  have := pos_of_isPositiveRational h (x := fun _ => 1) fun _ => one_pos
  simp at this

/-- The function `0` is no positive rational function. -/
theorem not_isPositiveRational_zero : ¬ IsPositiveRational fun K _ (_ : I → K) => 0 := fun h =>
  lt_irrefl _ (pos_of_isPositiveRational h (x := fun _ => 1) fun _ => one_pos)

/-- Doubling the second of three coordinates multiplies the value of a polynomial with coefficients
in the natural numbers by at least `1` and by a bounded factor. -/
theorem aeval_two_le (a : MvPolynomial (Fin 3) ℕ) {t : ℝ} (ht : 0 < t) :
    aeval (![1, 1, t] : Fin 3 → ℝ) a ≤ aeval (![1, 2, t] : Fin 3 → ℝ) a ∧
      aeval (![1, 2, t] : Fin 3 → ℝ) a ≤
        2 ^ a.totalDegree * aeval (![1, 1, t] : Fin 3 → ℝ) a := by
  have h : ∀ s : ℝ, aeval (![1, s, t] : Fin 3 → ℝ) a =
      ∑ m ∈ a.support, ((coeff m a : ℕ) : ℝ) * (s ^ m 1 * t ^ m 2) := fun s => by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    simp
  rw [h, h, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun m hm => ?_
  · have h1 : (1 : ℝ) ^ m 1 ≤ 2 ^ m 1 := pow_le_pow_left₀ zero_le_one one_le_two _
    gcongr
  · have h0 : m 1 ≤ a.totalDegree := (Finsupp.le_degree 1 m).trans (le_totalDegree hm)
    have h1 : (2 : ℝ) ^ m 1 ≤ 2 ^ a.totalDegree := pow_le_pow_right₀ one_le_two h0
    calc ((coeff m a : ℕ) : ℝ) * (2 ^ m 1 * t ^ m 2)
        = 2 ^ m 1 * (((coeff m a : ℕ) : ℝ) * t ^ m 2) := by ring
      _ ≤ 2 ^ a.totalDegree * (((coeff m a : ℕ) : ℝ) * t ^ m 2) := by gcongr
      _ = 2 ^ a.totalDegree * (((coeff m a : ℕ) : ℝ) * (1 ^ m 1 * t ^ m 2)) := by
        rw [one_pow, one_mul]

/-- The function `(x - y)² + z²` has positive values at the points with positive real coordinates,
but it is no positive rational function. -/
theorem not_isPositiveRational_sq_add_sq :
    (∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) → 0 < (x 0 - x 1) ^ 2 + x 2 ^ 2) ∧
      ¬ IsPositiveRational fun K _ (x : Fin 3 → K) => (x 0 - x 1) ^ 2 + x 2 ^ 2 := by
  refine ⟨fun x hx => by have := hx 2; positivity, ?_⟩
  rintro ⟨a, b, -, hb, h⟩
  have ht : (0 : ℝ) < 1 / 2 ^ a.totalDegree := by positivity
  set t : ℝ := 1 / 2 ^ a.totalDegree with htd
  have hp : ∀ i, (0 : ℝ) < (![1, 1, t] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> simp [ht]
  have hq : ∀ i, (0 : ℝ) < (![1, 2, t] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> simp [ht]
  have bp := aeval_pos hb hp
  have bq := aeval_pos hb hq
  have e1 := h ℝ _ (fun i => (hp i).ne') bp.ne'
  have e2 := h ℝ _ (fun i => (hq i).ne') bq.ne'
  rw [eq_div_iff bp.ne'] at e1
  rw [eq_div_iff bq.ne'] at e2
  simp only [Matrix.cons_val] at e1 e2
  have h1 := (aeval_two_le a ht).2
  have h2 := (aeval_two_le b ht).1
  have h3 : (2 : ℝ) ^ a.totalDegree * t = 1 := by
    rw [htd]
    field_simp
  have h4 : t ≤ 1 := by
    rw [htd]
    exact div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  rw [← e1, ← e2] at h1
  have h5 : (2 : ℝ) ^ a.totalDegree * (((1 - 1) ^ 2 + t ^ 2) * aeval (![1, 1, t] : Fin 3 → ℝ) b) =
      t * aeval (![1, 1, t] : Fin 3 → ℝ) b := by
    linear_combination t * aeval (![1, 1, t] : Fin 3 → ℝ) b * h3
  rw [h5] at h1
  nlinarith [mul_pos ht bq, mul_pos (mul_pos ht ht) bq, mul_le_mul_of_nonneg_left h2 ht.le]

/-- A polynomial with coefficients in the natural numbers, as a Laurent polynomial. -/
noncomputable def toLaurent (n : ℕ) :
    MvPolynomial (Fin n) ℕ →ₐ[ℕ] AddMonoidAlgebra ℚ (Fin n →₀ ℤ) :=
  aeval fun j => AddMonoidAlgebra.single (Finsupp.single j 1) 1

/-- The coefficients of this Laurent polynomial are non-negative. -/
theorem coeff_toLaurent_nonneg {n : ℕ} (a : MvPolynomial (Fin n) ℕ) (m : Fin n →₀ ℤ) :
    0 ≤ (toLaurent n a).coeff m := by
  induction a using MvPolynomial.induction_on generalizing m with
  | C k =>
    rw [toLaurent, aeval_C, eq_natCast, AddMonoidAlgebra.coeff_natCast, Finsupp.single_apply]
    split_ifs
    · exact Nat.cast_nonneg k
    · exact le_rfl
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_nonneg (hp m) (hq m)
  | mul_X p j hp =>
    rw [map_mul, toLaurent, aeval_X, AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul
      (m - Finsupp.single j 1) fun m' _ => eq_sub_iff_add_eq.symm, mul_one]
    exact hp _

/-- The values of a polynomial and of its Laurent polynomial agree. -/
theorem map_toLaurent {n : ℕ} {K : Type*} [CommRing K]
    (ρ : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* K) (a : MvPolynomial (Fin n) ℕ) :
    ρ (toLaurent n a) =
      aeval (fun j => ρ (AddMonoidAlgebra.single (Finsupp.single j 1) 1)) a := by
  rw [toLaurent, map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact Subsingleton.elim _ _

/-- A non-zero polynomial gives a non-zero Laurent polynomial. -/
theorem toLaurent_ne_zero {n : ℕ} {a : MvPolynomial (Fin n) ℕ} (ha : a ≠ 0) :
    toLaurent n a ≠ 0 := fun h => by
  have e := map_toLaurent ((AddMonoidAlgebra.lift ℚ ℝ (Fin n →₀ ℤ) 1 :
    AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →ₐ[ℚ] ℝ) : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* ℝ) a
  rw [h, map_zero] at e
  refine (aeval_pos ha fun j => ?_).ne e
  simp

/-- At a generic point of the torus the value of a positive rational function is a positive fraction
of Laurent polynomials. -/
theorem isPositiveFraction_of_isPositiveRational {n : ℕ}
    {f : ∀ (K : Type) [Field K], (Fin n → K) → K} (hf : IsPositiveRational f) {K : Type} [Field K]
    [CharZero K] (ρ : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* K) (hρ : Function.Injective ρ) :
    AlgebraicGeometry.IsPositiveFraction ρ
      (f K fun j => ρ (AddMonoidAlgebra.single (Finsupp.single j 1) 1)) := by
  obtain ⟨a, b, ha, hb, h⟩ := hf
  have hb' : ρ (toLaurent n b) ≠ 0 := fun e =>
    toLaurent_ne_zero hb (hρ (e.trans (map_zero ρ).symm))
  refine ⟨toLaurent n a, toLaurent n b, toLaurent_ne_zero ha, toLaurent_ne_zero hb,
    coeff_toLaurent_nonneg a, coeff_toLaurent_nonneg b, hb'.isUnit, ?_⟩
  rw [map_toLaurent] at hb'
  rw [h K _ (fun j e => ?_) hb', map_toLaurent, map_toLaurent, div_mul_cancel₀ _ hb']
  have := hρ (e.trans (map_zero ρ).symm)
  simp at this

end Published3.PositiveRationalSanity
