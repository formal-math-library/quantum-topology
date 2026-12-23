/-
Tests for the quantum bangles, bands and bracelets and for positive bases over the Laurent
polynomials.
-/
import Canon.Skein.Bracelet.Quantum
import Canon.Algebra.PositiveBasis.Sanity
import Canon.Lemmas.Algebra.ChebyshevFamily
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.TangleEnds

/-!
# Tests for quantum bangles, bands and bracelets

* Bangles: the first values, the recursion, the product of two bangles of one element; in the
  skein algebra of a marked surface the second bangle of the class of a tangle is the class of
  two copies of the tangle, one stacked above the other.
* Bands and bracelets: the first values, the three-term recursions, the values on `u + u⁻¹` for
  a unit `u`, which determine the two families of polynomials, the product-to-sum formula of the
  bracelets, the expression of the bracelets through the bands, the values at `2`; in the
  polynomial ring, the skein algebra of the annulus with its core loop `X`, they are the
  Chebyshev polynomials themselves.
* In the skein algebra of a marked surface: the second band and bracelet of the class of a
  tangle in terms of two stacked copies, and the second bangle, band and bracelet of a trivial
  loop, `q⁴ + 2 + q⁻⁴`, `q⁴ + 1 + q⁻⁴` and `q⁴ + q⁻⁴`.
* Positive bases: the agreement with `Algebra.IsLaurentPositiveBasis`; the bases `{1}` and `{q}`
  of the Laurent polynomials are positive, the bases `{-1}` and `{-q}` are not; the monomials
  and the bracelets of the variable are positive bases of the polynomial ring over the Laurent
  polynomials.
-/

namespace Kauffman.QuantumSanity

open scoped LaurentPolynomial Manifold ContDiff
open LaurentPolynomial (T)

variable {A : Type*} [Ring A]

/-! ### Bangles -/

/-- The bangle of index `0` is the unit. -/
theorem quantumBangle_zero (z : A) : quantumBangle z 0 = 1 :=
  pow_zero z

/-- The bangle of index `1` is the element itself. -/
theorem quantumBangle_one (z : A) : quantumBangle z 1 = z :=
  pow_one z

/-- One more parallel copy: the bangle of index `k + 1` is the element times the bangle of
index `k`. -/
theorem quantumBangle_succ (z : A) (k : ℕ) : quantumBangle z (k + 1) = z * quantumBangle z k :=
  pow_succ' z k

/-- The product of two bangles of one element is the bangle of the sum of the indices. -/
theorem quantumBangle_mul (z : A) (m n : ℕ) :
    quantumBangle z m * quantumBangle z n = quantumBangle z (m + n) :=
  (pow_add z m n).symm

/-- Bangles are carried along ring homomorphisms. -/
theorem map_quantumBangle {B : Type*} [Ring B] (f : A →+* B) (z : A) (k : ℕ) :
    f (quantumBangle z k) = quantumBangle (f z) k :=
  map_pow f z k

/-! ### Bands -/

/-- The band of index `0` is the unit. -/
theorem quantumBand_zero (z : A) : quantumBand z 0 = 1 := by
  simp [quantumBand]

/-- The band of index `1` is the element itself. -/
theorem quantumBand_one (z : A) : quantumBand z 1 = z := by
  simp [quantumBand]

/-- The recursion of the bands: `Band_(k+2) = z Band_(k+1) - Band_k`. -/
theorem quantumBand_add_two (z : A) (k : ℕ) :
    quantumBand z (k + 2) = z * quantumBand z (k + 1) - quantumBand z k := by
  simp only [quantumBand]
  rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
    show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, Polynomial.Chebyshev.S_add_two]
  simp

/-- The band of index `2` is `z² - 1`. -/
theorem quantumBand_two (z : A) : quantumBand z 2 = z ^ 2 - 1 := by
  rw [quantumBand_add_two, quantumBand_one, quantumBand_zero, pow_two]

/-- The band of index `3` is `z³ - 2z`. -/
theorem quantumBand_three (z : A) : quantumBand z 3 = z ^ 3 - 2 * z := by
  rw [quantumBand_add_two, quantumBand_two, quantumBand_one]
  noncomm_ring

/-- The element times a band is the sum of the two neighbouring bands. -/
theorem mul_quantumBand (z : A) (k : ℕ) :
    z * quantumBand z (k + 1) = quantumBand z (k + 2) + quantumBand z k := by
  rw [quantumBand_add_two, sub_add_cancel]

/-- The bands of `u + u⁻¹`, for a unit `u`: `Band_k(u + u⁻¹) (u - u⁻¹) = u^(k+1) - u^(-k-1)`.
With the first two values this determines the polynomials `U_k`. -/
theorem quantumBand_unit (u : Aˣ) (k : ℕ) :
    quantumBand ((u : A) + ((u⁻¹ : Aˣ) : A)) k * ((u : A) - ((u⁻¹ : Aˣ) : A)) =
      (u : A) ^ (k + 1) - ((u⁻¹ : Aˣ) : A) ^ (k + 1) := by
  have h1 : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := u.mul_inv
  have h2 : ((u⁻¹ : Aˣ) : A) * (u : A) = 1 := u.inv_mul
  induction k using Nat.twoStepInduction with
  | zero => rw [quantumBand_zero, one_mul, zero_add, pow_one, pow_one]
  | one =>
    rw [quantumBand_one, add_mul, mul_sub, mul_sub, h1, h2, pow_two, pow_two]
    abel
  | more k ih0 ih1 =>
    rw [quantumBand_add_two, sub_mul, mul_assoc, ih1, ih0]
    simp only [pow_succ', add_mul, mul_sub, Units.mul_inv_cancel_left,
      Units.inv_mul_cancel_left]
    abel

/-- The bands of the integer `2`: `Band_k(2) = k + 1`. -/
theorem quantumBand_int_two (k : ℕ) : quantumBand (2 : ℤ) k = k + 1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [quantumBand_zero]
  | one => simp [quantumBand_one]
  | more k ih0 ih1 =>
    rw [quantumBand_add_two, ih1, ih0]
    push_cast
    ring

/-- Bands are carried along ring homomorphisms. -/
theorem map_quantumBand {B : Type*} [Ring B] (f : A →+* B) (z : A) (k : ℕ) :
    f (quantumBand z k) = quantumBand (f z) k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [quantumBand_zero, quantumBand_zero, map_one]
  | one => rw [quantumBand_one, quantumBand_one]
  | more k ih0 ih1 => rw [quantumBand_add_two, quantumBand_add_two, map_sub, map_mul, ih1, ih0]

/-! ### Bracelets -/

/-- The bracelet of index `0` is `2`. -/
theorem quantumBracelet_zero (z : A) : quantumBracelet z 0 = 2 := by
  rw [quantumBracelet, Nat.cast_zero, Polynomial.Chebyshev.C_zero, map_ofNat]

/-- The bracelet of index `1` is the element itself. -/
theorem quantumBracelet_one (z : A) : quantumBracelet z 1 = z := by
  simp [quantumBracelet]

/-- The recursion of the bracelets: `Brac_(k+2) = z Brac_(k+1) - Brac_k`. -/
theorem quantumBracelet_add_two (z : A) (k : ℕ) :
    quantumBracelet z (k + 2) = z * quantumBracelet z (k + 1) - quantumBracelet z k := by
  simp only [quantumBracelet]
  rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
    show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, Polynomial.Chebyshev.C_add_two]
  simp

/-- The bracelet of index `2` is `z² - 2`. -/
theorem quantumBracelet_two (z : A) : quantumBracelet z 2 = z ^ 2 - 2 := by
  rw [quantumBracelet_add_two, quantumBracelet_one, quantumBracelet_zero, pow_two]

/-- The bracelet of index `3` is `z³ - 3z`. -/
theorem quantumBracelet_three (z : A) : quantumBracelet z 3 = z ^ 3 - 3 * z := by
  rw [quantumBracelet_add_two, quantumBracelet_two, quantumBracelet_one]
  noncomm_ring

/-- The bracelets of `u + u⁻¹`, for a unit `u`: `Brac_k(u + u⁻¹) = u^k + u^(-k)`.  This
determines the polynomials `T_k`. -/
theorem quantumBracelet_unit (u : Aˣ) (k : ℕ) :
    quantumBracelet ((u : A) + ((u⁻¹ : Aˣ) : A)) k = (u : A) ^ k + ((u⁻¹ : Aˣ) : A) ^ k := by
  have h1 : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := u.mul_inv
  have h2 : ((u⁻¹ : Aˣ) : A) * (u : A) = 1 := u.inv_mul
  induction k using Nat.twoStepInduction with
  | zero => rw [quantumBracelet_zero, pow_zero, pow_zero, one_add_one_eq_two]
  | one => rw [quantumBracelet_one, pow_one, pow_one]
  | more k ih0 ih1 =>
    rw [quantumBracelet_add_two, ih1, ih0]
    simp only [pow_succ', add_mul, mul_add, Units.mul_inv_cancel_left,
      Units.inv_mul_cancel_left]
    abel

/-- The product-to-sum formula of the bracelets: `Brac_m Brac_n = Brac_(m+n) + Brac_(m-n)` for
`n ≤ m`.  All coefficients on the right are positive. -/
theorem quantumBracelet_mul (z : A) {m n : ℕ} (h : n ≤ m) :
    quantumBracelet z m * quantumBracelet z n =
      quantumBracelet z (m + n) + quantumBracelet z (m - n) := by
  simp only [quantumBracelet]
  rw [← map_mul, Polynomial.Chebyshev.C_mul_C, map_add, Nat.cast_add, Nat.cast_sub h]

/-- The bracelets through the bands: `Brac_(k+2) = Band_(k+2) - Band_k`. -/
theorem quantumBracelet_eq_quantumBand_sub (z : A) (k : ℕ) :
    quantumBracelet z (k + 2) = quantumBand z (k + 2) - quantumBand z k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [quantumBracelet_two, quantumBand_two, quantumBand_zero, sub_sub, one_add_one_eq_two]
  | one =>
    rw [quantumBracelet_three, quantumBand_three, quantumBand_one]
    noncomm_ring
  | more k ih0 ih1 =>
    have e1 : quantumBracelet z (k + 2 + 2) =
        z * quantumBracelet z (k + 1 + 2) - quantumBracelet z (k + 2) :=
      quantumBracelet_add_two z (k + 2)
    have e2 : quantumBand z (k + 2 + 2) =
        z * quantumBand z (k + 1 + 2) - quantumBand z (k + 2) :=
      quantumBand_add_two z (k + 2)
    rw [e1, ih1, ih0, e2, mul_sub, mul_quantumBand z k]
    abel

/-- The bracelets of the integer `2` are all equal to `2`. -/
theorem quantumBracelet_int_two (k : ℕ) : quantumBracelet (2 : ℤ) k = 2 := by
  induction k using Nat.twoStepInduction with
  | zero => exact quantumBracelet_zero 2
  | one => exact quantumBracelet_one 2
  | more k ih0 ih1 => rw [quantumBracelet_add_two, ih1, ih0]; norm_num

/-- Bracelets are carried along ring homomorphisms. -/
theorem map_quantumBracelet {B : Type*} [Ring B] (f : A →+* B) (z : A) (k : ℕ) :
    f (quantumBracelet z k) = quantumBracelet (f z) k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [quantumBracelet_zero, quantumBracelet_zero, map_ofNat]
  | one => rw [quantumBracelet_one, quantumBracelet_one]
  | more k ih0 ih1 =>
    rw [quantumBracelet_add_two, quantumBracelet_add_two, map_sub, map_mul, ih1, ih0]

/-! ### The three families are different -/

/-- At the integer `2` the second bangle, band and bracelet are `4`, `3` and `2`. -/
theorem quantumBangle_int_two_two :
    quantumBangle (2 : ℤ) 2 = 4 ∧ quantumBand (2 : ℤ) 2 = 3 ∧ quantumBracelet (2 : ℤ) 2 = 2 := by
  refine ⟨by norm_num [quantumBangle], ?_, quantumBracelet_int_two 2⟩
  rw [quantumBand_int_two]
  norm_num

/-! ### The polynomial ring: the skein algebra of the annulus -/

/-- In a polynomial ring the bangles of the variable are the monomials. -/
theorem quantumBangle_X (R : Type*) [CommRing R] (k : ℕ) :
    quantumBangle (Polynomial.X : Polynomial R) k = Polynomial.monomial k 1 :=
  Polynomial.X_pow_eq_monomial k

/-- In a polynomial ring the bands of the variable are the Chebyshev polynomials `S_k`. -/
theorem quantumBand_X (R : Type*) [CommRing R] (k : ℕ) :
    quantumBand (Polynomial.X : Polynomial R) k = Polynomial.Chebyshev.S R k := by
  rw [quantumBand, ← Polynomial.Chebyshev.map_S (algebraMap ℤ R)]
  exact Polynomial.aeval_X_left_eq_map _

/-- In a polynomial ring the bracelets of the variable are the Chebyshev polynomials `C_k`. -/
theorem quantumBracelet_X (R : Type*) [CommRing R] (k : ℕ) :
    quantumBracelet (Polynomial.X : Polynomial R) k = Polynomial.Chebyshev.C R k := by
  rw [quantumBracelet, ← Polynomial.Chebyshev.map_C (algebraMap ℤ R)]
  exact Polynomial.aeval_X_left_eq_map _

/-! ### The value of a trivial loop -/

/-- The bracelets of `-(q² + q⁻²)`, the value of a trivial loop, in the Laurent polynomials:
`Brac_k = (-1)^k (q^(2k) + q^(-2k))`. -/
theorem quantumBracelet_neg_T (k : ℕ) :
    quantumBracelet (-(T 2 + T (-2)) : ℤ[T;T⁻¹]) k = (-1) ^ k * (T (2 * k) + T (-(2 * k))) := by
  have hu : (T 2 : ℤ[T;T⁻¹]) * T (-2) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have h := quantumBracelet_unit (A := ℤ[T;T⁻¹])
    ⟨-T 2, -T (-2), by rw [neg_mul_neg, hu], by rw [neg_mul_neg, mul_comm, hu]⟩ k
  rw [Units.inv_mk, Units.val_mk, Units.val_mk, ← neg_add] at h
  rw [h, neg_pow, neg_pow (T (-2) : ℤ[T;T⁻¹]), LaurentPolynomial.T_pow,
    LaurentPolynomial.T_pow, ← mul_add, mul_comm (k : ℤ) 2, mul_neg, mul_comm (k : ℤ) 2]

/-! ### The skein algebra of a marked surface -/

section Muller

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

/-- In the skein algebra of a marked surface, the second bangle of the class of a tangle is the
class of two copies of the tangle, one stacked above the other. -/
theorem quantumBangle_mk_two (L : MarkedTangle I P) :
    quantumBangle (MullerSkein.mk o P R q L) 2 = MullerSkein.mk o P R q (L.stack L) := by
  rw [quantumBangle, pow_two, MullerSkein.mk_mul_mk]

/-- In the skein algebra of a marked surface, the second band of the class of a tangle is the
class of two stacked copies of the tangle minus the class of the empty tangle. -/
theorem quantumBand_mk_two (L : MarkedTangle I P) :
    quantumBand (MullerSkein.mk o P R q L) 2 =
      MullerSkein.mk o P R q (L.stack L) -
        MullerSkein.mk o P R q (StatedTangle.empty I P Unit) := by
  rw [quantumBand_two, pow_two, MullerSkein.mk_mul_mk, MullerSkein.one_def]

/-- In the skein algebra of a marked surface, the second bracelet of the class of a tangle is the
class of two stacked copies of the tangle minus twice the class of the empty tangle. -/
theorem quantumBracelet_mk_two (L : MarkedTangle I P) :
    quantumBracelet (MullerSkein.mk o P R q L) 2 =
      MullerSkein.mk o P R q (L.stack L) -
        (2 : R) • MullerSkein.mk o P R q (StatedTangle.empty I P Unit) := by
  rw [quantumBracelet_two, pow_two, MullerSkein.mk_mul_mk, ← MullerSkein.one_def,
    ofNat_smul_eq_nsmul, nsmul_eq_mul, mul_one, Nat.cast_ofNat]

/-- The class of a trivial loop is the scalar `-(q² + q⁻²)`. -/
theorem mk_trivialLoop_eq_algebraMap {L₀ L : MarkedTangle I P} (h₀ : L₀.1.1 = ∅)
    (h : StatedTangle.IsTrivialLoopUnion o L₀ L) :
    MullerSkein.mk o P R q L = algebraMap R (MullerSkein o P R q)
      (-((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R))) := by
  obtain rfl : L₀ = StatedTangle.empty I P Unit := StatedTangle.ext_of_fst_eq h₀
  rw [MullerSkein.mk_trivialLoop o P R q h, ← MullerSkein.one_def, Algebra.algebraMap_eq_smul_one,
    neg_smul]

/-- The bangles of a trivial loop in the skein algebra of a marked surface:
`Bang_k = (-1)^k (q² + q⁻²)^k`. -/
theorem quantumBangle_mk_trivialLoop {L₀ L : MarkedTangle I P} (h₀ : L₀.1.1 = ∅)
    (h : StatedTangle.IsTrivialLoopUnion o L₀ L) (k : ℕ) :
    quantumBangle (MullerSkein.mk o P R q L) k = algebraMap R (MullerSkein o P R q)
      ((-1) ^ k * ((q : R) ^ 2 + ((q⁻¹ : Rˣ) : R) ^ 2) ^ k) := by
  rw [mk_trivialLoop_eq_algebraMap o P R q h₀ h, ← map_quantumBangle, quantumBangle, neg_pow,
    pow_two, pow_two]

/-- The second band of a trivial loop in the skein algebra of a marked surface:
`q⁴ + 1 + q⁻⁴`. -/
theorem quantumBand_mk_trivialLoop {L₀ L : MarkedTangle I P} (h₀ : L₀.1.1 = ∅)
    (h : StatedTangle.IsTrivialLoopUnion o L₀ L) :
    quantumBand (MullerSkein.mk o P R q L) 2 = algebraMap R (MullerSkein o P R q)
      ((q : R) ^ 4 + 1 + ((q⁻¹ : Rˣ) : R) ^ 4) := by
  have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  rw [mk_trivialLoop_eq_algebraMap o P R q h₀ h, ← map_quantumBand, quantumBand_two]
  congr 1
  linear_combination (2 * ((q : R) * ((q⁻¹ : Rˣ) : R) + 1)) * hq

/-- The bracelets of a trivial loop in the skein algebra of a marked surface:
`Brac_k = (-1)^k (q^(2k) + q^(-2k))`. -/
theorem quantumBracelet_mk_trivialLoop {L₀ L : MarkedTangle I P} (h₀ : L₀.1.1 = ∅)
    (h : StatedTangle.IsTrivialLoopUnion o L₀ L) (k : ℕ) :
    quantumBracelet (MullerSkein.mk o P R q L) k = algebraMap R (MullerSkein o P R q)
      ((-1) ^ k * ((q : R) ^ (2 * k) + ((q⁻¹ : Rˣ) : R) ^ (2 * k))) := by
  have hu := quantumBracelet_unit (-(q * q)) k
  rw [mk_trivialLoop_eq_algebraMap o P R q h₀ h, ← map_quantumBracelet]
  congr 1
  rw [inv_neg, mul_inv, Units.val_neg, Units.val_neg, Units.val_mul, Units.val_mul, ← neg_add] at hu
  rw [hu, neg_pow, neg_pow (((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)), ← mul_add, ← pow_two, ← pow_two,
    ← pow_mul, ← pow_mul]

end Muller

/-! ### Positive bases -/

section Positive

/-- A basis is positive exactly when its family of vectors is a positive basis over the Laurent
polynomials in the sense of `Algebra.IsLaurentPositiveBasis`. -/
theorem isLaurentPositive_iff_isLaurentPositiveBasis {ι B : Type*} [Ring B]
    [Algebra ℤ[T;T⁻¹] B] (b : Module.Basis ι ℤ[T;T⁻¹] B) :
    b.IsLaurentPositive ↔ Algebra.IsLaurentPositiveBasis ℤ b := by
  rw [PositiveBasisSanity.isLaurentPositiveBasis_iff_exists_basis]
  constructor
  · intro h
    exact ⟨b, rfl, h⟩
  · rintro ⟨b', hb', h⟩
    obtain rfl : b' = b := DFunLike.coe_injective hb'
    exact h

/-- The basis `{w}` of the Laurent polynomials over themselves, for a unit `w`, has the single
structure constant `w`: it is positive exactly when the coefficients of `w` are nonnegative. -/
theorem isLaurentPositive_unitsSMul_singleton (w : (ℤ[T;T⁻¹])ˣ) :
    ((Module.Basis.singleton Unit ℤ[T;T⁻¹]).unitsSMul fun _ => w).IsLaurentPositive ↔
      ∀ n : ℤ, 0 ≤ (w : ℤ[T;T⁻¹]).coeff n := by
  have key : ∀ i j k : Unit, ((Module.Basis.singleton Unit ℤ[T;T⁻¹]).unitsSMul fun _ => w).repr
      (((Module.Basis.singleton Unit ℤ[T;T⁻¹]).unitsSMul fun _ => w) i *
        ((Module.Basis.singleton Unit ℤ[T;T⁻¹]).unitsSMul fun _ => w) j) k = w := by
    intro i j k
    simp only [Module.Basis.repr_unitsSMul, Module.Basis.unitsSMul_apply,
      Module.Basis.singleton_apply, Module.Basis.singleton_repr, Units.smul_def, smul_eq_mul,
      mul_one, Units.inv_mul_cancel_left]
  constructor
  · intro h n
    have := h () () () n
    rwa [key] at this
  · intro h i j k n
    rw [key]
    exact h n

/-- The basis `{1}` of the Laurent polynomials is positive. -/
theorem isLaurentPositive_singleton_one :
    ((Module.Basis.singleton Unit ℤ[T;T⁻¹]).unitsSMul fun _ => 1).IsLaurentPositive := by
  rw [isLaurentPositive_unitsSMul_singleton]
  intro n
  rw [Units.val_one, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
  split_ifs <;> norm_num

/-- The basis `{q}` of the Laurent polynomials is positive: its structure constant is `q`. -/
theorem isLaurentPositive_singleton_T :
    ((Module.Basis.singleton Unit ℤ[T;T⁻¹]).unitsSMul fun _ =>
      (LaurentPolynomial.isUnit_T 1).unit).IsLaurentPositive := by
  rw [isLaurentPositive_unitsSMul_singleton]
  intro n
  rw [IsUnit.unit_spec, LaurentPolynomial.T_apply]
  split_ifs <;> norm_num

/-- The basis `{-1}` of the Laurent polynomials is not positive: its structure constant is
`-1`. -/
theorem not_isLaurentPositive_singleton_neg_one :
    ¬ ((Module.Basis.singleton Unit ℤ[T;T⁻¹]).unitsSMul fun _ => -1).IsLaurentPositive := by
  rw [isLaurentPositive_unitsSMul_singleton]
  intro h
  have := h 0
  rw [Units.val_neg, Units.val_one, ← LaurentPolynomial.T_zero, AddMonoidAlgebra.coeff_neg,
    Finsupp.neg_apply, LaurentPolynomial.T_apply] at this
  norm_num at this

/-- The basis `{-q}` of the Laurent polynomials is not positive: its structure constant is `-q`,
whose constant coefficient is zero and whose value at `q = 1` is negative. -/
theorem not_isLaurentPositive_singleton_neg_T :
    ¬ ((Module.Basis.singleton Unit ℤ[T;T⁻¹]).unitsSMul fun _ =>
      -(LaurentPolynomial.isUnit_T (R := ℤ) 1).unit).IsLaurentPositive := by
  rw [isLaurentPositive_unitsSMul_singleton]
  intro h
  have := h 1
  rw [Units.val_neg, IsUnit.unit_spec, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    LaurentPolynomial.T_apply] at this
  norm_num at this

/-- The monomials, the bangles of the variable, form a positive basis of the polynomial ring
over the Laurent polynomials. -/
theorem isLaurentPositive_basisMonomials :
    (Polynomial.basisMonomials ℤ[T;T⁻¹]).IsLaurentPositive := by
  classical
  intro i j k n
  have h : (Polynomial.basisMonomials ℤ[T;T⁻¹]) i * (Polynomial.basisMonomials ℤ[T;T⁻¹]) j =
      (Polynomial.basisMonomials ℤ[T;T⁻¹]) (i + j) := by
    simp [Polynomial.coe_basisMonomials, Polynomial.monomial_mul_monomial]
  rw [h, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs
  · rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    split_ifs <;> norm_num
  · simp

/-- The bracelets of the variable, with `1` in place of the bracelet of index `0`, form a
positive basis of the polynomial ring over the Laurent polynomials: the bracelets basis of the
skein algebra of the annulus. -/
theorem exists_isLaurentPositive_quantumBracelet :
    ∃ b : Module.Basis ℕ ℤ[T;T⁻¹] (Polynomial ℤ[T;T⁻¹]),
      (∀ n, b n = if n = 0 then 1 else quantumBracelet (Polynomial.X : Polynomial ℤ[T;T⁻¹]) n) ∧
        b.IsLaurentPositive := by
  classical
  have hli := Polynomial.Chebyshev.linearIndependent_one_C ℤ[T;T⁻¹]
  have hsp := Polynomial.Chebyshev.span_one_C ℤ[T;T⁻¹]
  refine ⟨Module.Basis.mk hli hsp.ge, fun n => ?_, ?_⟩
  · rw [Module.Basis.coe_mk, quantumBracelet_X]
  rw [isLaurentPositive_iff_isLaurentPositiveBasis, Module.Basis.coe_mk]
  have h1 : (1 : ℤ[T;T⁻¹]) ∈ LaurentPolynomial.nonneg ℤ := one_mem _
  have h2 : (2 : ℤ[T;T⁻¹]) ∈ LaurentPolynomial.nonneg ℤ := by
    rw [← one_add_one_eq_two]
    exact add_mem h1 h1
  refine ⟨hli, hsp, fun i j => ?_⟩
  dsimp only
  by_cases hi : i = 0
  · refine ⟨Finsupp.single j 1, fun k => ?_, ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs
      · exact h1
      · exact zero_mem _
    · rw [if_pos hi, one_mul, Finsupp.sum_single_index (by simp), one_smul]
  by_cases hj : j = 0
  · refine ⟨Finsupp.single i 1, fun k => ?_, ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs
      · exact h1
      · exact zero_mem _
    · rw [if_pos hj, mul_one, Finsupp.sum_single_index (by simp), one_smul]
  refine ⟨Finsupp.single (i + j) 1 +
    Finsupp.single (max i j - min i j) (if i = j then (2 : ℤ[T;T⁻¹]) else 1), fun k => ?_, ?_⟩
  · rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    refine add_mem ?_ ?_ <;> split_ifs <;> first | exact h2 | exact h1 | exact zero_mem _
  · rw [if_neg hi, if_neg hj, Polynomial.Chebyshev.one_C_mul_one_C ℤ[T;T⁻¹] i j hj,
      Finsupp.sum_add_index' (by simp) (fun a b c => add_smul b c _),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_smul]

end Positive

end Kauffman.QuantumSanity
