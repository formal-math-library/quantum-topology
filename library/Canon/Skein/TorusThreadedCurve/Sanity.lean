/-
Tests for the element `(p, q)_T` of the skein algebra of the torus, case by case.
-/
import Canon.Skein.TorusThreadedCurve
import Canon.Skein.TorusThreaded.Sanity

/-!
# Tests for `Skein.torusThreadedCurve`

* The three cases give `Skein.torusThreaded R A (p, q)`, where one formula serves all pairs.
* The cases: a coprime pair gives the class of its curve, so `(1, 0)` and `(0, 1)` give the two
  circle factors; `(0, 0)` gives `2`, which is `T_0` of any element; the third formula at a
  coprime pair gives back the first case; the `n`-th multiple of a coprime pair gives the `n`-th
  Chebyshev polynomial of the class of its curve.
* Values: `(2, 0)_T = l ^ 2 - 2`, `(3, 0)_T = l ^ 3 - 3 l`, `(-2, 4)_T = c ^ 2 - 2` for the class
  `c` of the curve `(1, -2)`.
* Properties: `(-p, -q)_T = (p, q)_T`, and the product-to-sum formula
  `(p, q)_T * (r, s)_T = A ^ (p s - q r) (p + r, q + s)_T + A ^ (-(p s - q r)) (p - r, q - s)_T`.
* Non-examples, over `ℂ` at a sixth root of unity: `(2, 0)_T` is neither `l ^ 2` nor the class
  of the set `torusCurve 2 0`, and `(0, 0)_T` is not the class of the empty link.
-/

namespace Skein

namespace TorusThreadedCurveSanity

open Polynomial

variable (R : Type*) [CommRing R] (A : Rˣ)

/-! ### The three cases and the single formula -/

/-- The three cases give the threaded element `Skein.torusThreaded` of the pair. -/
theorem torusThreadedCurve_eq_torusThreaded (p q : ℤ) :
    torusThreadedCurve R A p q = torusThreaded R A (p, q) := by
  unfold torusThreadedCurve
  split_ifs with h1 h0
  · exact (TorusThreadedSanity.torusThreaded_of_isCoprime R A
      (Int.isCoprime_iff_gcd_eq_one.mpr h1)).symm
  · obtain ⟨rfl, rfl⟩ := h0
    exact (TorusThreadedSanity.torusThreaded_zero_zero R A).symm
  · rfl

/-- Case 1: a coprime pair gives the class of the curve of that slope. -/
theorem torusThreadedCurve_of_isCoprime {p q : ℤ} (h : IsCoprime p q) :
    torusThreadedCurve R A p q = curveClass Surface.torusOrientation R A (torusCurve p q) := by
  rw [torusThreadedCurve_eq_torusThreaded, TorusThreadedSanity.torusThreaded_of_isCoprime R A h]

/-- The pair `(1, 0)` gives the class of the first circle factor. -/
theorem torusThreadedCurve_one_zero :
    torusThreadedCurve R A 1 0 = curveClass Surface.torusOrientation R A (torusCurve 1 0) :=
  torusThreadedCurve_of_isCoprime R A isCoprime_one_left

/-- The pair `(0, 1)` gives the class of the second circle factor. -/
theorem torusThreadedCurve_zero_one :
    torusThreadedCurve R A 0 1 = curveClass Surface.torusOrientation R A (torusCurve 0 1) :=
  torusThreadedCurve_of_isCoprime R A isCoprime_one_right

/-- Case 2: the pair `(0, 0)` gives twice the unit. -/
theorem torusThreadedCurve_zero_zero : torusThreadedCurve R A 0 0 = 2 := by
  rw [torusThreadedCurve_eq_torusThreaded, TorusThreadedSanity.torusThreaded_zero_zero]

/-- The value at `(0, 0)` is `T_0` of any element of the skein algebra. -/
theorem aeval_chebyshev_zero_eq_torusThreadedCurve_zero_zero
    (c : SkeinAlgebra Surface.torusOrientation R A) :
    aeval c (Chebyshev.C R 0) = torusThreadedCurve R A 0 0 := by
  rw [torusThreadedCurve_zero_zero, Chebyshev.C_zero, map_ofNat]

/-- Case 3 at a coprime pair gives back case 1: there the greatest common divisor is `1`, and
`T_1` of the class of the curve is that class. -/
theorem aeval_chebyshev_gcd_of_isCoprime {p q : ℤ} (h : IsCoprime p q) :
    aeval (curveClass Surface.torusOrientation R A
        (torusCurve (p / (Int.gcd p q : ℤ)) (q / (Int.gcd p q : ℤ))))
      (Chebyshev.C R (Int.gcd p q : ℤ)) = torusThreadedCurve R A p q := by
  rw [torusThreadedCurve_of_isCoprime R A h, Int.isCoprime_iff_gcd_eq_one.mp h]
  simp

/-- Case 3: the `n`-th multiple of a coprime pair gives the `n`-th Chebyshev polynomial of the
class of the curve of that pair, for every integer `n`. -/
theorem torusThreadedCurve_multiple {p q : ℤ} (h : IsCoprime p q) (n : ℤ) :
    torusThreadedCurve R A (n * p) (n * q) =
      aeval (curveClass Surface.torusOrientation R A (torusCurve p q)) (Chebyshev.C R n) := by
  rw [torusThreadedCurve_eq_torusThreaded, TorusThreadedSanity.torusThreaded_multiple R A h]

/-! ### Values -/

/-- The pair `(2, 0)` gives `l ^ 2 - 2` for the class `l` of the first circle factor. -/
theorem torusThreadedCurve_two_zero :
    torusThreadedCurve R A 2 0 =
      curveClass Surface.torusOrientation R A (torusCurve 1 0) ^ 2 - 2 := by
  rw [torusThreadedCurve_eq_torusThreaded, TorusThreadedSanity.torusThreaded_two_zero]

/-- The pair `(3, 0)` gives `l ^ 3 - 3 l` for the class `l` of the first circle factor. -/
theorem torusThreadedCurve_three_zero :
    torusThreadedCurve R A 3 0 =
      curveClass Surface.torusOrientation R A (torusCurve 1 0) ^ 3 -
        3 * curveClass Surface.torusOrientation R A (torusCurve 1 0) := by
  rw [torusThreadedCurve_eq_torusThreaded, TorusThreadedSanity.torusThreaded_three_zero]

/-- A pair with a negative entry: `(-2, 4)` gives `c ^ 2 - 2` for the class `c` of the curve of
slope `(1, -2)`. -/
theorem torusThreadedCurve_neg_two_four :
    torusThreadedCurve R A (-2) 4 =
      curveClass Surface.torusOrientation R A (torusCurve 1 (-2)) ^ 2 - 2 := by
  rw [torusThreadedCurve_eq_torusThreaded, TorusThreadedSanity.torusThreaded_neg_two_four]

/-! ### Properties -/

/-- Opposite pairs give the same element. -/
theorem torusThreadedCurve_neg (p q : ℤ) :
    torusThreadedCurve R A (-p) (-q) = torusThreadedCurve R A p q := by
  rw [torusThreadedCurve_eq_torusThreaded, torusThreadedCurve_eq_torusThreaded]
  exact TorusThreadedSanity.torusThreaded_neg R A (p, q)

/-- The product-to-sum formula of Frohman and Gelca, for all pairs of integers:
`(p, q)_T * (r, s)_T = A ^ (p s - q r) (p + r, q + s)_T + A ^ (-(p s - q r)) (p - r, q - s)_T`. -/
theorem torusThreadedCurve_mul_torusThreadedCurve (p q r s : ℤ) :
    torusThreadedCurve R A p q * torusThreadedCurve R A r s =
      ((A ^ (p * s - q * r) : Rˣ) : R) • torusThreadedCurve R A (p + r) (q + s) +
        ((A ^ (-(p * s - q * r)) : Rˣ) : R) • torusThreadedCurve R A (p - r) (q - s) := by
  simp only [torusThreadedCurve_eq_torusThreaded]
  exact TorusThreadedSanity.torusThreaded_mul_torusThreaded R A p q r s

/-- The two circle factors: `(1, 0)_T * (0, 1)_T = A (1, 1)_T + A⁻¹ (1, -1)_T`. -/
theorem torusThreadedCurve_one_zero_mul_zero_one :
    torusThreadedCurve R A 1 0 * torusThreadedCurve R A 0 1 =
      (A : R) • torusThreadedCurve R A 1 1 +
        ((A⁻¹ : Rˣ) : R) • torusThreadedCurve R A 1 (-1) := by
  have h := torusThreadedCurve_mul_torusThreadedCurve R A 1 0 0 1
  norm_num at h
  exact h

/-! ### What the element is not -/

/-- The element of the pair `(2, 0)` is not the square of the class of the first circle factor:
threading a curve twice is not taking two parallel copies of it. -/
theorem torusThreadedCurve_two_zero_ne_sq :
    torusThreadedCurve ℂ SixthRoot.unit 2 0 ≠
      curveClass Surface.torusOrientation ℂ SixthRoot.unit (torusCurve 1 0) ^ 2 := by
  rw [torusThreadedCurve_eq_torusThreaded]
  exact TorusThreadedSanity.torusThreaded_two_zero_ne_sq

/-- The element of the pair `(2, 0)` is not the class of the set `torusCurve 2 0`, which is the
first circle factor. -/
theorem torusThreadedCurve_two_zero_ne_curveClass :
    torusThreadedCurve ℂ SixthRoot.unit 2 0 ≠
      curveClass Surface.torusOrientation ℂ SixthRoot.unit (torusCurve 2 0) := by
  rw [torusThreadedCurve_eq_torusThreaded]
  exact TorusThreadedSanity.torusThreaded_two_zero_ne_curveClass

/-- The element of the pair `(0, 0)` is not the unit, the class of the empty link. -/
theorem torusThreadedCurve_zero_zero_ne_one : torusThreadedCurve ℂ SixthRoot.unit 0 0 ≠ 1 := by
  rw [torusThreadedCurve_eq_torusThreaded]
  exact TorusThreadedSanity.torusThreaded_zero_zero_ne_one

end TorusThreadedCurveSanity

end Skein
