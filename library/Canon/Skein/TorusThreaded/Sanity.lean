/-
Tests for the threaded curves of `Canon.Skein.TorusThreaded`.
-/
import Canon.Skein.TorusThreaded
import Canon.Lemmas.Skein.TorusProductToSum
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.TorusDoubleCrossing
import Canon.Lemmas.Skein.TorusThreaded
import Canon.Lemmas.Skein.TorusAlgebraUnique
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Torus.CircleCurve
import Mathlib.Tactic

/-!
# Tests for the threaded curves of the torus

* Values: `(0, 0)_T = 2`; a coprime pair gives the class of its curve, in particular `(1, 0)`
  and `(0, 1)` give the two circle factors; the `n`-th multiple of a coprime pair gives the
  `n`-th Chebyshev polynomial of the class of the curve; `(2, 0)_T = l ^ 2 - 2`,
  `(3, 0)_T = l ^ 3 - 3 l`, `(-2, 4)_T = c ^ 2 - 2` for the class `c` of the curve `(1, -2)`.
* Properties: `(-p, -q)_T = (p, q)_T`; the recursion `T_{n + 2} = T_{n + 1} T_1 - T_n` of the
  source; the product-to-sum formula for pairs of determinant `0`, `1` and `-1`, and the first
  case with two crossings, `(2, 0)_T * (0, 1)_T = A² (2, 1)_T + A⁻² (2, -1)_T`, where the
  constant `-2` of `T_2` is needed.
* The product-to-sum formula of the source for all pairs, and what the sources draw from it:
  the normal form `(p, q)_T * (0, 1)_T = A ^ p (p, q + 1)_T + A ^ (-p) (p, q - 1)_T`, the
  decomposition `(u + w, v + z)_T = A⁻¹ (u, v)_T * (w, z)_T - A⁻² (u - w, v - z)_T` for
  `u z - v w = 1`, the commutator of the two circle factors, and the relation of Bullock and
  Przytycki among `(1, 0)_T`, `(0, 1)_T` and `(1, 1)_T`.
* Threaded Chebyshev polynomials: `(n, 0)_T * (0, n)_T = A ^ (n²) (n, n)_T + A ^ (-n²) (n, -n)_T`,
  and if `A ^ (2 n) = 1` then `(n p, n q)_T` commutes with every threaded element.
* The quantum torus: there is a map of algebras from its symmetric part to the skein algebra of
  the torus sending `e (p, q) + e (-p, -q)` to `(p, q)_T`.
* Non-examples, over `ℂ` at a sixth root of unity: `(2, 0)_T` is neither `l ^ 2` nor the class
  of the set `torusCurve 2 0`, and `(0, 0)_T` is not the class of the empty link.
* Uniqueness: the value at `(0, 0)`, the values at coprime pairs and the recursion determine the
  family.
* The family is the abstract threading `Skein.TorusProductToSum.thr` of the classes of the
  slope curves.
-/

namespace Skein

namespace TorusThreadedSanity

open Polynomial TorusProductToSum

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a slope curve is unchanged when the slope is negated. -/
theorem curveClass_torusCurve_neg (p q : ℤ) :
    curveClass Surface.torusOrientation R A (torusCurve (-p) (-q)) =
      curveClass Surface.torusOrientation R A (torusCurve p q) := by
  have h : torusCurve (-p) (-q) = torusCurve p q := Torus.range_slopeMap_neg p q
  rw [h]

/-- The threaded elements are the abstract threading `Skein.TorusProductToSum.thr` of the family
of the classes of the slope curves. -/
theorem torusThreaded_eq_thr (v : ℤ × ℤ) :
    torusThreaded R A v =
      thr R (fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusCurve w.1 w.2))
        v :=
  rfl

/-- The family of the classes of the slope curves takes the same value at opposite pairs. -/
theorem family_neg (v : ℤ × ℤ) (_ : IsCoprime v.1 v.2) :
    (fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusCurve w.1 w.2)) (-v) =
      (fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusCurve w.1 w.2)) v :=
  curveClass_torusCurve_neg R A v.1 v.2

/-! ### Values -/

/-- The pair `(0, 0)` gives twice the unit: `T_0 = 2`. -/
theorem torusThreaded_zero_zero : torusThreaded R A (0, 0) = 2 :=
  thr_zero (R := R)
    (fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusCurve w.1 w.2))

/-- A coprime pair gives the class of the curve of that slope. -/
theorem torusThreaded_of_isCoprime {p q : ℤ} (h : IsCoprime p q) :
    torusThreaded R A (p, q) = curveClass Surface.torusOrientation R A (torusCurve p q) :=
  thr_primitive (R := R)
    (c := fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusCurve w.1 w.2))
    (family_neg R A) (u := (p, q)) h

/-- A coprime pair gives the class of the points of the oriented curve of that slope,
`Skein.torusSlopeCurve`: the threaded element does not depend on the direction of the curve. -/
theorem torusThreaded_eq_curveClass_range_torusSlopeCurve {p q : ℤ} (h : IsCoprime p q) :
    torusThreaded R A (p, q) =
      curveClass Surface.torusOrientation R A (Set.range (torusSlopeCurve p q h)) :=
  torusThreaded_of_isCoprime R A h

/-- The pair `(1, 0)` gives the class of the first circle factor. -/
theorem torusThreaded_one_zero :
    torusThreaded R A (1, 0) = curveClass Surface.torusOrientation R A (torusCurve 1 0) :=
  torusThreaded_of_isCoprime R A isCoprime_one_left

/-- The pair `(0, 1)` gives the class of the second circle factor. -/
theorem torusThreaded_zero_one :
    torusThreaded R A (0, 1) = curveClass Surface.torusOrientation R A (torusCurve 0 1) :=
  torusThreaded_of_isCoprime R A isCoprime_one_right

/-- The `n`-th multiple of a coprime pair gives the `n`-th Chebyshev polynomial of the class of
the curve of that pair, for every integer `n`. -/
theorem torusThreaded_multiple {p q : ℤ} (h : IsCoprime p q) (n : ℤ) :
    torusThreaded R A (n * p, n * q) =
      aeval (curveClass Surface.torusOrientation R A (torusCurve p q)) (Chebyshev.C R n) :=
  thr_zsmul (R := R)
    (c := fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusCurve w.1 w.2))
    (family_neg R A) (u := (p, q)) h n

/-- The pair `(2, 0)` gives `l ^ 2 - 2` for the class `l` of the first circle factor. -/
theorem torusThreaded_two_zero :
    torusThreaded R A (2, 0) =
      curveClass Surface.torusOrientation R A (torusCurve 1 0) ^ 2 - 2 := by
  have h := torusThreaded_multiple R A (p := 1) (q := 0) isCoprime_one_left 2
  simp only [mul_one, mul_zero] at h
  rw [h, Chebyshev.C_two]
  simp [map_ofNat]

/-- The pair `(3, 0)` gives `l ^ 3 - 3 l` for the class `l` of the first circle factor. -/
theorem torusThreaded_three_zero :
    torusThreaded R A (3, 0) =
      curveClass Surface.torusOrientation R A (torusCurve 1 0) ^ 3 -
        3 * curveClass Surface.torusOrientation R A (torusCurve 1 0) := by
  have h := torusThreaded_multiple R A (p := 1) (q := 0) isCoprime_one_left 3
  simp only [mul_one, mul_zero] at h
  have hC : Chebyshev.C R 3 = X ^ 3 - 3 * X := by
    have h3 := Chebyshev.C_add_two R 1
    simp only [Chebyshev.C_one, Chebyshev.C_two, show (1 : ℤ) + 1 = 2 from rfl,
      show (1 : ℤ) + 2 = 3 from rfl] at h3
    rw [h3]; ring
  rw [h, hC]
  simp [map_ofNat]

/-- A pair with a negative entry: `(-2, 4)` gives `c ^ 2 - 2` for the class `c` of the curve of
slope `(1, -2)`, which is the curve of slope `(-1, 2)`. -/
theorem torusThreaded_neg_two_four :
    torusThreaded R A (-2, 4) =
      curveClass Surface.torusOrientation R A (torusCurve 1 (-2)) ^ 2 - 2 := by
  have h := torusThreaded_multiple R A (p := 1) (q := -2) ⟨1, 0, by norm_num⟩ (-2)
  norm_num at h
  rw [h, Chebyshev.C_two]
  simp [map_ofNat]

/-! ### Properties -/

/-- Opposite pairs give the same element. -/
theorem torusThreaded_neg (v : ℤ × ℤ) : torusThreaded R A (-v) = torusThreaded R A v :=
  thr_neg (R := R)
    (c := fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusCurve w.1 w.2))
    (family_neg R A) v

/-- The recursion `T_{n + 2} = T_{n + 1} T_1 - T_n` of the source, along a coprime pair. -/
theorem torusThreaded_add_two {p q : ℤ} (h : IsCoprime p q) (n : ℤ) :
    torusThreaded R A ((n + 2) * p, (n + 2) * q) =
      torusThreaded R A ((n + 1) * p, (n + 1) * q) *
        curveClass Surface.torusOrientation R A (torusCurve p q) -
      torusThreaded R A (n * p, n * q) := by
  rw [torusThreaded_multiple R A h, torusThreaded_multiple R A h, torusThreaded_multiple R A h,
    Chebyshev.C_add_two, mul_comm, map_sub, map_mul, aeval_X]

/-- The product-to-sum formula for two parallel pairs: no power of `A` enters. -/
theorem torusThreaded_mul_torusThreaded_of_det_eq_zero {p q r s : ℤ} (h : p * s - q * r = 0) :
    torusThreaded R A (p, q) * torusThreaded R A (r, s) =
      torusThreaded R A (p + r, q + s) + torusThreaded R A (p - r, q - s) := by
  have key := pts_of_det_eq_zero (z := A)
    (c := fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusCurve w.1 w.2))
    (family_neg R A) (v := (p, q)) (w := (r, s)) h
  unfold PTS at key
  have hd : det ((p, q) : ℤ × ℤ) (r, s) = 0 := h
  rw [hd, neg_zero, zp_zero, one_smul, one_smul] at key
  exact key

/-- The product-to-sum formula for two pairs of determinant `1`, the case of one crossing:
`(p, q)_T * (r, s)_T = A (p + r, q + s)_T + A⁻¹ (p - r, q - s)_T`. -/
theorem torusThreaded_mul_torusThreaded_of_det_eq_one {p q r s : ℤ} (h : p * s - q * r = 1) :
    torusThreaded R A (p, q) * torusThreaded R A (r, s) =
      (A : R) • torusThreaded R A (p + r, q + s) +
        ((A⁻¹ : Rˣ) : R) • torusThreaded R A (p - r, q - s) := by
  rw [torusThreaded_of_isCoprime R A (p := p) (q := q) ⟨s, -r, by linarith⟩,
    torusThreaded_of_isCoprime R A (p := r) (q := s) ⟨-q, p, by linarith⟩,
    torusThreaded_of_isCoprime R A (p := p + r) (q := q + s) ⟨s, -r, by linarith⟩,
    torusThreaded_of_isCoprime R A (p := p - r) (q := q - s) ⟨s, -r, by linarith⟩]
  exact curveClass_torusCurve_mul_of_det_eq_one R A h

/-- The product-to-sum formula for two pairs of determinant `-1`: the two powers of `A` are
exchanged. -/
theorem torusThreaded_mul_torusThreaded_of_det_eq_neg_one {p q r s : ℤ}
    (h : p * s - q * r = -1) :
    torusThreaded R A (p, q) * torusThreaded R A (r, s) =
      ((A⁻¹ : Rˣ) : R) • torusThreaded R A (p + r, q + s) +
        (A : R) • torusThreaded R A (p - r, q - s) := by
  have h' : p * (-s) - q * (-r) = 1 := by linarith
  have key := torusThreaded_mul_torusThreaded_of_det_eq_one R A h'
  have hn : torusThreaded R A (-r, -s) = torusThreaded R A (r, s) :=
    torusThreaded_neg R A (r, s)
  rw [hn, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_neg_eq_add, sub_neg_eq_add] at key
  rw [key, add_comm]

/-- The first circle factor times the second:
`(1, 0)_T * (0, 1)_T = A (1, 1)_T + A⁻¹ (1, -1)_T`. -/
theorem torusThreaded_one_zero_mul_zero_one :
    torusThreaded R A (1, 0) * torusThreaded R A (0, 1) =
      (A : R) • torusThreaded R A (1, 1) +
        ((A⁻¹ : Rˣ) : R) • torusThreaded R A (1, -1) := by
  have key := torusThreaded_mul_torusThreaded_of_det_eq_one R A
    (p := 1) (q := 0) (r := 0) (s := 1) (by norm_num)
  norm_num at key
  exact key

/-- The first case of the product-to-sum formula with two crossings, where the Chebyshev
polynomial enters: `(2, 0)_T * (0, 1)_T = A² (2, 1)_T + A⁻² (2, -1)_T`.  The product of two
parallel copies of the first circle factor with the second factor has two more terms, which the
constant `-2` of `T_2` removes. -/
theorem torusThreaded_two_zero_mul_zero_one :
    torusThreaded R A (2, 0) * torusThreaded R A (0, 1) =
      (A : R) ^ 2 • torusThreaded R A (2, 1) +
        ((A⁻¹ : Rˣ) : R) ^ 2 • torusThreaded R A (2, -1) := by
  have h1 := curveClass_torusCurve_mul_of_det_eq_one R A
    (p := 1) (q := 0) (r := 0) (s := 1) (by norm_num)
  have h2 := curveClass_torusCurve_mul_of_det_eq_one R A
    (p := 1) (q := 0) (r := 1) (s := 1) (by norm_num)
  have h3 := curveClass_torusCurve_mul_of_det_eq_one R A
    (p := 1) (q := 0) (r := -1) (s := 1) (by norm_num)
  have e1 := curveClass_torusCurve_neg R A 0 1
  have e2 := curveClass_torusCurve_neg R A 1 (-1)
  norm_num at h1 h2 h3 e1 e2
  rw [e1] at h2
  rw [e2] at h3
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have hA' : ((A⁻¹ : Rˣ) : R) * (A : R) = 1 := A.inv_mul
  rw [torusThreaded_two_zero,
    torusThreaded_of_isCoprime R A (p := 0) (q := 1) isCoprime_one_right,
    torusThreaded_of_isCoprime R A (p := 2) (q := 1) isCoprime_one_right,
    torusThreaded_of_isCoprime R A (p := 2) (q := -1) ⟨0, -1, by norm_num⟩,
    sub_mul, pow_two, mul_assoc, h1, mul_add, mul_smul_comm, mul_smul_comm, h2, h3, smul_add,
    smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hA, hA', one_smul, ← pow_two,
    ← pow_two, two_mul]
  abel

/-! ### The product-to-sum formula for all pairs, and its consequences in the sources -/

/-- The product-to-sum formula of the source, for all pairs of integers:
`(p, q)_T * (r, s)_T = A ^ (p s - q r) (p + r, q + s)_T + A ^ (-(p s - q r)) (p - r, q - s)_T`. -/
theorem torusThreaded_mul_torusThreaded (p q r s : ℤ) :
    torusThreaded R A (p, q) * torusThreaded R A (r, s) =
      ((A ^ (p * s - q * r) : Rˣ) : R) • torusThreaded R A (p + r, q + s) +
        ((A ^ (-(p * s - q * r)) : Rˣ) : R) • torusThreaded R A (p - r, q - s) :=
  Skein.torusThreaded_mul_torusThreaded_of_basis R A
    (fun _ _ _ _ h => curveClass_torusCurve_mul_of_det_eq_one R A h)
    (fun _ _ _ _ h => curveClass_torusCurve_add_mul_sub_of_det_eq_one R A h) p q r s

/-- The normal form to which the source reduces the case of two coprime pairs:
`(p, q)_T * (0, 1)_T = A ^ p (p, q + 1)_T + A ^ (-p) (p, q - 1)_T`. -/
theorem torusThreaded_mul_zero_one (p q : ℤ) :
    torusThreaded R A (p, q) * torusThreaded R A (0, 1) =
      ((A ^ p : Rˣ) : R) • torusThreaded R A (p, q + 1) +
        ((A ^ (-p) : Rˣ) : R) • torusThreaded R A (p, q - 1) := by
  have key := torusThreaded_mul_torusThreaded R A p q 0 1
  simpa using key

/-- The decomposition by which the source lowers the intersection number: if `u z - v w = 1`,
then `(u + w, v + z)_T = A⁻¹ (u, v)_T * (w, z)_T - A⁻² (u - w, v - z)_T`. -/
theorem torusThreaded_add_eq_smul_mul_sub {u v w z : ℤ} (h : u * z - v * w = 1) :
    torusThreaded R A (u + w, v + z) =
      ((A⁻¹ : Rˣ) : R) • (torusThreaded R A (u, v) * torusThreaded R A (w, z)) -
        ((A⁻¹ : Rˣ) : R) ^ 2 • torusThreaded R A (u - w, v - z) := by
  have key := torusThreaded_mul_torusThreaded R A u v w z
  rw [h] at key
  have hA' : ((A⁻¹ : Rˣ) : R) * (A : R) = 1 := A.inv_mul
  rw [key, zpow_one, zpow_neg, zpow_one, smul_add, smul_smul, smul_smul, hA', one_smul, ← pow_two]
  abel

/-- The two circle factors commute only up to the difference of the two diagonals:
`(1, 0)_T * (0, 1)_T - (0, 1)_T * (1, 0)_T = (A - A⁻¹) ((1, 1)_T - (1, -1)_T)`. -/
theorem torusThreaded_commutator :
    torusThreaded R A (1, 0) * torusThreaded R A (0, 1) -
        torusThreaded R A (0, 1) * torusThreaded R A (1, 0) =
      ((A : R) - ((A⁻¹ : Rˣ) : R)) •
        (torusThreaded R A (1, 1) - torusThreaded R A (1, -1)) := by
  have h1 := torusThreaded_mul_torusThreaded R A 1 0 0 1
  have h2 := torusThreaded_mul_torusThreaded R A 0 1 1 0
  have hn := torusThreaded_neg R A (1, -1)
  simp only [Prod.neg_mk, neg_neg] at hn
  norm_num at h1 h2
  rw [hn] at h2
  rw [h1, h2]
  module

/-- The relation of Bullock and Przytycki among the classes `x₁ = (1, 0)_T`, `x₂ = (0, 1)_T` and
`x₃ = (1, 1)_T` of three curves of the torus which meet in pairs once, where
`x₁ x₂ = A x₃ + A⁻¹ (1, -1)_T`:
`A² x₁² + A⁻² x₂² + A² x₃² - A x₁ x₂ x₃ - 2 A² - 2 A⁻² = 0`. -/
theorem torusThreaded_bullock_przytycki :
    (A : R) ^ 2 • torusThreaded R A (1, 0) ^ 2 +
        ((A⁻¹ : Rˣ) : R) ^ 2 • torusThreaded R A (0, 1) ^ 2 +
        (A : R) ^ 2 • torusThreaded R A (1, 1) ^ 2 -
        (A : R) • (torusThreaded R A (1, 0) * torusThreaded R A (0, 1) *
          torusThreaded R A (1, 1)) -
        (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) • 1 = 0 := by
  have h12 := torusThreaded_mul_torusThreaded R A 1 0 0 1
  have h11 := torusThreaded_mul_torusThreaded R A 1 0 1 0
  have h22 := torusThreaded_mul_torusThreaded R A 0 1 0 1
  have h33 := torusThreaded_mul_torusThreaded R A 1 1 1 1
  have h43 := torusThreaded_mul_torusThreaded R A 1 (-1) 1 1
  have hn := torusThreaded_neg R A (0, 2)
  have h0 := torusThreaded_zero_zero R A
  simp only [Prod.neg_mk, neg_zero] at hn
  norm_num at h12 h11 h22 h33 h43
  rw [h0] at h11 h22 h33
  rw [hn] at h43
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  rw [pow_two (torusThreaded R A (1, 0)), pow_two (torusThreaded R A (0, 1)),
    pow_two (torusThreaded R A (1, 1)), h12, h11, h22, h33, add_mul, smul_mul_assoc,
    smul_mul_assoc, h33, h43]
  have e1 : (A : R) * (((A⁻¹ : Rˣ) : R) * (A : R) ^ 2) = (A : R) ^ 2 := by
    rw [← mul_assoc, hA, one_mul]
  have e2 : (A : R) * (((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) ^ 2) = ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← mul_assoc, hA, one_mul]
  have e3 : (2 : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) =
      (2 : R) • 1 := by
    rw [two_smul, one_add_one_eq_two]
  simp only [smul_add, smul_smul, e1, e2, e3]
  module

/-! ### Threaded Chebyshev polynomials and the quantum torus -/

/-- The product of the threadings of the `n`-th Chebyshev polynomial along the two circle
factors, for every `A`: `(n, 0)_T * (0, n)_T = A ^ (n²) (n, n)_T + A ^ (-n²) (n, -n)_T`. -/
theorem torusThreaded_mul_self_index (n : ℤ) :
    torusThreaded R A (n, 0) * torusThreaded R A (0, n) =
      ((A ^ (n * n) : Rˣ) : R) • torusThreaded R A (n, n) +
        ((A ^ (-(n * n)) : Rˣ) : R) • torusThreaded R A (n, -n) := by
  have key := torusThreaded_mul_torusThreaded R A n 0 0 n
  simpa using key

/-- If `A ^ (2 n) = 1`, the `n`-th multiple of a pair commutes with every threaded element: the
threading of the `n`-th Chebyshev polynomial along a curve of the torus commutes with all
threaded curves. -/
theorem torusThreaded_commute_of_zpow_eq_one {n : ℤ} (hA : A ^ (2 * n) = 1) (p q r s : ℤ) :
    Commute (torusThreaded R A (n * p, n * q)) (torusThreaded R A (r, s)) := by
  have h1 := torusThreaded_mul_torusThreaded R A (n * p) (n * q) r s
  have h2 := torusThreaded_mul_torusThreaded R A r s (n * p) (n * q)
  have hn := torusThreaded_neg R A (r - n * p, s - n * q)
  simp only [Prod.neg_mk, neg_sub] at hn
  have e1 : A ^ (n * p * s - n * q * r) = A ^ (-(n * p * s - n * q * r)) := by
    have : A ^ (n * p * s - n * q * r) * A ^ (n * p * s - n * q * r) = 1 := by
      rw [← zpow_add, show n * p * s - n * q * r + (n * p * s - n * q * r) =
        2 * n * (p * s - q * r) by ring, zpow_mul, hA, one_zpow]
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left this
  have e2 : r * (n * q) - s * (n * p) = -(n * p * s - n * q * r) := by ring
  unfold Commute SemiconjBy
  rw [h1, h2, e2, neg_neg, ← hn, e1, add_comm r (n * p), add_comm s (n * q)]

/-- The threaded elements have the formal properties of the elements `e (p, q) + e (-p, -q)` of
the quantum torus: the value `2` at `(0, 0)`, invariance under negation and the product-to-sum
formula. -/
theorem isThreadedFamily_torusThreaded : IsThreadedFamily A (torusThreaded R A) :=
  ⟨torusThreaded_zero_zero R A, torusThreaded_neg R A,
    fun v w => torusThreaded_mul_torusThreaded R A v.1 v.2 w.1 w.2⟩

/-- The half of the isomorphism of the source that the product-to-sum formula gives: a map of
algebras from the symmetric part of the quantum torus to the skein algebra of the torus that
sends `e (p, q) + e (-p, -q)` to `(p, q)_T` for all integers `p`, `q`. Neither injectivity nor
surjectivity is claimed. -/
theorem exists_algHom_symmetricSubalgebra :
    ∃ ψ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[R]
        SkeinAlgebra Surface.torusOrientation R A,
      ∀ p q : ℤ, ψ (QuantumTorus.threaded A detForm (p, q)) = torusThreaded R A (p, q) := by
  obtain ⟨b, hb⟩ := exists_basis_symmetricSubalgebra (R := R) A detForm
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_basis (isThreadedFamily_threaded A) b hb
    (isThreadedFamily_torusThreaded R A)
  exact ⟨ψ, fun p q => hψ (p, q)⟩

/-! ### The augmentation at `A + A⁻¹ = 1`, and what the threaded elements are not -/

/-- Under the augmentation of the skein algebra at a parameter with `A + A⁻¹ = 1`, which sends
the class of every link to `1`, the `n`-th multiple of a coprime pair goes to the value of the
`n`-th Chebyshev polynomial at `1`. -/
theorem augmentation_torusThreaded_multiple (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) {p q : ℤ}
    (h : IsCoprime p q) (n : ℤ) :
    SkeinAlgebra.augmentation Surface.torusOrientation R A hA
        (torusThreaded R A (n * p, n * q)) = (Chebyshev.C R n).eval 1 := by
  rw [torusThreaded_multiple R A h, ← aeval_algHom_apply]
  have h1 : SkeinAlgebra.augmentation Surface.torusOrientation R A hA
      (curveClass Surface.torusOrientation R A (torusCurve p q)) = 1 :=
    SkeinAlgebra.augmentation_mk _ _ _ _ _
  rw [h1, coe_aeval_eq_eval]

/-- The element of the pair `(2, 0)` is not the square of the class of the first circle factor:
threading a curve twice is not taking two parallel copies of it. -/
theorem torusThreaded_two_zero_ne_sq :
    torusThreaded ℂ SixthRoot.unit (2, 0) ≠
      curveClass Surface.torusOrientation ℂ SixthRoot.unit (torusCurve 1 0) ^ 2 := by
  intro h
  have h2 := torusThreaded_two_zero ℂ SixthRoot.unit
  rw [h] at h2
  have h3 := congrArg (SkeinAlgebra.augmentation Surface.torusOrientation ℂ SixthRoot.unit
    SixthRoot.unit_add_inv) h2
  have h1 : SkeinAlgebra.augmentation Surface.torusOrientation ℂ SixthRoot.unit
      SixthRoot.unit_add_inv
      (curveClass Surface.torusOrientation ℂ SixthRoot.unit (torusCurve 1 0)) = 1 :=
    SkeinAlgebra.augmentation_mk _ _ _ _ _
  rw [map_sub, map_pow, h1, map_ofNat] at h3
  norm_num at h3

/-- The element of the pair `(2, 0)` is not the class of the set `torusCurve 2 0`, which is the
first circle factor. -/
theorem torusThreaded_two_zero_ne_curveClass :
    torusThreaded ℂ SixthRoot.unit (2, 0) ≠
      curveClass Surface.torusOrientation ℂ SixthRoot.unit (torusCurve 2 0) := by
  intro h
  have h2 := torusThreaded_two_zero ℂ SixthRoot.unit
  rw [h] at h2
  have h3 := congrArg (SkeinAlgebra.augmentation Surface.torusOrientation ℂ SixthRoot.unit
    SixthRoot.unit_add_inv) h2
  have h1 : ∀ C : Set (Circle × Circle),
      SkeinAlgebra.augmentation Surface.torusOrientation ℂ SixthRoot.unit
      SixthRoot.unit_add_inv (curveClass Surface.torusOrientation ℂ SixthRoot.unit C) = 1 :=
    fun C => SkeinAlgebra.augmentation_mk _ _ _ _ _
  rw [map_sub, map_pow, h1, h1, map_ofNat] at h3
  norm_num at h3

/-- The element of the pair `(0, 0)` is not the unit, the class of the empty link. -/
theorem torusThreaded_zero_zero_ne_one : torusThreaded ℂ SixthRoot.unit (0, 0) ≠ 1 := by
  intro h
  have h2 := torusThreaded_zero_zero ℂ SixthRoot.unit
  rw [h] at h2
  have h3 := congrArg (SkeinAlgebra.augmentation Surface.torusOrientation ℂ SixthRoot.unit
    SixthRoot.unit_add_inv) h2
  rw [map_one, map_ofNat] at h3
  norm_num at h3

/-! ### The threaded elements are determined by the recursion of the source -/

/-- A family of elements of the skein algebra of the torus with the value `2` at `(0, 0)`, the
class of the curve at every coprime pair and the recursion `T_{n + 2} = T_{n + 1} T_1 - T_n`
along every coprime pair is the family of the threaded elements. -/
theorem eq_torusThreaded_of_recursion (F : ℤ × ℤ → SkeinAlgebra Surface.torusOrientation R A)
    (h0 : F (0, 0) = 2)
    (h1 : ∀ p q : ℤ, IsCoprime p q →
      F (p, q) = curveClass Surface.torusOrientation R A (torusCurve p q))
    (hrec : ∀ p q : ℤ, IsCoprime p q → ∀ n : ℕ,
      F (((n : ℤ) + 2) * p, ((n : ℤ) + 2) * q) =
        F (((n : ℤ) + 1) * p, ((n : ℤ) + 1) * q) *
            curveClass Surface.torusOrientation R A (torusCurve p q) -
          F ((n : ℤ) * p, (n : ℤ) * q)) :
    F = torusThreaded R A := by
  funext v
  obtain ⟨n, ⟨p, q⟩, hu, rfl⟩ := exists_eq_smul_primitive v
  have hu' : IsCoprime p q := hu
  have key : ∀ k : ℕ,
      F ((k : ℤ) * p, (k : ℤ) * q) = torusThreaded R A ((k : ℤ) * p, (k : ℤ) * q) ∧
      F (((k : ℤ) + 1) * p, ((k : ℤ) + 1) * q) =
        torusThreaded R A (((k : ℤ) + 1) * p, ((k : ℤ) + 1) * q) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp only [Nat.cast_zero, zero_mul]
        rw [h0, torusThreaded_zero_zero]
      · simp only [Nat.cast_zero, zero_add, one_mul]
        rw [h1 p q hu', torusThreaded_of_isCoprime R A hu']
    | succ k ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      have e : ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 2 := by push_cast; ring
      rw [e, hrec p q hu' k, torusThreaded_add_two R A hu', ih.1, ih.2]
  exact (key n).1

end TorusThreadedSanity

end Skein
