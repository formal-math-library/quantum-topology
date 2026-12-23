import Mathlib.Data.ZMod.Basic
import Canon.Other.Proofs.Lemmas.Skein.Torus.LinearAutomorphism
import Canon.Other.Proofs.Lemmas.Skein.Torus.ProductToSum
import Canon.Other.Proofs.Lemmas.Skein.Torus.Threaded
import Canon.Other.Proofs.Lemmas.Skein.Torus.TwoCrossings

/-!
# The product-to-sum formula on the torus

The two diagram computations, moved by linear automorphisms of the torus, give the formula for
pairs of determinant one and for primitive pairs of determinant two, hence for all pairs.
-/

noncomputable section

open Polynomial

namespace Canon.Skein.Torus

variable {R : Type*} [CommRing R] (A : Rˣ)

lemma isThreaded_threaded : ProductToSum.IsThreaded R fun v : ℤ × ℤ => threaded A v.1 v.2 :=
  fun n x hx => by simpa using threaded_zsmul A x.1 x.2 hx n

/-- Primitive pairs with an even determinant agree modulo `2`. -/
lemma two_dvd_sub_of_det_eq_two {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s)
    (h : p * s - q * r = 2) : (2 ∣ p - r) ∧ 2 ∣ q - s := by
  have odd : ∀ {a b : ℤ}, IsCoprime a b → ¬((a : ZMod 2) = 0 ∧ (b : ZMod 2) = 0) := by
    rintro a b hab ⟨ha, hb⟩
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
    have := hab.isUnit_of_dvd' (x := (2 : ℤ)) (by exact_mod_cast ha) (by exact_mod_cast hb)
    simp [Int.isUnit_iff] at this
  have key : ∀ a b c d : ZMod 2, ¬(a = 0 ∧ b = 0) → ¬(c = 0 ∧ d = 0) → a * d - b * c = 0 →
      a - c = 0 ∧ b - d = 0 := by decide
  have := key p q r s (odd hpq) (odd hrs) (by
    rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, h]; decide)
  rw [← Int.cast_sub, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  exact_mod_cast this

lemma holds_of_det_eq_one {v w : ℤ × ℤ} (h : ProductToSum.det v w = 1) :
    ProductToSum.Holds A (fun v : ℤ × ℤ => threaded A v.1 v.2) v w := by
  obtain ⟨p, q⟩ := v
  obtain ⟨r, s⟩ := w
  simp only [ProductToSum.det] at h
  have hv : IsCoprime p q := ⟨s, -r, by linear_combination h⟩
  have hw : IsCoprime r s := ⟨-q, p, by linear_combination h⟩
  have hadd : IsCoprime (p + r) (q + s) := ⟨-q, p, by linear_combination h⟩
  have hsub : IsCoprime (p - r) (q - s) := ⟨s, -r, by linear_combination h⟩
  have hdet : p * s - r * q = 1 := by linear_combination h
  have e := congrArg (skeinLinearMap A hdet) (longitude_mul_meridian A)
  simp only [map_mul, map_add, map_smul] at e
  rw [skeinLinearMap_curve A hdet (p := 1) (q := 0) _ hv (by ring) (by ring),
    skeinLinearMap_curve A hdet (p := 0) (q := 1) _ hw (by ring) (by ring),
    skeinLinearMap_curve A hdet (p := 1) (q := 1) _ hadd (by ring) (by ring),
    skeinLinearMap_curve A hdet (p := 1) (q := -1) _ hsub (by ring) (by ring)] at e
  simp only [ProductToSum.Holds, ProductToSum.det, h, zpow_one, zpow_neg, Prod.mk_add_mk,
    Prod.mk_sub_mk, threaded_of_isCoprime A _ _ hv, threaded_of_isCoprime A _ _ hw,
    threaded_of_isCoprime A _ _ hadd, threaded_of_isCoprime A _ _ hsub]
  exact e

lemma holds_of_det_eq_two {v w : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (hw : IsCoprime w.1 w.2)
    (h : ProductToSum.det v w = 2) :
    ProductToSum.Holds A (fun v : ℤ × ℤ => threaded A v.1 v.2) v w := by
  obtain ⟨p, q⟩ := v
  obtain ⟨r, s⟩ := w
  simp only [ProductToSum.det] at h hv hw
  obtain ⟨⟨a, ha⟩, c, hc⟩ := two_dvd_sub_of_det_eq_two hv hw h
  obtain ⟨b, rfl⟩ : ∃ b, r = b - a := ⟨r + a, by ring⟩
  obtain ⟨d, rfl⟩ : ∃ d, s = d - c := ⟨s + c, by ring⟩
  obtain rfl : p = a + b := by linarith
  obtain rfl : q = c + d := by linarith
  have hdet : a * d - b * c = 1 := by linarith
  have hac : IsCoprime a c := ⟨d, -b, by linear_combination hdet⟩
  have hbd : IsCoprime b d := ⟨-c, a, by linear_combination hdet⟩
  have e := congrArg (skeinLinearMap A hdet) (diagonal_mul_antidiagonal A)
  simp only [map_mul, map_add, map_sub, map_smul, map_pow, map_one] at e
  rw [skeinLinearMap_curve A hdet (p := 1) (q := 1) _ hv (by ring) (by ring),
    skeinLinearMap_curve A hdet (p := -1) (q := 1) _ hw (by ring) (by ring),
    skeinLinearMap_curve A hdet (p := 0) (q := 1) _ hbd (by ring) (by ring),
    skeinLinearMap_curve A hdet (p := 1) (q := 0) _ hac (by ring) (by ring)] at e
  have two : ∀ {x y : ℤ} (hxy : IsCoprime x y), threaded A (2 * x) (2 * y) =
      SkeinAlgebra.mk orientation R A (curve 1 x y hxy).flatLift ^ 2 - 2 := fun hxy => by
    rw [threaded_zsmul A _ _ hxy 2, threaded_of_isCoprime A _ _ hxy]
    simp [Chebyshev.C_two, map_ofNat]
  simp only [ProductToSum.Holds, ProductToSum.det, h, Prod.mk_add_mk, Prod.mk_sub_mk,
    threaded_of_isCoprime A _ _ hv, threaded_of_isCoprime A _ _ hw,
    show a + b + (b - a) = 2 * b by ring, show c + d + (d - c) = 2 * d by ring,
    show a + b - (b - a) = 2 * a by ring, show c + d - (d - c) = 2 * c by ring, two hac, two hbd]
  rw [e, zpow_ofNat, zpow_neg, zpow_ofNat, ← inv_pow,
    show (2 : SkeinAlgebra orientation R A) = (2 : R) • 1 by rw [two_smul, one_add_one_eq_two]]
  simp only [Units.val_pow_eq_pow_val]
  module

/-- The product-to-sum formula over any commutative ring and unit. -/
theorem threaded_mul_threaded (p q r s : ℤ) :
    threaded A p q * threaded A r s =
      ((A ^ (p * s - q * r) : Rˣ) : R) • threaded A (p + r) (q + s) +
        ((A ^ (-(p * s - q * r)) : Rˣ) : R) • threaded A (p - r) (q - s) :=
  ProductToSum.holds_all (isThreaded_threaded A) (fun _ _ h => holds_of_det_eq_one A h)
    (fun _ _ hv hw h => holds_of_det_eq_two A hv hw h) (p, q) (r, s)

end Canon.Skein.Torus
