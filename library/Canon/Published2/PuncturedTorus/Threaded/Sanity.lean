/-
Tests for the threaded curves of the once-punctured torus.
-/
import Canon.Published2.PuncturedTorus.Threaded
import Canon.Published2.SkeinAlgebraMap
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Skein.TorusMulticurve
import Canon.Skein.TorusThreaded

/-!
# Tests for the threaded curves of the once-punctured torus

* Values: `(0, 0)_T = 2`, the class of the curve for a coprime pair, `(2, 0)_T = (1, 0)² - 2`, and
  `T_g` of the curve for `g` times a coprime pair.
* The elements of the torus: the inclusion of the punctured torus in the torus sends `(p, q)_T` to
  the element `(p, q)_T` of the torus, `Skein.torusThreaded`.
* Properties: `(-p, -q)_T = (p, q)_T`; `(1, 0)_T (0, 1)_T = A (1, 1)_T + A⁻¹ (1, -1)_T`.
* Non-example: the class of two parallel copies of a curve is not the threaded curve.
-/

namespace Published2.PuncturedTorus.ThreadedSanity

open scoped Manifold
open Polynomial Skein

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The element of the pair `(0, 0)` is `2`. -/
theorem threaded_zero : threaded o R A 0 = 2 := by
  simp [threaded, map_ofNat]

/-- The element of a coprime pair is the class of the curve of that slope. -/
theorem threaded_of_isCoprime {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) :
    threaded o R A v = curveClass o R A (puncturedTorusMulticurve v) := by
  simp [threaded, Int.isCoprime_iff_gcd_eq_one.1 hv]

/-- The element of `g` times a coprime pair `u` is `T_g` of the curve of slope `u`. -/
theorem threaded_smul {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (g : ℕ) :
    threaded o R A ((g : ℤ) • u) = aeval (threaded o R A u) (Chebyshev.C R g) := by
  have hgcd : Int.gcd ((g : ℤ) • u).1 ((g : ℤ) • u).2 = g := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, Int.gcd_mul_left,
      Int.isCoprime_iff_gcd_eq_one.1 hu, Int.natAbs_natCast, mul_one]
  rw [threaded_of_isCoprime o R A hu, threaded, hgcd]
  rcases Nat.eq_zero_or_pos g with rfl | hpos
  · simp [map_ofNat]
  · have hg : (g : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, Int.mul_ediv_cancel_left _ hg,
      Int.mul_ediv_cancel_left _ hg]

/-- The value `(2, 0)_T = (1, 0)² - 2`. -/
theorem threaded_two_zero :
    threaded o R A (2, 0) = curveClass o R A (puncturedTorusMulticurve (1, 0)) ^ 2 - 2 := by
  have h := threaded_smul o R A (u := (1, 0)) isCoprime_one_left 2
  rw [threaded_of_isCoprime o R A (v := (1, 0)) isCoprime_one_left] at h
  simpa [Chebyshev.C_two, map_ofNat] using h

/-- The pairs `v` and `-v` have the same element. -/
theorem threaded_neg (v : ℤ × ℤ) : threaded o R A (-v) = threaded o R A v := by
  have h : ((-v).1 / (Int.gcd (-v).1 (-v).2 : ℤ), (-v).2 / (Int.gcd (-v).1 (-v).2 : ℤ)) =
      -(v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ)) := by
    simp only [Prod.fst_neg, Prod.snd_neg, Int.gcd_neg, Int.neg_gcd, Prod.neg_mk]
    rw [Int.neg_ediv_of_dvd (Int.gcd_dvd_left ..), Int.neg_ediv_of_dvd (Int.gcd_dvd_right ..)]
  rw [threaded, h, puncturedTorusMulticurve_neg]
  simp [threaded]

/-- **Filling in the puncture.** The inclusion of the punctured torus in the torus sends the
threaded curve `(p, q)_T` to the threaded curve `(p, q)_T` of the torus. -/
theorem map_threaded (ho : o.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle)) (v : ℤ × ℤ) :
    Published2.SkeinAlgebra.map contMDiff_subtype_val Subtype.val_injective ho R A
        (threaded o R A v) = torusThreaded R A v := by
  by_cases hv : v = 0
  · subst hv
    rw [threaded_zero, map_ofNat]
    simp [torusThreaded, map_ofNat]
  · obtain ⟨-, hco, -, -⟩ := gcd_pos_and_isCoprime_div_gcd hv
    have h := map_curveClass_puncturedTorusMulticurve o R A ho
      (v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ))
    rw [curveClass_torusMulticurve_of_isCoprime R A _ hco] at h
    rw [threaded, ← Polynomial.aeval_algHom_apply]
    exact congrArg (fun x => aeval x (Chebyshev.C R (Int.gcd v.1 v.2 : ℤ))) h

/-- The product of two curves that cross once, for the orientation restricted from the torus. -/
theorem threaded_one_zero_mul_threaded_zero_one
    (ho : o.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle)) :
    threaded o R A (1, 0) * threaded o R A (0, 1) =
      (A : R) • threaded o R A (1, 1) + ((A⁻¹ : Rˣ) : R) • threaded o R A (1, -1) := by
  rw [threaded_of_isCoprime o R A (v := (1, 0)) isCoprime_one_left,
    threaded_of_isCoprime o R A (v := (0, 1)) isCoprime_one_right,
    threaded_of_isCoprime o R A (v := (1, 1)) isCoprime_one_left,
    threaded_of_isCoprime o R A (v := (1, -1)) isCoprime_one_left]
  exact curveClass_puncturedTorusMulticurve_mul_of_det_eq_one o R A ho (u := (1, 0)) (w := (0, 1))
    (by norm_num)

/-- Over the complex numbers, at a sixth root of unity, the class of two parallel copies of the
curve of slope `(1, 0)` is not the threaded curve `(2, 0)_T`. -/
theorem curveClass_ne_threaded :
    curveClass o ℂ SixthRoot.unit (puncturedTorusMulticurve (2, 0)) ≠
      threaded o ℂ SixthRoot.unit (2, 0) := by
  intro h
  have h1 : ∀ C : Set Surface.puncturedTorus,
      SkeinAlgebra.augmentation o ℂ SixthRoot.unit SixthRoot.unit_add_inv
        (curveClass o ℂ SixthRoot.unit C) = 1 :=
    fun C => SkeinAlgebra.augmentation_mk _ _ _ _ _
  have h2 := congrArg (SkeinAlgebra.augmentation o ℂ SixthRoot.unit SixthRoot.unit_add_inv) h
  rw [threaded_two_zero, map_sub, map_pow, h1, h1, map_ofNat] at h2
  norm_num at h2

end Published2.PuncturedTorus.ThreadedSanity
