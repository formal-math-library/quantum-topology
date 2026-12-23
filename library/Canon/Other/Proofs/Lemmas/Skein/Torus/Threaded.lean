import Canon.Other.Proofs.Skein.Torus.Threaded

/-!
# Threaded curves at multiples of primitive pairs

The threaded element at a multiple of a primitive pair is the Chebyshev polynomial of the curve of
that slope, whatever the sign of the multiple, as curves carry no direction.
-/

noncomputable section

open scoped Manifold ContDiff
open Polynomial

namespace Canon.Skein.Torus

variable {R : Type*} [CommRing R] (A : Rˣ)

lemma mk_curve_congr {p q p' q' : ℤ} (h : IsCoprime p q) (h' : IsCoprime p' q') (hp : p = p')
    (hq : q = q') :
    SkeinAlgebra.mk orientation R A (curve 1 p q h).flatLift =
      SkeinAlgebra.mk orientation R A (curve 1 p' q' h').flatLift := by
  subst hp hq
  rfl

/-- The threaded element at the zero pair is `2`. -/
theorem threaded_zero_zero : threaded A 0 0 = 2 := by
  rw [threaded, dif_pos (by simp)]

/-- At a primitive pair the threaded element is the class of the curve. -/
theorem threaded_of_isCoprime (p q : ℤ) (h : IsCoprime p q) :
    threaded A p q = SkeinAlgebra.mk orientation R A (curve 1 p q h).flatLift := by
  have hg : Int.gcd p q = 1 := Int.isCoprime_iff_gcd_eq_one.1 h
  rw [threaded, dif_neg (by omega)]
  simp only [hg, Nat.cast_one, Chebyshev.C_one, aeval_X]
  exact mk_curve_congr A _ _ (by simp) (by simp)

/-- Multiplying a primitive slope by `n` threads the Chebyshev polynomial of degree `n`. -/
theorem threaded_multiple (p q : ℤ) (h : IsCoprime p q) (n : ℕ) (hn : 0 < n) :
    threaded A (n * p) (n * q) =
      aeval (threaded A p q) (Chebyshev.C R n) := by
  have hg : Int.gcd ((n : ℤ) * p) ((n : ℤ) * q) = n := by
    rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1 h, mul_one, Int.natAbs_natCast]
  have hn' : (n : ℤ) ≠ 0 := by omega
  rw [threaded_of_isCoprime A p q h, threaded, dif_neg (by omega),
    mk_curve_congr A _ h (by rw [hg, Int.mul_ediv_cancel_left _ hn'])
      (by rw [hg, Int.mul_ediv_cancel_left _ hn']), hg]

/-- Opposite slopes give the same class of curves. -/
theorem curve_neg_class (p q : ℤ) (h : IsCoprime p q) (h' : IsCoprime (-p) (-q)) :
    SkeinAlgebra.mk orientation R A (curve 1 (-p) (-q) h').flatLift =
      SkeinAlgebra.mk orientation R A (curve 1 p q h).flatLift := by
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ _ _
    (.rel _ _ (FramedLink.IsotopyStep.of_band_eq (Equiv.refl _) (fun _ => true) fun i t => ?_))
  change SimpleClosedCurve.flatBand _ (-t) = SimpleClosedCurve.flatBand _ t
  exact congrArg
      (fun x => (equivTangentBundleProd ((𝓡 1).prod (𝓡 1)) Torus 𝓘(ℝ) openUnitInterval).symm
    (⟨x, 0⟩, ⟨middleHeight, (1 : ℝ)⟩)) (by simp [curve, line] : (curve 1 p q h).toFun (-t) =
      (curve 1 (-p) (-q) h').toFun t)

/-- Curves carry no direction, so opposite pairs give the same threaded element. -/
theorem threaded_neg (p q : ℤ) : threaded A (-p) (-q) = threaded A p q := by
  have hg : Int.gcd (-p) (-q) = Int.gcd p q := by simp [Int.gcd_neg, Int.neg_gcd]
  by_cases h0 : Int.gcd p q = 0
  · rw [threaded, threaded, dif_pos (hg.trans h0), dif_pos h0]
  · have hp := Int.neg_ediv_of_dvd (Int.gcd_dvd_left p q)
    have hq := Int.neg_ediv_of_dvd (Int.gcd_dvd_right p q)
    rw [threaded, threaded, dif_neg (hg ▸ h0), dif_neg h0,
      mk_curve_congr A _ ((Int.isCoprime_iff_gcd_eq_one.2
        (Int.gcd_div_gcd_div_gcd (Nat.pos_of_ne_zero h0))).neg_neg) (by rw [hg, hp])
        (by rw [hg, hq]), curve_neg_class, hg]

/-- The threaded element at an integer multiple of a primitive pair. -/
theorem threaded_zsmul (p q : ℤ) (h : IsCoprime p q) (n : ℤ) :
    threaded A (n * p) (n * q) = aeval (threaded A p q) (Chebyshev.C R n) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
    rw [neg_mul, neg_mul, threaded_neg, threaded_multiple A p q h m (by omega), Chebyshev.C_neg]
  · rw [zero_mul, zero_mul, threaded_zero_zero, Chebyshev.C_zero, map_ofNat]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    exact threaded_multiple A p q h m (by omega)

end Canon.Skein.Torus
