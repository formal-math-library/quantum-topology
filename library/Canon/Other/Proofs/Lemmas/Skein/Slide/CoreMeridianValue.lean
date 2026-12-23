import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreColour

/-!
# Killing the colours of a core by a polynomial in its meridian

If a polynomial threaded along a meridian vanishes at the eigenvalues of the meridian on the
colours `1, …, M - 1`, a combination of the colours below `M` along the core leaves only its part
of colour zero, which is a multiple of the empty link.

## Main results

* `Canon.SolidTorus.threadEach_coreMeridian_eq_smul`
-/

noncomputable section

open Module Real Set Function Canon.Skein Canon.SkeinModule
open scoped Manifold ContDiff Topology Polynomial

namespace Canon.SolidTorus

variable {R : Type*} [CommRing R] {A : Rˣ}

variable (A) in
/-- The eigenvalue of a meridian on the colour `n` of the core. -/
def meridianValue (n : ℕ) : R :=
  -((A ^ (2 * (n : ℤ) + 2) : Rˣ) : R) - ((A ^ (-(2 * (n : ℤ) + 2)) : Rˣ) : R)

/-- The core threaded by colours below `M`, linked by a meridian threaded by a polynomial which
kills the positive ones, is a multiple of the empty link. -/
theorem threadEach_coreMeridian_eq_smul {ρ : ℝ} (hρ : 0 < ρ) (b : ℕ → R) {M : ℕ} (hM : 1 ≤ M)
    {Q : R[X]} (hQ : ∀ n, 1 ≤ n → n < M → Q.eval (meridianValue A n) = 0) :
    threadEach orientation A (coreMeridian ρ hρ)
        ![∑ k ∈ Finset.range M, Polynomial.C (b k) * Polynomial.Chebyshev.S R k, Q] =
      (b 0 * Q.eval (meridianValue A 0)) •
        SkeinModule.mk orientation R A (FramedLink.emptyLink _ _) := by
  rw [threadEach_coreMeridian, map_sum, Finset.sum_mul, map_sum,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hM) fun k hk hk0 => ?_]
  · rw [← Polynomial.smul_eq_C_mul, map_smul, smul_mul_assoc, map_smul,
      shellMap_colour_mul_aeval, ← meridianValue, smul_smul]
    congr 1
    rw [show Polynomial.aeval (shearedCurve A 0 (1, 0))
      (Polynomial.Chebyshev.S R ((0 : ℕ) : ℤ)) = (1 : SkeinAlgebra Skein.Torus.orientation R A) by
        simp, SkeinAlgebra.one_eq_mk, shellMap_mk]
    exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
      ((iUnion_eq_empty.2 fun i => i.elim0).trans (iUnion_eq_empty.2 fun i => i.elim0).symm))
  · rw [← Polynomial.smul_eq_C_mul, map_smul, smul_mul_assoc, map_smul,
      shellMap_colour_mul_aeval, ← meridianValue, hQ k (Nat.one_le_iff_ne_zero.2 hk0)
          (Finset.mem_range.1 hk),
      zero_smul, smul_zero]

/-- A meridian threaded by a polynomial about the core of the colour `n` is the value at the
eigenvalue times the coloured core. -/
theorem threadEach_coreMeridian_colour {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (Q : R[X]) :
    threadEach orientation A (coreMeridian ρ hρ) ![Polynomial.Chebyshev.S R (n : ℤ), Q] =
      Q.eval (meridianValue A n) •
        threadEach orientation A (coreLink 0) fun _ => Polynomial.Chebyshev.S R (n : ℤ) := by
  rw [threadEach_coreMeridian, shellMap_colour_mul_aeval, ← meridianValue, threadEach_coreLink]

end Canon.SolidTorus
