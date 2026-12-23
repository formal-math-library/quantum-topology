/-
The product-to-sum formula for Chebyshev-threaded curves in the twice-punctured disc: statement.
-/
import Canon.Skein.Algebra
import Canon.Skein.Threading
import Canon.Skein.TwicePuncturedDisc.Loops
import Canon.Skein.TwicePuncturedDisc.Orientation
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The product-to-sum formula for Chebyshev-threaded curves

The miraculous cancellation of Bonahon and Wong in the skein algebra of the twice-punctured disc:
when `ξ ^ 4` is a primitive `N`-th root of unity, threading the Chebyshev polynomial `T_N` along
the figure-eight knot gives only two of the many terms that the skein relation produces, the
threaded loop around both holes and the product of the threaded loops around each hole.
-/

namespace Skein.TwicePuncturedDisc

/-- **The product-to-sum formula for Chebyshev-threaded curves** (Proposition 6.1 of Lê's *On
Kauffman bracket skein modules at roots of unity*, Lemma 14 of Bonahon and Wong's
*Representations of the Kauffman bracket skein algebra I*).

Let `N` be a positive integer and `ξ` a complex number such that `ξ ^ 4` is a primitive `N`-th
root of unity.  In the Kauffman bracket skein algebra of the twice-punctured disc over `ℂ` with
parameter `A = ξ`, let `T_N` be the Chebyshev polynomial with `T_0 = 2`, `T_1 = z` and
`T_n = z T_(n-1) - T_(n-2)`, threaded along the loops `x₁`, `x₂` around the two holes, the
loop `y` around both, and the figure-eight knots `γ` and `γ̄`, all five with the vertical
framing.  Then
`T_N(γ) = ξ ^ (-N²) T_N(y) + ξ ^ (N²) T_N(x₁) T_N(x₂)` and
`T_N(γ̄) = ξ ^ (N²) T_N(y) + ξ ^ (-N²) T_N(x₁) T_N(x₂)`.

Catalogue: qt-prop-bonahon-wong-miraculous-cancellation-product-to-sum-formula
First proved or stated (we believe): Bonahon, Wong (2016), Representations of the Kauffman bracket skein algebra I: Invariants and miraculous cancellations. -/
theorem chebyshev_eightLoop (N : ℕ) (hN : 0 < N) (ξ : ℂˣ)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) :
    (thread _ ξ (Polynomial.Chebyshev.C ℂ N) (fun _ : Fin 1 => eightLoop) :
        SkeinModule (thickenedOrientation orientation) ℂ ξ) =
      (ξ : ℂ) ^ (-(N : ℤ) ^ 2) •
          thread _ ξ (Polynomial.Chebyshev.C ℂ N) (fun _ : Fin 1 => outerLoop) +
        (ξ : ℂ) ^ ((N : ℤ) ^ 2) •
          (thread _ ξ (Polynomial.Chebyshev.C ℂ N) (fun _ : Fin 1 => firstLoop) *
            thread _ ξ (Polynomial.Chebyshev.C ℂ N) (fun _ : Fin 1 => secondLoop)) ∧
    (thread _ ξ (Polynomial.Chebyshev.C ℂ N) (fun _ : Fin 1 => eightLoopBar) :
        SkeinModule (thickenedOrientation orientation) ℂ ξ) =
      (ξ : ℂ) ^ ((N : ℤ) ^ 2) •
          thread _ ξ (Polynomial.Chebyshev.C ℂ N) (fun _ : Fin 1 => outerLoop) +
        (ξ : ℂ) ^ (-(N : ℤ) ^ 2) •
          (thread _ ξ (Polynomial.Chebyshev.C ℂ N) (fun _ : Fin 1 => firstLoop) *
            thread _ ξ (Polynomial.Chebyshev.C ℂ N) (fun _ : Fin 1 => secondLoop)) :=
  sorry

end Skein.TwicePuncturedDisc
