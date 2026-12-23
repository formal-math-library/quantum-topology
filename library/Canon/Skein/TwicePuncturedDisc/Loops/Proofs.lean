/-
The product-to-sum formula for Chebyshev-threaded curves in the twice-punctured disc: proof.
-/
import Canon.Skein.TwicePuncturedDisc.Loops.Statements
import Canon.Lemmas.Skein.TwicePuncturedDisc.ChebyshevAssembly
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingEight
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingKinkThread
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingLoopThreads

/-!
# The product-to-sum formula for Chebyshev-threaded curves: proof

The thickened once-punctured torus is embedded in the thickened twice-punctured disc as a
plumbing of two bands.  The embedding carries the curves of slopes `(1, 1)`, `(0, 1)` and
`(1, 0)` of the punctured torus to the loops `x₁`, `x₂` around the holes and to the figure-eight
knot `γ`, and the curve of slope `(1, 2)` to the loop `y` around both holes with one kink.  The
formula for `T_N(γ)` is the image of the product of the Chebyshev-threaded curves of slopes
`(1, 1)` and `(0, 1)` of the punctured torus at a root of unity, and the formula for `T_N(γ̄)`
follows by the reflection of the thickened disc in a horizontal plane.
-/

namespace Skein.TwicePuncturedDisc

open Skein.Punctured Plumbing

attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- **The product-to-sum formula for Chebyshev-threaded curves** (Proposition 6.1 of Lê's *On
Kauffman bracket skein modules at roots of unity*, Lemma 14 of Bonahon and Wong's
*Representations of the Kauffman bracket skein algebra I*): when `ξ ^ 4` is a primitive `N`-th
root of unity, `T_N(γ) = ξ ^ (-N²) T_N(y) + ξ ^ (N²) T_N(x₁) T_N(x₂)` and
`T_N(γ̄) = ξ ^ (N²) T_N(y) + ξ ^ (-N²) T_N(x₁) T_N(x₂)` in the skein algebra of the
twice-punctured disc.

Route: a departure from both published proofs; no result that they cite is used.  Lê's proof
cites the transparency of `T_N` of a knot (his Corollary 2.7), the eigenvalues of his
Proposition 3.2, the degree bounds of his Lemma 5.3 and his Lemmas 6.2 to 6.8: `T_N(γ)` is a
common eigenvector of operators `Φ_i` whose space of common eigenvectors is computed.  Bonahon
and Wong's proof cites the injectivity of their quantum trace map and its values on
Chebyshev-threaded simple curves (their Proposition 34 and Corollary 35).  Departure: the proof
here maps the skein algebra of the once-punctured torus to the skein module of the disc.  The
thickened punctured torus is embedded in the thickened twice-punctured disc as a plumbing of two
bands (`Skein.TwicePuncturedDisc.Plumbing.isPlumbingData`), and the induced map of skein modules
carries products of Chebyshev-threaded curves to threadings along the images of their lifts
(`Skein.TwicePuncturedDisc.IsPlumbingData.map_aeval_slopeClass`,
`Skein.TwicePuncturedDisc.IsPlumbingData.map_aeval_slopeClass_mul`).  In the punctured torus the
curves of slopes `(1, 1)` and `(0, 1)` cross once, so they generate a cyclic triple
(`Skein.Punctured.cyclic_slopeClass`), and at the root of unity
`T_N(x_(1,1)) T_N(x_(0,1)) = ξ ^ (N²) T_N(x_(1,2)) + ξ ^ (-N²) T_N(x_(1,0))`
(`Skein.Punctured.chebyshev_slopeClass_mul`, from the identity
`CyclicRelations.chebyshev_mul_of_cyclicTriple` in a quantum torus).  The images of the four
curves are the loop `x₁` (`Skein.TwicePuncturedDisc.Plumbing.thread_verticalBand_loopX`), the
loop `x₂` (`Skein.TwicePuncturedDisc.Plumbing.thread_verticalBand_loopY`), the figure-eight knot
`γ` (`Skein.TwicePuncturedDisc.Plumbing.thread_verticalBand_core`) and a kinked copy of the loop
`y` (`Skein.TwicePuncturedDisc.thread_verticalBand_eq_thread_curlLoop`), and threading `T_N`
along the kinked loop is `(-1) ^ N ξ ^ (-(N² + 2 N))` times threading it along `y`
(`Skein.TwicePuncturedDisc.thread_curlLoop`: the twist formula
`Skein.thread_comp_torusSlopeBand_one_one` of a torus shell around `y`, and
`Skein.TwicePuncturedDisc.thread_X_helix_one_one` for `N = 1`).  The terms are collected, with
the arithmetic of the roots of unity, in
`Skein.TwicePuncturedDisc.thread_eightLoop_of_isPlumbingData`.  The formula for `γ̄` is the one
for `γ` at the parameter `ξ⁻¹`, transported by the reflection of the thickened disc in a
horizontal plane (`Skein.TwicePuncturedDisc.chebyshev_eightLoopBar_of_forall`). -/
theorem chebyshev_eightLoop_proved (N : ℕ) (hN : 0 < N) (ξ : ℂˣ)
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
            thread _ ξ (Polynomial.Chebyshev.C ℂ N) (fun _ : Fin 1 => secondLoop)) := by
  have h1 : ∀ ζ : ℂˣ, IsPrimitiveRoot ((ζ : ℂ) ^ 4) N →
      (threadFamily (thickenedOrientation orientation) ζ
        (fun _ : Fin 1 => Polynomial.Chebyshev.C ℂ N)
          fun _ => eightLoop) =
        (ζ : ℂ) ^ (-(N : ℤ) ^ 2) •
            threadFamily (thickenedOrientation orientation) ζ
              (fun _ : Fin 1 => Polynomial.Chebyshev.C ℂ N) (fun _ => outerLoop) +
          (ζ : ℂ) ^ ((N : ℤ) ^ 2) •
            (threadFamily (thickenedOrientation orientation) ζ
                (fun _ : Fin 1 => Polynomial.Chebyshev.C ℂ N) (fun _ => firstLoop) *
              threadFamily (thickenedOrientation orientation) ζ
                (fun _ : Fin 1 => Polynomial.Chebyshev.C ℂ N) fun _ => secondLoop) :=
    fun ζ hζ => thread_eightLoop_of_isPlumbingData hN ζ hζ isPlumbingData isPLoop_loopX
      isPLoop_loopY isPLoop_kinkPath (isPLoop_slopeLoop (u := (1, 0)) isCoprime_one_left)
      one_pos one_pos one_pos one_pos (by norm_num)
      (fun s s' _ => height_loopY_lt_height_loopX (by norm_num) s s')
      (thread_verticalBand_loopX ζ 2 one_pos _) (thread_verticalBand_loopY ζ (-2) one_pos _)
      (thread_verticalBand_core ζ 0 one_pos _) (thread_chebyshev_kinkPath ζ hζ 0 one_pos)
  exact ⟨h1 ξ hξ, chebyshev_eightLoopBar_of_forall N h1 ξ hξ⟩

end Skein.TwicePuncturedDisc
