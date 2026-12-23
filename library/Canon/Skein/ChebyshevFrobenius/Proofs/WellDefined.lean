/-
Proof of the well-definedness of the Chebyshev-Frobenius map of an oriented three-manifold.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Existence
import Canon.Lemmas.Skein.ChebyshevFrobenius.Uniqueness
import Canon.Skein.ChebyshevFrobenius.Statements

/-!
# The Chebyshev-Frobenius map is well defined

The map is defined on framed links by threading `T_N`.  It respects the two skein relations: the
first by the product of two slopes in the once punctured torus, the second by the value of `T_N`
at the trivial knot.

## Main results

* `Skein.SkeinModule.existsUnique_isChebyshevFrobenius_proved`
-/

open scoped Manifold ContDiff
open Polynomial

namespace Skein

/-- The Chebyshev-Frobenius map of an oriented three-manifold exists and is unique.

Route: Lê's equation (39), from the value (37) at the trivial knot, is
`Skein.eval_chebyshev_neg_sq_add_inv_sq`; the framing factor (36) is
`Skein.KCF.threadLink_chebyshev_of_isFramingTwist`; the skein relation (38) is
`Skein.KCF.threadLink_chebyshev_of_isSkeinTriple`, and the map descends by
`Skein.exists_isChebyshevFrobenius_of_threadLink`.  Departure: Lê's two cases are taken in the
opposite order, as by Bonahon and Wong.  In place of Proposition 6.1, on the twice punctured
disc, a crossing of two different components is settled by the product of two slopes in the once
punctured torus (`Skein.Punctured.chebyshev_slopeClass_mul`), and a crossing of a component with
itself is reduced to that case by a finger move and (36).  Uniqueness: framed links span
(`Skein.IsChebyshevFrobenius.eq`). -/
theorem SkeinModule.existsUnique_isChebyshevFrobenius_proved {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    (ξ : ℂˣ) {N : ℕ} (hN : 0 < N) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) :
    ∃! Ch : SkeinModule o ℂ (ξ ^ N ^ 2) →ₗ[ℂ] SkeinModule o ℂ ξ, IsChebyshevFrobenius N Ch := by
  obtain ⟨Ch, hCh⟩ := KCF.exists_isChebyshevFrobenius hE o ξ hN hξ
  exact ⟨Ch, hCh, fun f hf => hf.eq hCh⟩

end Skein
