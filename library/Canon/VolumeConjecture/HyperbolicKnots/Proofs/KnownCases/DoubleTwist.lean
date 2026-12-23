import Canon.Lemmas.FurtherTheorems.KnotsQuivers.Proofs.TwoBridge
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Conclusion
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Reduction
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.Conclusion

/-!
# Kashaev's volume conjecture for double twist knots

The conclusion of `VolumeConjecture.kashaevVolumeConjecture` is proved for every hyperbolic double
twist knot `J(k, l)`, so in particular for every hyperbolic twist knot.

The theorem is due to Jun Murakami, *Complexified tetrahedrons, fundamental groups, and volume
conjecture for double twist knots* (arXiv 2501.00225), and for twist knots to Sukuse Abe, *Proof of
volume conjecture for twist knots* (arXiv 2012.05441).

## Main results

* `KashaevVolumeConjecture.conclusion_of_isDoubleTwist`
-/

open scoped Manifold Real
open Filter Topology

namespace KashaevVolumeConjecture

variable {K : SphereKnot} {k l : ℤ}

/-- One of the two numbers of half twists of a double twist knot is even. -/
theorem even_or_even_of_isDoubleTwist (h : Knot.IsDoubleTwist k l K) : Even k ∨ Even l := by
  obtain ⟨o, L, -, hL⟩ := h
  obtain ⟨o', ho'⟩ := (Checks.CodeMoves.exists_isDiagramOf_iff_of_reidemeisterEquivalent
    (Checks.TwoBridgeUnwinding.reidemeisterEquivalent_twoBridge 1 [k, -l])).2 ⟨o, hL⟩
  have h1 := FurtherTheorems.KnotsQuivers.odd_of_numComponents_denominator ho'.numComponents_eq
  simpa [Diagram.fraction, parity_simps] using h1

/-- Two bands of at least three half twists each. -/
theorem kashaevConjectureFor_of_isDoubleTwist_of_three_le (hk : 3 ≤ k.natAbs) (hl : 3 ≤ l.natAbs)
    (hkl : 8 ≤ k.natAbs + l.natAbs) (h : Knot.IsDoubleTwist k l K) (hK : K.IsHyperbolic) :
    ColoredJones.KashaevConjectureFor K := by
  wlog hl2 : Even l generalizing k l
  · exact this hl hk (by omega) ((Checks.DoubleTwist.isDoubleTwist_comm _ _ _).1 h)
      ((even_or_even_of_isDoubleTwist h).resolve_right hl2)
  obtain ⟨n, rfl⟩ := hl2.exists_two_nsmul
  rw [nsmul_eq_mul, Nat.cast_ofNat] at *
  refine DoubleTwist.kashaevConjectureFor_of_two_mul ?_ h hK
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  omega

/-- **Kashaev's volume conjecture for double twist knots.**

Route: the knots with at most seven crossings and the twist knots are done before.  For two longer
bands Kashaev's invariants are a sum over the lattice points of a simplex, a saddle above it
determines their growth, and the value at the saddle is the volume. -/
theorem conclusion_of_isDoubleTwist (h : Knot.IsDoubleTwist k l K) (hK : K.IsHyperbolic) :
    (∀ᶠ N : ℕ in atTop, Kashaev.ofLink K N ≠ 0) ∧
      Tendsto (fun N : ℕ => 2 * π * Real.log ‖Kashaev.ofLink K N‖ / N)
        atTop (𝓝 (Hyperbolic.volume ↥K.complement).toReal) :=
  conclusion_of_kashaevConjectureFor hK (kashaevConjectureFor_of_isDoubleTwist_of_cases
    (fun _ _ hp h hK => TwistKnots.kashaevConjectureFor_of_isTwistKnot (by omega) h hK)
    (fun _ _ _ hk hl hkl h hK => kashaevConjectureFor_of_isDoubleTwist_of_three_le hk hl hkl h hK)
    h hK)

end KashaevVolumeConjecture
