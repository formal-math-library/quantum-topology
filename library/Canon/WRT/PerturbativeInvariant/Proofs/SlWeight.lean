/-
Lê's theorem for the invariants of PSU(n).
-/
import Canon.Bridge.Proofs.WRT.PerturbativePSU.HandleSlide
import Canon.Bridge.Proofs.WRT.PerturbativePSU.TraceValues
import Canon.WRT.PerturbativeInvariant.Proofs.PSUWeight
import Canon.WRT.PerturbativeInvariant.Statements

/-!
# The perturbative `PSU(n)` series is the weight of the LMO invariant

At large primes the root lattice colour is a Kirby colour, and for diagonal linking the traces of
`σ Ž` give the formula.

## Main results

* `WRT.slWeightSeries_eq_perturbativePSUSeries_proved`
-/

noncomputable section

open scoped Manifold ContDiff

namespace WRT

/-- **Lê's theorem**: a rational homology sphere has one perturbative `PSU(n)` series, which after
`q = exp ħ` is the `sl_n` weight of its LMO invariant over the power of the homology order.

Route: the problem list states the formula and gives no proof.  Here split framed unknots reduce
it to algebraically split links (`exists_algebraicallySplit`), on which the LMO invariant is the
Århus integral (`Aarhus.integral_eq_lmo_of`); this is `slWeightSeries_eq_perturbativePSUSeries_of`.
At large primes the root lattice colour is a Kirby colour (`isKirbyColour_psuColour`), so its
values are the invariant on presentations (`isPSULinkValue_of_isKirbyColour`).  The weights of the
Kontsevich integral are the coloured invariants (`isColouredInvariant_blockRep_framedLinkIntegral`).
So for diagonal linking the traces of the symmetrised integral have the coloured values
(`hasTraceValues`), and the value at a prime is congruent to a formal Gaussian moment, which is the
weight of the Århus integral (`isDiagonalPSUWeightFormula_of_hasTraceValues`). -/
theorem slWeightSeries_eq_perturbativePSUSeries_proved (n : ℕ) (hn : 2 ≤ n)
    (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (∃! x : PowerSeries ℚ, IsPerturbativePSUSeries n M.carrier M.orientation x) ∧
      (∃ z, LMO.IsNormalizedValue M z) ∧
      ∀ (x : PowerSeries ℚ) (z : Jacobi.Space.Completed ℂ),
        IsPerturbativePSUSeries n M.carrier M.orientation x → LMO.IsNormalizedValue M z →
          PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.subst (PowerSeries.exp ℚ - 1) x) =
            ((Manifold3.firstHomologyOrder M.carrier : ℂ) ^ (n * (n - 1) / 2))⁻¹ •
              Jacobi.slWeightSeries ℂ n z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  exact slWeightSeries_eq_perturbativePSUSeries_of hn
    (isPSULinkValue_of_isKirbyColour (P := m + 1) fun p hp hlt =>
      isKirbyColour_psuColour hlt (hp.coprime_iff_not_dvd.2 fun h =>
        absurd (Nat.le_of_dvd m.succ_pos h) (by omega)))
    (isDiagonalPSUWeightFormula_of_hasTraceValues hasTraceValues) M hM

end WRT

end
