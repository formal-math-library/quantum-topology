/-
Lê's theorem for `sl_2`: proved.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.Interface
import Canon.WRT.PerturbativeInvariant.Statements

/-!
# The weight system of `sl_2` carries the LMO invariant to the perturbative `SO(3)` series

## Main results

* `WRT.slWeightSeries_two_eq_perturbativeSeries_proved`
-/

noncomputable section

open scoped Manifold ContDiff

namespace WRT

/-- Lê's theorem for `sl_2`: a rational homology sphere has one perturbative `SO(3)` series and a
value of `Ẑ^LMO`, and after `q = exp ℏ` the series is the weight of `sl_2` of every such value
divided by the order of the first homology; proved.

Route: the problem list states the relation and gives no proof. That a rational homology sphere has
exactly one series is Ohtsuki's theorem, `WRT.existsUnique_isPerturbativePSUSeries_two`. The LMO
invariant is the Århus integral (`Aarhus.integral_eq_lmo_of`). Split framed unknots make a
presentation algebraically split
(`Canon.SpatialFramedLink.exists_algebraicallySplit_oddColourValue_isOmega`), and both sides are
divided by the values of the unknots (`WRT.slWeightSeries_two_eq_perturbativeSeries_of`). For such a
link the Kontsevich integral under `sl_2` in the spins is the coloured bracket at `exp (ℏ / 4)` (the
comparison with the Drinfeld-Jimbo braiding,
`QuantumInvariant.eq_sum_threadValue_of_isKillingWordValue_spinRep`), so the cyclotomic expansion
and the symmetrised integral have the same formal Gaussian moments
(`OhtsukiGauss.isDiagonalLieWeightFormula`). -/
theorem slWeightSeries_two_eq_perturbativeSeries_proved (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (∃! x : PowerSeries ℚ, IsPerturbativePSUSeries 2 M.carrier M.orientation x) ∧
      (∃ z, LMO.IsNormalizedValue M z) ∧
      ∀ (x : PowerSeries ℚ) (z : Jacobi.Space.Completed ℂ),
        IsPerturbativePSUSeries 2 M.carrier M.orientation x → LMO.IsNormalizedValue M z →
          PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.subst (PowerSeries.exp ℚ - 1) x) =
            (Manifold3.firstHomologyOrder M.carrier : ℂ)⁻¹ • Jacobi.slWeightSeries ℂ 2 z :=
  slWeightSeries_two_eq_perturbativeSeries_of OhtsukiGauss.isDiagonalLieWeightFormula M hM

end WRT

end
