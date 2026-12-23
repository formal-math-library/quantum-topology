/-
The Chern–Simons invariant of the hyperbolic surgeries on the figure-eight knot.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SmoothPositive
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Complex
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.FilledGauge
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripFamilies
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripIndependence

/-!
# The Chern–Simons invariant of the surgeries

The local families and the independence of the deformed gauges are theorems, so the pull back of
the gauges of a positive structure whose projection is a local diffeomorphism makes minus the
imaginary part of the critical value a Chern–Simons invariant of the surgery.

## Main results

* `WRT.FigureEightAsymptotics.isChernSimonsInvariant_of_fill`
-/

noncomputable section

open MeasureTheory
open Canon.UpperHalfSpace3.FigureEight.Surgery (strip meridian)
open scoped Manifold ContDiff Real

namespace WRT.FigureEightAsymptotics

open Hyperbolic Hyperbolic.CoordinateModels VolumeConjecture.Expansion

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- Minus the imaginary part of the critical value is a Chern–Simons invariant of the surgery,
when the gauges of the smooth positive structures pull back to deformed gauges. -/
theorem isChernSimonsInvariant_of_fill (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) (hp : 5 ≤ |p|) {α β : ℂ} (h : IsSaddle p α β)
    (hfill : ∀ S : CompleteStructure M, S.IsPositive oM →
      ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x => S.proj (logChart x)) →
      ∀ F, IsFundamentalDomain complementGroup F →
      ∀ g F', S.IsGauge g → IsFundamentalDomain S.Γ F' →
        ∃ v ∈ strip, ∃ (a : ℤ) (g' : UpperHalfSpace → Matrix.SpecialLinearGroup (Fin 2) ℂ),
          -(p : ℂ) * meridian v + 2 * v = 2 * π * Complex.I ∧
          IsStripGauge v (meridianPeriod a v) (longitudePeriod (-p * a) v) g' ∧
          chernSimonsIntegral g F' - chernSimonsIntegral g' F ∈ periodGroup) :
    IsChernSimonsInvariant oM (-(potential p α β).im) := by
  obtain ⟨S₁⟩ := (nonempty_completeStructure_iff hK hM).2 hp
  obtain ⟨S, hS, hSd, -⟩ := exists_isPositive_isLocalDiffeomorph oM S₁
  have := compactSpace_surgery hK hM
  obtain ⟨g₀, hg₀⟩ := exists_isGauge hK hM hp S
  obtain ⟨S₀, hS₀, -⟩ := exists_completeStructure_complementGroup
  obtain ⟨F, hF⟩ := VolumeConjecture.Expansion.exists_isFundamentalDomain S₀
  rw [hS₀] at hF
  exact isChernSimonsInvariant_of_inputs h (hasGaugeIndependence hF) (hasGaugeFamilies hF) hF hS
    (volume_ne_top_of_compactSpace S) hg₀ (hfill S hS hSd.contMDiff F hF)

end WRT.FigureEightAsymptotics

end
