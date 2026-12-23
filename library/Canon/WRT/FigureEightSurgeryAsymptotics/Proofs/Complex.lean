import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.StructureIndependence
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.CriticalValue
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripSign
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripValueZero

/-!
# The Chern–Simons invariant of the fillings from the gluing curve

The integral over the deformed gauges along the segment from the complete structure to the filling
of slope `p` grows, up to periods, by the increment of `gluingValue` and the multiple `a π²` of
the branch.  With a value of real part zero at the complete structure and the pull back of the
gauges of the filled manifold this makes minus the imaginary part of the critical value the
Chern–Simons invariant.

The inputs are hypotheses here: the change of gauge, the local families and the pull back.

## Main results

* `WRT.FigureEightAsymptotics.sub_sub_mem_periodGroup_of_families`: the increment along a segment.
* `WRT.FigureEightAsymptotics.isChernSimonsInvariant_of_inputs`: the assembly.
-/

noncomputable section

open Complex
open Canon.UpperHalfSpace3.FigureEight.Surgery
open scoped Real Manifold ContDiff MatrixGroups

namespace WRT.FigureEightAsymptotics

open Hyperbolic

variable {F : Set UpperHalfSpace}

/-- Two deformed gauges with the same parameter and periods have integrals that agree up to
periods. -/
def HasGaugeIndependence (F : Set UpperHalfSpace) : Prop :=
  ∀ (v U W : ℂ) (g g' : UpperHalfSpace → SL(2, ℂ)), IsStripGauge v U W g → IsStripGauge v U W g' →
    chernSimonsIntegral g F - chernSimonsIntegral g' F ∈ periodGroup

/-- Near every point of a segment from the complete structure and every even branch of the
longitude there is a family of deformed gauges whose integral has derivative `U dW - W dU`. -/
def HasGaugeFamilies (F : Set UpperHalfSpace) : Prop :=
  ∀ (a b : ℤ), Even b → ∀ v ∈ strip, ∀ s₀ ∈ Set.Icc (0 : ℝ) 1,
    ∃ δ > 0, ∃ G : ℝ → UpperHalfSpace → SL(2, ℂ), ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - s₀| < δ →
      IsStripGauge ((s : ℂ) * v) (meridianPeriod a ((s : ℂ) * v))
          (longitudePeriod b ((s : ℂ) * v)) (G s) ∧
        HasDerivAt (fun r => chernSimonsIntegral (G r) F)
          (meridianPeriod a ((s : ℂ) * v) * -v -
            longitudePeriod b ((s : ℂ) * v) * (deriv meridian ((s : ℂ) * v) * v / 2)) s

/-- **The increment along a segment**: the integrals at its two ends differ by that of the
primitive and of the branches, up to periods. -/
theorem sub_sub_mem_periodGroup_of_families (hI : HasGaugeIndependence F) (hV : HasGaugeFamilies F)
    (a : ℤ) {b : ℤ} (hb : Even b) {v : ℂ} (hv : v ∈ strip) :
    ∃ g₀ : UpperHalfSpace → SL(2, ℂ),
      IsStripGauge 0 (meridianPeriod a 0) (longitudePeriod b 0) g₀ ∧
      ∀ g, IsStripGauge v (meridianPeriod a v) (longitudePeriod b v) g →
        chernSimonsIntegral g F - chernSimonsIntegral g₀ F -
            (gluingValue v - gluingValue 0) -
            (a * π * I * -v - b * π * I * (meridian v / 2)) ∈ periodGroup := by
  have hs : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * v ∈ strip := fun s hs => by
    rw [← real_smul]
    exact starConvex_strip.smul_mem hv hs.1 hs.2
  have hex : ∀ s, ∃ g, s ∈ Set.Icc (0 : ℝ) 1 →
      IsStripGauge ((s : ℂ) * v) (meridianPeriod a ((s : ℂ) * v))
        (longitudePeriod b ((s : ℂ) * v)) g := fun s => by
    by_cases h : s ∈ Set.Icc (0 : ℝ) 1
    · obtain ⟨δ, hδ, G, hG⟩ := hV a b hb v hv s h
      exact ⟨G s, fun _ => (hG s h (by simpa using hδ)).1⟩
    · exact ⟨fun _ => 1, fun h' => absurd h' h⟩
  choose g hg using hex
  set c : ℝ → ℂ := fun s => a * π * I * -((s : ℂ) * v) - b * π * I * (meridian ((s : ℂ) * v) / 2)
  have hγ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (s : ℂ) * v) v s := fun s _ => by
    simpa using (hasDerivAt_id s).ofReal_comp.mul_const v
  have hc : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt c (a * π * I * -v - b * π * I * (deriv meridian ((s : ℂ) * v) * v / 2)) s :=
    fun s h => ((hγ s h).neg.const_mul _).sub
      ((((differentiableAt_meridian (hs s h)).hasDerivAt.comp s (hγ s h)).div_const 2).const_mul _)
  have key := sub_sub_mem_of_local (Λ := periodGroup) (γ := fun s : ℝ => (s : ℂ) * v)
    (γ' := fun _ => v) (I₀ := fun s => chernSimonsIntegral (g s) F - c s) hs hγ fun s₀ hs₀ => by
      obtain ⟨δ, hδ, G, hG⟩ := hV a b hb v hv s₀ hs₀
      refine ⟨δ, hδ, fun s => chernSimonsIntegral (G s) F - c s, fun s h hd => ⟨?_, ?_⟩⟩
      · rw [sub_sub_sub_cancel_right]
        exact hI _ _ _ _ _ (hg s h) (hG s h hd).1
      · refine ((hG s h hd).2.sub (hc s h)).congr_deriv ?_
        simp only [meridianPeriod, longitudePeriod]
        ring
  refine ⟨g 0, by simpa using hg 0 (by simp), fun g' hg' => ?_⟩
  have h1 := hI _ _ _ g' (g 1) hg' (by simpa using hg 1 (by simp))
  convert periodGroup.add_mem h1 key using 1
  simp [c, meridian_zero]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **The Chern–Simons invariant of a filling**, from the change of gauge, the families along the
gluing curve and the pull back of the gauges of the filled manifold to deformed gauges with
`p U + W = 0`. -/
theorem isChernSimonsInvariant_of_inputs {p : ℤ} {α β : ℂ} (h : IsSaddle p α β)
    (hI : HasGaugeIndependence F) (hV : HasGaugeFamilies F)
    (hF : MeasureTheory.IsFundamentalDomain complementGroup F)
    {S : CompleteStructure M} (hS : S.IsPositive oM) (hvol : S.volume ≠ ⊤)
    {g₀ : UpperHalfSpace → SL(2, ℂ)} (hg₀ : S.IsGauge g₀)
    (hfill : ∀ g F', S.IsGauge g → MeasureTheory.IsFundamentalDomain S.Γ F' →
      ∃ v ∈ strip, ∃ (a : ℤ) (g' : UpperHalfSpace → SL(2, ℂ)),
        -(p : ℂ) * meridian v + 2 * v = 2 * π * I ∧
        IsStripGauge v (meridianPeriod a v) (longitudePeriod (-p * a) v) g' ∧
        chernSimonsIntegral g F' - chernSimonsIntegral g' F ∈ periodGroup) :
    IsChernSimonsInvariant oM (-(potential p α β).im) := by
  refine VolumeConjecture.Expansion.isChernSimonsInvariant_of_structure hS hvol hg₀
    fun g F' hg hF' => ?_
  obtain ⟨v, hv, a, g', he, hg', hfg⟩ := hfill g F' hg hF'
  obtain ⟨g₁, hg₁, hstep⟩ := sub_sub_mem_periodGroup_of_families hI hV a
    (IsStripGauge.even_longitude hv hg') hv
  have hsum := periodGroup.add_mem (periodGroup.add_mem hfg (hstep g' hg'))
    (hg₁.chernSimonsIntegral_mem_periodGroup hF)
  have hbranch : (a * π * I * -v - ((-p * a : ℤ) : ℂ) * π * I * (meridian v / 2) : ℂ) =
      ((a : ℝ) * π ^ 2 : ℝ) := by
    push_cast
    linear_combination (-(a : ℂ) * π * I / 2) * he - (a : ℂ) * π ^ 2 * I_sq
  rw [gluingValue_zero, h.gluingValue_eq hv he, hbranch] at hsum
  obtain ⟨k, hk⟩ := mem_periodGroup.1 hsum
  simp [-ofReal_pow] at hk
  rw [chernSimonsClass, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨k + a, ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  linarith

end WRT.FigureEightAsymptotics

end
