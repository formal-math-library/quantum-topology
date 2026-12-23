/-
The volume conjecture for closed manifolds reduced to the growth of the invariants.
-/
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Lift
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.FillingHolonomy
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeBalls
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeIndependence
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeOfFiniteVolume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SmoothPositive
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.StructureIndependence
import Canon.WRT.ClosedVolume.Proofs.ConjectureProofs.Logarithm

/-!
# The Chen–Yang conjecture reduced to the quotients of successive invariants

Every closed oriented hyperbolic 3-manifold has a value of the Chern–Simons invariant, and its
SO(3) invariant exists and is unique.  So the stronger form of the conjecture, in which the
differences of successive logarithms converge too, says no more for it than that the quotients of the
invariants at successive odd levels tend to `exp ((Vol M - i c) / 2π)`, where `c` is a value of the
Chern–Simons invariant.

## Main results

* `ConjectureProofs.ChenYang.exists_isChernSimonsInvariant`.
* `ConjectureProofs.ChenYang.closedVolume_iff_tendsto_div`.
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Filter Hyperbolic VolumeConjecture.Expansion

namespace ConjectureProofs.ChenYang

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M]

/-- A closed oriented hyperbolic 3-manifold has a value of the Chern–Simons invariant. -/
theorem exists_isChernSimonsInvariant (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Nonempty (CompleteStructure M)) : ∃ c : ℝ, IsChernSimonsInvariant oM c := by
  obtain ⟨S₀⟩ := hM
  obtain ⟨S, hS, -, -⟩ := exists_isPositive_isLocalDiffeomorph oM S₀
  have hv : S.volume ≠ ⊤ := volume_ne_top_of_compactSpace S
  have hΓ : S.IsOriented := isOriented_of_isPositive hS
  obtain ⟨k, m, l, g, a, b, h⟩ := CompleteStructure.exists_isCuspCoordinates hΓ hv.lt_top
  obtain ⟨L, hL⟩ := FiniteTypeFoundations.SpinLift.exists_lift_SL2 hΓ h
  obtain ⟨g₀, hg₀⟩ := exists_isGauge_of_volume_lt_top hv.lt_top L hL
  obtain ⟨F₀, hF₀⟩ := exists_isFundamentalDomain S
  refine ⟨-(chernSimonsIntegral g₀ F₀).re, isChernSimonsInvariant_of_structure hS hv hg₀
    fun g F hg hF => ?_⟩
  obtain ⟨n, hn⟩ := exists_int_re_chernSimonsIntegral_sub hg₀ hg hF₀ hF
  refine (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩)
  rw [zsmul_eq_mul]
  linarith

/-- **The reduction**: for a closed connected oriented 3-manifold the stronger form of the conjecture
is equivalent to the convergence of the quotients of successive invariants to `exp ((Vol M - i c) / 2π)`
for a value `c` of the Chern–Simons invariant. -/
theorem closedVolume_iff_tendsto_div [T2Space M] [ConnectedSpace M]
    (oM : Manifold.Orientation (𝓡 3) M) :
    ((∀ r : ℕ, Odd r → 3 ≤ r → ∃! z : ℂ, WRT.IsSO3Value r M oM z) ∧
      ∀ R : ℕ → ℂ, (∀ r : ℕ, Odd r → 3 ≤ r → WRT.IsSO3Value r M oM (R r)) →
        (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, R r ≠ 0) ∧
          (∃ (ℓ : ℕ → ℂ) (c : ℝ), IsChernSimonsInvariant oM c ∧
            (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, Complex.exp (ℓ r) = R r) ∧
            Tendsto (fun r : ℕ => 2 * π * Complex.I * (ℓ (r + 2) - ℓ r))
              (atTop ⊓ 𝓟 {r : ℕ | Odd r})
              (𝓝 ((c : ℂ) + (Hyperbolic.volume M).toReal * Complex.I)) ∧
            Tendsto (fun r : ℕ => 4 * π * Complex.I / r * ℓ r) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
              (𝓝 ((c : ℂ) + (Hyperbolic.volume M).toReal * Complex.I))) ∧
          Tendsto (fun r : ℕ => 4 * π / r * Real.log ‖R r‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
            (𝓝 (Hyperbolic.volume M).toReal)) ↔
      ∀ R : ℕ → ℂ, (∀ r : ℕ, Odd r → 3 ≤ r → WRT.IsSO3Value r M oM (R r)) →
        ∃ c : ℝ, IsChernSimonsInvariant oM c ∧
          Tendsto (fun r : ℕ => R (r + 2) / R r) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
            (𝓝 (Complex.exp (((Hyperbolic.volume M).toReal - c * Complex.I) / (2 * π)))) := by
  refine ⟨fun h R hR => ?_, fun h =>
    ⟨fun r hr h3 => existsUnique_isSO3Value oM hr h3, fun R hR => ?_⟩⟩
  · obtain ⟨-, ⟨ℓ, c, hc, hℓ, hd, -⟩, -⟩ := h.2 R hR
    exact ⟨c, hc, add_mul_I_div c _ ▸ tendsto_div_of_tendsto_sub hℓ hd⟩
  · obtain ⟨c, hc, hd⟩ := h R hR
    exact closedVolume_conclusion_of_tendsto_div oM hc hd

end ConjectureProofs.ChenYang
