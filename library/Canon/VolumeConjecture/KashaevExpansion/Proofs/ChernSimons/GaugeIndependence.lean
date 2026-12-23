/-
The integral of a compact manifold does not depend on the gauge.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugePeriod
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeProduct

/-!
# Independence of gauge and domain on compact manifolds

Two gauges of a compact manifold differ by a map moved up to sign, whose integral has real part
in `π² ℤ`, and the integral of one gauge is the same over all fundamental domains.

## Main results

* `VolumeConjecture.Expansion.exists_int_re_chernSimonsIntegral_sub`
-/

noncomputable section

open MeasureTheory Matrix
open scoped MatrixGroups ContDiff Real

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {S : CompleteStructure X}
  {g g' : UpperHalfSpace → SL(2, ℂ)} {F F' : Set UpperHalfSpace}

/-- **Independence on a compact manifold**: the integrals of two gauges over two fundamental
domains have real parts that differ by a multiple of `π²`. -/
theorem exists_int_re_chernSimonsIntegral_sub (hg : S.IsGauge g) (hg' : S.IsGauge g')
    (hF : IsFundamentalDomain S.Γ F) (hF' : IsFundamentalDomain S.Γ F') :
    ∃ k : ℤ, (chernSimonsIntegral g' F').re - (chernSimonsIntegral g F).re = k * π ^ 2 := by
  obtain ⟨U, hu⟩ := SpineCalculus.InfinitesimalRigidity.exists_isUnfolding S
  obtain ⟨K, hK, hcov⟩ := S.exists_isCompact_forall_exists_mem
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  obtain ⟨hfγ, hadd⟩ := chernSimonsIntegral_eq_add_of_compactSpace hg hg' hF
  have hor : ∀ γ ∈ S.Γ, ∃ a, moebius a = γ := fun γ hγ =>
    let ⟨a, ha, _⟩ := exists_moebius_eventually_eq hg ⟨γ, hγ⟩ (UpperHalfSpace.mk 0 1 one_pos)
    ⟨a, ha⟩
  obtain ⟨k, hk⟩ := exists_int_of_periodic hu hor hF
    (contDiffOn_gaugeEntries_mul (contDiffOn_gaugeEntries_inv (hg.1.of_le h2)) (hg'.1.of_le h2))
    hfγ hK fun p hp => absurd hp fun h =>
      let ⟨γ, hγ, hmem⟩ := hcov p
      h ⟨γ, hγ⟩ hmem
  refine ⟨k, ?_⟩
  rw [chernSimonsIntegral_congr_domain hg' hF' hF, hadd, Complex.add_re, hk]
  ring

end VolumeConjecture.Expansion

end
