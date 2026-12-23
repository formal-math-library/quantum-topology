/-
The Turaev–Viro volume conjecture of Chen and Yang for the exterior of the Borromean rings.
-/
import Canon.Bridge.Proofs.TuraevViro.LinkLevelThree
import Canon.Bridge.Proofs.WRT.SO3Value
import Canon.TuraevViro.BorromeanGrowth.Proofs

/-!
# The Chen–Yang conjecture for the exterior of the Borromean rings

A special case of `TuraevViro.chenYangVolumeConjecture`.  Over all the colours the invariant of an
exterior is four times the `SO(3)` state sum, whose growth is known.

The theorem is due to Detcherry, Kalfagianni and Yang, *Turaev–Viro invariants, colored Jones
polynomials, and volume*.

## Main results

* `ConjectureProofs.ChenYang.turaevViro_borromeanRings`.
-/

open scoped Manifold Real Topology
open Filter

namespace ConjectureProofs.ChenYang

open TuraevViro in
/-- **The Turaev–Viro volume conjecture for the exterior of the Borromean rings**: on every
triangulation of a space homeomorphic to an exterior the invariants over all the colours are
eventually not `0` and grow at the rate of the volume of the complement. -/
theorem turaevViro_borromeanRings
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (hL : L.IsBorromeanRings)
    {X : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hX : L.IsCompactComplement X)
    {M : Type} [TopologicalSpace M] (e : M ≃ₜ ↥X) (T : GluedTetrahedra M) :
    (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r},
        T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) ≠ 0) ∧
      Tendsto
        (fun r : ℕ => 2 * π / r * Real.log
          ‖T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _))‖)
        (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 (Hyperbolic.volume ↥L.complement).toReal) := by
  obtain ⟨-, -, -, v, hv, hpos, hlim⟩ := tendsto_log_invariantSO3_borromeanRings_proved L hL
  obtain ⟨U, rfl⟩ := hX
  have hT : ∀ r : ℕ, Odd r → 3 ≤ r →
      T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
        ((4 * v r : ℝ) : ℂ) := fun r hr h3 => by
    rw [U.invariant_eq_two_pow_mul_turaevViroSO3 (by norm_num) e T hr h3
      (A := Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _))
      (IsPrimitiveRoot.coe_units_iff.1 (WRT.IsSO3Value.isPrimitiveRoot_root h3)),
      show T.turaevViroSO3 r (Units.mk0 (Complex.exp (π * Complex.I / r))
        (Complex.exp_ne_zero _)) = (v r : ℂ) from hv U.exterior ⟨U, rfl⟩ (T.mapHomeo e) r hr h3]
    push_cast
    norm_num
  have hev : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, Odd r ∧ 3 ≤ r :=
    (eventually_principal.2 fun r hr => hr).filter_mono inf_le_right |>.and
      ((eventually_ge_atTop 3).filter_mono inf_le_left)
  have h4 : Tendsto (fun r : ℕ => 2 * π * Real.log 4 / r) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left inf_le_left
  have hsum := h4.add hlim
  rw [zero_add] at hsum
  refine ⟨?_, hsum.congr' ?_⟩
  · filter_upwards [hev] with r hr
    rw [hT r hr.1 hr.2]
    have := hpos r hr.1 hr.2
    exact Complex.ofReal_ne_zero.2 (by positivity)
  · filter_upwards [hev] with r hr
    rw [hT r hr.1 hr.2, Complex.norm_real, Real.norm_eq_abs, Real.log_abs,
      Real.log_mul (by norm_num) (hpos r hr.1 hr.2).ne']
    ring

end ConjectureProofs.ChenYang
