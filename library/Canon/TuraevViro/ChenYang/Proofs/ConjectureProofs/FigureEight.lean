/-
The Turaev–Viro volume conjecture of Chen and Yang for the exterior of the figure-eight knot.
-/
import Canon.TuraevViro.FigureEightGrowth.Proofs

/-!
# The Chen–Yang conjecture for the exterior of the figure-eight knot

A special case of `TuraevViro.chenYangVolumeConjecture`: its conclusion, for every space
homeomorphic to an exterior of the figure-eight knot and every triangulation of it, with the
volume of the knot complement, `2 v₃`.

The theorem is due to Detcherry, Kalfagianni and Yang, *Turaev–Viro invariants, colored Jones
polynomials, and volume*.

## Main results

* `ConjectureProofs.ChenYang.turaevViro_figureEight`.
-/

open scoped Manifold Real Topology
open Filter

namespace ConjectureProofs.ChenYang

open TuraevViro in
/-- **The Turaev–Viro volume conjecture for the exterior of the figure-eight knot**: on every
triangulation of a space homeomorphic to an exterior the invariants are eventually not `0` and
grow at the rate of the volume of the complement. -/
theorem turaevViro_figureEight
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere)
    {X : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hX : K.IsCompactComplement X)
    {M : Type} [TopologicalSpace M] (e : M ≃ₜ ↥X) (T : GluedTetrahedra M) :
    (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r},
        T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) ≠ 0) ∧
      Tendsto
        (fun r : ℕ => 2 * π / r * Real.log
          ‖T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _))‖)
        (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 (Hyperbolic.volume ↥K.complement).toReal) ∧
      (Hyperbolic.volume ↥K.complement).toReal = 2 * Hyperbolic.v3 := by
  obtain ⟨-, hvol, -, -, v, hv, hpos, hlim⟩ := tendsto_log_invariant_figureEight_proved K hK
  let T' : GluedTetrahedra ↥X :=
    { Tet := T.Tet, Face := T.Face, side := T.side, perm := T.perm, perm_apex := T.perm_apex,
      ideal := T.ideal, ideal_perm := T.ideal_perm, homeo := T.homeo.trans e }
  have hT : ∀ r : ℕ, Odd r → 3 ≤ r →
      T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
        (v r : ℂ) := fun r hr h3 => hv X hX T' r hr h3
  have hev : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, Odd r ∧ 3 ≤ r :=
    (eventually_principal.2 fun r hr => hr).filter_mono inf_le_right |>.and
      ((eventually_ge_atTop 3).filter_mono inf_le_left)
  refine ⟨?_, hlim.congr' ?_, ?_⟩
  · filter_upwards [hev] with r hr
    rw [hT r hr.1 hr.2]
    exact Complex.ofReal_ne_zero.2 (hpos r hr.1 hr.2).ne'
  · filter_upwards [hev] with r hr
    rw [hT r hr.1 hr.2, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  · have hv3 : 0 ≤ Hyperbolic.v3 := ENNReal.toReal_nonneg
    rw [hvol, ENNReal.toReal_ofReal (mul_nonneg two_pos.le hv3)]

end ConjectureProofs.ChenYang
