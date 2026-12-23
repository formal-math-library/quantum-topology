/-
Proof of the Turaev–Viro volume conjecture for the complement of the Borromean rings.
-/
import Canon.TuraevViro.BorromeanGrowth.Statements
import Canon.Bridge.Proofs.TuraevViro.BorromeanIdeal
import Canon.Bridge.Proofs.TuraevViro.BorromeanValue

/-!
# The Turaev–Viro volume conjecture for the Borromean rings: proof

The state sums of all triangulations of all exteriors of the rings are sums of squared coloured
brackets, which are Habiro's sums and grow at the rate of the volume.

* `Knot.Link.IsBorromeanRings.exists_tendsto_invariantSO3`
* `TuraevViro.tendsto_log_invariantSO3_borromeanRings_proved`
-/

open scoped Manifold Real Topology

open Filter

/-- The state sums of the exteriors of the Borromean rings have one positive value at every odd
level, and it grows at the rate of the volume of the complement. -/
theorem Knot.Link.IsBorromeanRings.exists_tendsto_invariantSO3
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (hL : L.IsBorromeanRings) :
    ∃ v : ℕ → ℝ,
      (∀ X, L.IsCompactComplement X → ∀ (T : TuraevViro.GluedTetrahedra ↥X) (r : ℕ),
        Odd r → 3 ≤ r →
        T.invariantSO3 r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
          (v r : ℂ)) ∧
      (∀ r : ℕ, Odd r → 3 ≤ r → 0 < v r) ∧
      Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
        (𝓝 (Hyperbolic.volume ↥L.complement).toReal) := by
  refine ⟨fun r => VolumeConjecture.borromeanTuraevViro (r / 2), ?_, fun r hr hr3 =>
    VolumeConjecture.borromeanTuraevViro_pos (by omega), ?_⟩
  · rintro X ⟨T, rfl⟩ G r hodd hr
    exact hL.invariantSO3_eq T G hodd hr
  · rw [hL.toReal_volume_complement, UpperHalfSpace.volRegularIdealOctahedron_eq, ← mul_assoc,
      show (2 * 8 : ℝ) = 16 by norm_num]
    have h : Tendsto (fun r : ℕ => r / 2) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) atTop :=
      (tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun r hr => by omega⟩).mono_left inf_le_left
    refine (VolumeConjecture.tendsto_log_borromeanTuraevViro.comp h).congr' ?_
    filter_upwards [eventually_inf_principal.2 (Eventually.of_forall fun r hr => hr)] with r hr
    obtain ⟨k, rfl⟩ := hr
    simp only [Function.comp_apply]
    rw [show (2 * k + 1) / 2 = k by omega]

namespace TuraevViro

/-- **Turaev–Viro volume conjecture for the Borromean rings.**

Route: Theorem 4.2 by Theorem 1.1, which for the rings is
`Knot.Link.IsBorromeanRings.invariantSO3_eq`: the state sum of the even colours on any
triangulation of an exterior is `η'_r²` times the sum of the squared coloured brackets, through the
double of the exterior in the TQFT of the tubes
(`Canon.SpatialFramedLink.exists_tubes_so3TuraevViroSum_eq`). Habiro's formula for the rings is
`Canon.Borromean.qBrace_one_mul_braidValue`, read at the root in
`Canon.Borromean.norm_bracketEval_coloredBracket`. The estimate of its terms by Lobachevsky's
function is `VolumeConjecture.abs_log_abs_borromeanTerm_sub_le`, their largest rate
`VolumeConjecture.borromean_phase_le`, and the growth of the sum, sixteen times `Λ(π/4)`, is
`VolumeConjecture.tendsto_log_sum_sq_borromeanSum`. The hyperbolic structure, its volume
`Knot.Link.IsBorromeanRings.volume_complement` and the ideal triangulation come from two regular
ideal octahedra. -/
theorem tendsto_log_invariantSO3_borromeanRings_proved
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (hL : L.IsBorromeanRings) :
    L.IsHyperbolic ∧
      Hyperbolic.volume ↥L.complement =
        ENNReal.ofReal (2 * UpperHalfSpace.volRegularIdealOctahedron) ∧
      (∃ X, L.IsCompactComplement X ∧
        ∃ T : GluedTetrahedra ↥X, ∀ (t : T.Tet) (a : Fin 4), T.ideal t a) ∧
      ∃ v : ℕ → ℝ,
        (∀ X, L.IsCompactComplement X → ∀ (T : GluedTetrahedra ↥X) (r : ℕ), Odd r → 3 ≤ r →
          T.invariantSO3 r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
            (v r : ℂ)) ∧
        (∀ r : ℕ, Odd r → 3 ≤ r → 0 < v r) ∧
        Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
          (𝓝 (Hyperbolic.volume ↥L.complement).toReal) :=
  ⟨hL.isHyperbolic, hL.volume_complement, hL.exists_isCompactComplement_ideal,
    hL.exists_tendsto_invariantSO3⟩

end TuraevViro
