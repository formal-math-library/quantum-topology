/-
The hyperbolic integral surgeries on the figure-eight knot.
-/
import Canon.Hyperbolic.FigureEight.Proofs
import Canon.Kirby.Surgery
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Manifold3.DehnSurgeryTube

/-!
# The hyperbolic integral surgeries on the figure-eight knot

A manifold presented by a knot with the framing `p` is the Dehn surgery with coefficient `± p`
measured in a tube with null-homologous parallel, so Thurston's classification says which of
those of the figure-eight knot are hyperbolic.

## Main results

* `WRT.FigureEightAsymptotics.exists_isZeroFramed_isDehnSurgery`: the coefficient in a zero-framed
  tube.
* `WRT.FigureEightAsymptotics.nonempty_completeStructure_iff`: hyperbolic exactly for `5 ≤ |p|`.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace WRT.FigureEightAsymptotics

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℤ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}

/-- The surgery on a knot with the framing `p` is the Dehn surgery with a coefficient `μ / 1`,
`|μ| = |p|`, measured in a zero-framed tube of the knot. -/
theorem exists_isZeroFramed_isDehnSurgery (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) :
    ∃ (T : Knot.Tube K) (μ : ℤ), T.IsZeroFramed ∧ |μ| = |p| ∧
      Manifold3.IsDehnSurgery T (fun _ => μ) (fun _ => 1) M := by
  obtain ⟨T, hfr, hT⟩ := hM.exists_isDehnSurgery
  obtain ⟨k, hk, hkp⟩ := T.exists_hasFraming_natAbs_eq 0
  rw [hfr 0] at hkp
  refine ⟨T.twist fun _ => -k, k, fun i => ?_, ?_, ?_⟩
  · have h : (T.twist fun _ => -k).HasFraming i (k + -k) :=
      (T.hasFraming_twist_iff (fun _ => -k) i k).2 (Subsingleton.elim 0 i ▸ hk)
    rwa [Knot.Tube.HasFraming, add_neg_cancel, zpow_zero] at h
  · rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, hkp]
  · rw [Manifold3.isDehnSurgery_iff_of_twist (fun _ => -k)
      (fun i t w => T.twist_apply _ i t w)]
    simpa using hT

/-- The surgery with the integer slope `p` on the figure-eight knot has a complete hyperbolic
structure exactly when `5 ≤ |p|`. -/
theorem nonempty_completeStructure_iff
    (hK : K.IsotopicB Knot.figureEight.toSphere) (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) :
    Nonempty (Hyperbolic.CompleteStructure M) ↔ 5 ≤ |p| := by
  obtain ⟨T, μ, hT, hμ, hX⟩ := exists_isZeroFramed_isDehnSurgery hM
  rw [Hyperbolic.figureEight_dehnSurgery_hyperbolic_iff_proved K hK T hT μ 1 isCoprime_one_right M
    hX, ← hμ, Int.abs_eq_natAbs]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

end WRT.FigureEightAsymptotics

end
