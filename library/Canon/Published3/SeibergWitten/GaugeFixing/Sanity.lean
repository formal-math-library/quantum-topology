/-
Tests for the gauge-fixed Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.TorusLinearization
import Canon.Lemmas.SeibergWitten.TorusWeitzenbock
import Canon.Published3.SeibergWitten.GaugeFixing
import Canon.SeibergWitten.NondegenerateSign.Sanity

/-!
# Tests for `Published3.SeibergWitten.IsGaugeFixedSolution`

* The equations are the values of the Seiberg-Witten map at `c`, plus the linearised operator `T_c`
  on the triple, plus the quadratic term `((1/2) c(i b) φ, (1/2) q(φ), 0)`.
* The triple `0` is a solution when `c` is a monopole.  A triple `(φ, i b, 0)` is one when
  `c + (φ, i b)` is a monopole and `(φ, i b)` lies in the slice at `c`.
* On the flat torus the constant solutions are computed.
-/

namespace Published3.SeibergWitten.GaugeFixingTest

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Filter Manifold.FlatTorus _root_.SeibergWitten

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {c : Configuration he}

/-- The equations as a polynomial of degree two in the triple, with the linearised Seiberg-Witten
operator as its linear part. -/
theorem isGaugeFixedSolution_iff_linearization
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    IsGaugeFixedSolution he u η c J ↔ ∀ᵐ x ∂frameVolume e,
      ((seibergWittenAt he u η x (c.1 x)).1, (seibergWittenAt he u η x (c.1 x)).2, (0 : ℝ)) +
          linearizationAt he u x (c.1 x).1.1 (c.1 x).1.2 (J.1 x) +
        ((1 / 2 : ℝ) •
            spinorSMul (direction he u x) Complex.I (clifford (J.1 x).1.2.1 (J.1 x).1.1),
          fun k => (1 / 2) * (quadratic (direction he u x) (J.1 x).1.1 (Pi.single k 1)).im, 0) =
        0 := by
  refine eventually_congr (ae_of_all _ fun x => ?_)
  have hT : rolledUpAt he u x (c.1 x).1.1 (c.1 x).1.2 (J.1 x) =
      ((derivativeBlock he u x (c.1 x).1.1 (c.1 x).1.2 (jetSplit (J.1 x)).1 +
          gaugeBlock he u x (c.1 x).1.1 (jetSplit (J.1 x)).2).1,
        (derivativeBlock he u x (c.1 x).1.1 (c.1 x).1.2 (jetSplit (J.1 x)).1 +
          gaugeBlock he u x (c.1 x).1.1 (jetSplit (J.1 x)).2).2,
        gaugeAdjointBlock he u x (c.1 x).1.1 (jetSplit (J.1 x)).1) :=
    Prod.ext rfl (Prod.ext rfl (add_zero _))
  rw [← rolledUpAt_eq_linearizationAt, seibergWittenAt_add_eq_add_derivativeBlock, hT]
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, zero_add,
    add_zero, and_assoc]
  refine and_congr (Eq.congr_left ?_) (and_congr (Eq.congr_left ?_) Iff.rfl)
  · exact (add_right_comm _ _ _).trans (congrArg (· + _) (add_assoc _ _ _))
  · exact (add_right_comm _ _ _).trans (congrArg (· + _) (add_assoc _ _ _))

/-- The triple `0` solves the equations at the monopoles. -/
theorem isGaugeFixedSolution_zero_iff :
    IsGaugeFixedSolution he u η c 0 ↔ IsMonopole he u η c := by
  refine eventually_congr ?_
  filter_upwards [Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) 2
    (frameVolume e)] with x hx
  have h : (0 : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)).1 x = 0 := hx
  rw [h, map_zero, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero, add_zero, add_zero]
  exact and_iff_left rfl

/-- For a triple without function the equations say that the changed configuration is a monopole
and that the change lies in the slice. -/
theorem isGaugeFixedSolution_pair_iff {v : Configuration he}
    {J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
    (hJ : ∀ᵐ x ∂frameVolume e, jetSplit (J.1 x) = (v.1 x, 0)) :
    IsGaugeFixedSolution he u η c J ↔ IsMonopole he u η (c + v) ∧
      ∀ᵐ x ∂frameVolume e, gaugeAdjointBlock he u x (c.1 x).1.1 (v.1 x) = 0 := by
  rw [IsMonopole, ← eventually_and]
  refine eventually_congr ?_
  filter_upwards [hJ, Lp.coeFn_add c.1 v.1] with x hx hx'
  have h : (c + v).1 x = c.1 x + v.1 x := hx'
  rw [hx, h, map_zero, add_zero]

end General

/-- **Example.**  On the flat torus, for the third coordinate field and the perturbation by
`s • θ⁰ ∧ θ¹`, let the configuration have the constant spinor `t` and the base connection.  The
constant triple with the spinor `r + w k`, the one-form `0` and the function `f` is a solution when
`4 s = (t + r)² + w²`, `t f = 0` and `t w = 0`. -/
theorem isGaugeFixedSolution_const_iff (s t r w f : ℝ) :
    IsGaugeFixedSolution (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, s])
        (torusConstJet ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ)))
        (torusConstJet ((r • 1 + w • imQ (Pi.single 2 1), 0, f) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) ↔
      4 * s = (t + r) ^ 2 + w ^ 2 ∧ t * f = 0 ∧ t * w = 0 := by
  have hne : (ae (frameVolume (torusFrame (d := 3)))).NeBot := by
    rw [ae_frameVolume_torusFrame]
    exact ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  refine Iff.trans (eventually_congr ?_)
    (eventually_const (f := ae (frameVolume (torusFrame (d := 3)))))
  filter_upwards [torusConstJet_ae (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ)),
    torusConstJet_ae (d := 3)
      ((r • 1 + w • imQ (Pi.single 2 1), 0, f) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)] with q h1 h2
  rw [h1, h2, seibergWittenAt_torusFrame]
  simp [jetSplit, gaugeBlock, gaugeAdjointBlock, direction_torusFrame_two, frameTwoForm_apply_succ,
    spinorSMul, spinorInner, imQ_re, imQ_imI, imQ_imJ, imQ_imK, funext_iff, Fin.forall_fin_succ,
    Quaternion.ext_iff]
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    exact ⟨by linarith, h3.symm, h5⟩
  · rintro ⟨h3, h4, h5⟩
    exact ⟨⟨h4.symm, by linarith⟩, h5⟩

end Published3.SeibergWitten.GaugeFixingTest
