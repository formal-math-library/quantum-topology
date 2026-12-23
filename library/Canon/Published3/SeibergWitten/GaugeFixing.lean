/-
The Seiberg-Witten equations with gauge fixing.
-/
import Canon.SeibergWitten.NondegenerateSign

/-!
# The gauge-fixed Seiberg-Witten equations

To find the monopoles near a configuration `c` up to gauge, one looks for them in the slice at `c`.
The equation of the slice and an additional function turn the Seiberg-Witten equations for
`c + (φ, i b)` into an elliptic system for the triple `(φ, i b, i f)`, whose linearisation at zero
is the operator `T` of the configuration `c`.

## Main definitions

* `Published3.SeibergWitten.IsGaugeFixedSolution he u η c J`: the triple `J` solves the gauge-fixed
  equations at the configuration `c`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

namespace Published3.SeibergWitten

open _root_.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The triple `J = (φ, i b, i f)` of a spinor, a one-form and a function, all of class `L²_1`,
solves the **gauge-fixed Seiberg-Witten equations** at the configuration `c = (ψ, A)`:
`SW (ψ + φ, A + i b) + G_c (i f) = 0` and `G_c^* (φ, i b) = 0`.  Here
`SW (ψ, A) = (D_A ψ, (1/2) q(ψ) - ∗(F_A + i η))` is the Seiberg-Witten map perturbed by `i η`,
`G_c (i f) = (-(i f) ψ, 2 d(i f))` is the infinitesimal gauge action at `c`, and `G_c^*` is its
formal adjoint, which vanishes on the tangent vectors of the slice.

Original citation: Kronheimer, Mrowka, Monopoles and Three-Manifolds.
See more: standard notion (Coulomb gauge fixing for the Seiberg-Witten equations of a 3-manifold, Becker, On
the Riemannian geometry of Seiberg-Witten moduli spaces, arXiv:0709.2084)
Convention: frame model, `e` orthonormal, spin-c structure of the nowhere zero field `u`; weak derivatives along `e`, equations almost everywhere; `b` and `f` are real. -/
def IsGaugeFixedSolution (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) : Prop :=
  ∀ᵐ x ∂frameVolume e,
    seibergWittenAt he u η x (c.1 x + (jetSplit (J.1 x)).1) +
        gaugeBlock he u x (c.1 x).1.1 (jetSplit (J.1 x)).2 = 0 ∧
      gaugeAdjointBlock he u x (c.1 x).1.1 (jetSplit (J.1 x)).1 = 0

end Published3.SeibergWitten
