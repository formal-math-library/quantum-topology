import Canon.SeibergWitten.Monopole

/-!
# The Chern-Simons-Dirac functional

## Main definitions

* `Published3.chernSimonsDiracDensity he u x J`: the integrand at `x` of the Chern-Simons-Dirac
  functional, as a function of the first-order jet `J` of a configuration.
* `Published3.chernSimonsDirac he u c`: the value of the functional at the configuration `c`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory SeibergWitten

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The **density of the Chern-Simons-Dirac functional** at the point `x`: the function
`(1/2) Re ⟨ψ, D_A ψ⟩ + (1/2) ∗((A - A₀) ∧ (F_A + F_{A₀}))` of the first-order jet
`((ψ, a), (dψ, da))` of a configuration `(ψ, A)`, `A = A₀ + i a`.  Its integral over a closed
three-manifold is the functional.  The star takes a three-form to its quotient by the volume form of
the frame `e`, and `a ∧ β` goes to the sum over `k`, modulo three, of
`a (e k) β (e (k + 1), e (k + 2))`.  The source's domain is that of smooth nowhere zero fields `u`;
outside it, the unit field of `u` is `0` where `u` is, and its derivative counts as `0` where there
is none.

See more: bohn-intro-sw-3-manifolds p.19
Convention: the frame `e` is orthonormal and positive; the spin-c structure is that of the nowhere zero field `u`, and the fixed connection `A₀` is the base connection of `e` and `u`; with `A - A₀ = i a` the second term is `-(1/2) a ∧ (F_A + F_{A₀}) / i`. -/
def chernSimonsDiracDensity (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) : ℝ :=
  (1 / 2) * (spinorInner (direction he u x) J.1.1
      (dirac he u x J.1.2 J.1.1 fun i => (J.2 i).1)).re -
    (1 / 2) * ∑ k, J.1.2 k *
      (curvature he u x J.1.2 (fun i => (J.2 i).2) (k + 1) (k + 2) +
        curvature he u x 0 0 (k + 1) (k + 2))

/-- The **Chern-Simons-Dirac functional** on the configurations of a closed three-manifold:
`csd (ψ, A) = (1/2) ∫ (⟨ψ, D_A ψ⟩ dv + (A - A₀) ∧ (F_A + F_{A₀}))`.  It is the integral of its
density over the volume of the frame.

See more: bohn-intro-sw-3-manifolds p.19
Convention: frame model: `e` is orthonormal and positive, the spin-c structure is that of the nowhere zero field `u`, and `A₀` is the base connection of `e` and `u`; the real part of `⟨ψ, D_A ψ⟩` is integrated, the integral of the imaginary part being zero. -/
def chernSimonsDirac [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c : Configuration he) : ℝ :=
  ∫ x, chernSimonsDiracDensity he u x (c.1 x) ∂frameVolume e

end Published3
