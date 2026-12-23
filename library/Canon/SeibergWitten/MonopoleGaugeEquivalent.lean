/-
Monopoles and gauge equivalence in the smooth Seiberg-Witten theory of a closed three-manifold.
-/
import Mathlib.Geometry.Manifold.ContMDiffMap
import Canon.SeibergWitten.Monopole

/-!
# Smooth monopoles and gauge equivalence

Let `M` be a closed three-manifold with a global frame `e`, orthonormal for the metric, and with
the spin-c structure of a smooth vector field `u` without zeros.  In this model a smooth spinor is
a smooth function `ψ : M → ℍ[ℝ]`, and a smooth unitary connection on the determinant line bundle
is `A₀ + i a` for a smooth one-form `a`, given by its three components in `e`.

Here the Seiberg-Witten equations are read with classical derivatives at every point, and gauge
transformations are smooth maps to the circle.  The Sobolev versions of the two notions, on which
the counts of monopoles rest, are `SeibergWitten.IsMonopole` and `SeibergWitten.GaugeEquivalent`.

## Main definitions

* `SeibergWitten.SmoothConfiguration I M`: the smooth pairs `(ψ, a)`.
* `SeibergWitten.monopoleGaugeEquivalence he u hu hu0 η`: the property of a smooth configuration
  of being an `η`-monopole, together with the relation of gauge equivalence.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

variable (I M) in
/-- A smooth configuration in the frame model: a smooth map `x ↦ (ψ x, a x)` whose first entry
is the spinor and whose second entry gives the components of the one-form `a` of the connection
`A₀ + i a` in the frame. -/
abbrev SmoothConfiguration : Type _ :=
  ContMDiffMap I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) M (ℍ[ℝ] × (Fin 3 → ℝ)) ∞

/-- On a closed manifold, for a perturbation `i η`: the property of a smooth configuration to be
an `η`-monopole, and gauge equivalence of smooth configurations.

The first entry holds of `(ψ, A)`, `A = A₀ + i a`, when at each point `x` one has
`D_A ψ = 0` and `∗(F_A + i η) = (1/2) q(ψ)`; the latter is divided by `i` and read in the three
components `(∗ω) (e k) = ω (e (k + 1), e (k + 2))`, indices modulo three.  The Dirac operator,
the curvature and the quadratic map are `SeibergWitten.dirac`, `SeibergWitten.curvature` and
`SeibergWitten.quadratic`, fed with the classical derivatives along `e`.

The second entry relates `c = (ψ, A)` to `c' = (ψ', A')` when a smooth `γ : M → ℂ` of modulus
one gives `ψ' = γ⁻¹ ψ` and `A' = A + 2 γ⁻¹ dγ`, that is
`a' (e i) = a (e i) + 2 Im (γ⁻¹ (e i γ))`, at every point.  It is asked of all configurations,
monopoles or not.

See more: bohn-intro-sw-3-manifolds p.66
Convention: pair (monopole property, gauge equivalence); frame model: `e` orthonormal oriented frame (every closed oriented 3-manifold has one), spin-c structure of smooth nowhere zero `u`, `A = A₀ + i a`; closed = compact Hausdorff, no boundary; real `η` for `i η`, smoothness and closedness not asked. -/
def monopoleGaugeEquivalence [CompactSpace M] [T2Space M] [BoundarylessManifold I M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (_hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (_hu0 : ∀ x, u x ≠ 0) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (SmoothConfiguration I M → Prop) ×
      (SmoothConfiguration I M → SmoothConfiguration I M → Prop) :=
  (fun c => ∀ x,
      dirac he u x (c x).2 (c x).1 (fun i => (frameDeriv e i c x).1) = 0 ∧
      ∀ k : Fin 3, curvature he u x (c x).2 (fun i => (frameDeriv e i c x).2) (k + 1) (k + 2)
          + η x ![e (k + 1) x, e (k + 2) x] =
        (1 / 2) * (quadratic (direction he u x) (c x).1 (Pi.single k 1)).im,
    fun c c' => ∃ γ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ γ ∧ (∀ x, ‖γ x‖ = 1) ∧
      ∀ x, (c' x).1 = spinorSMul (direction he u x) (γ x)⁻¹ (c x).1 ∧
        ∀ i, (c' x).2 i = (c x).2 i + 2 * ((γ x)⁻¹ * frameDeriv e i γ x).im)

end SeibergWitten
