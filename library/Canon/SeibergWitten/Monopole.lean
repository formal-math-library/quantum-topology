/-
Configurations and perturbed Seiberg-Witten monopoles on a three-manifold with a frame and a
nowhere vanishing vector field.
-/
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Canon.Manifold.SobolevJets
import Canon.SeibergWitten.Dirac

/-!
# Seiberg-Witten monopoles in the frame model

Let `M` be a three-manifold with a global frame `e` of vector fields and a nowhere vanishing
vector field `u`.  The frame gives the metric for which it is orthonormal and trivialises the
spinor bundle of the spin-c structure of `u`; gauge fields are written `A₀ + i a` with `a` a real
one-form, given by its three components in the frame (see `Canon/SeibergWitten/Dirac.lean`).

## Main definitions

* `SeibergWitten.Configuration he`: the configurations of Sobolev class `L²_1`: pairs of a
  spinor `ψ : M → ℍ[ℝ]` and a one-form `a : M → Fin 3 → ℝ`, with their weak derivatives.
* `SeibergWitten.seibergWittenAt he u η x J`: the perturbed Seiberg-Witten map at the point `x`,
  on the first-order jet `J` of a configuration.
* `SeibergWitten.IsMonopole he u η c`: the configuration `c` solves the Seiberg-Witten equations
  perturbed by the two-form `i η`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The configuration space `C₁ (σ) = L²₁ (M, S (σ)) × A₁ (σ)` of Seiberg-Witten theory on the
three-manifold `M` with frame `e`, in Sobolev class `L²_1`: a configuration is a pair of a
spinor field `ψ : M → ℍ[ℝ]` and a gauge field `A₀ + i a`, `a : M → Fin 3 → ℝ` the components in
the frame of a real one-form, both of class `L²_1`.  It is the space
`Manifold.frameSobolevJets` of functions with values in `ℍ[ℝ] × (Fin 3 → ℝ)`, so a
configuration carries the weak derivatives of `ψ` and `a` along the frame: at almost every `x`,
`(c.1 x).1 = (ψ x, a x)` and `(c.1 x).2 i` is the derivative along `e i`.  The space does not
depend on the spin-c structure: in the frame model the spinor bundle of the spin-c structure of
a nowhere zero field `u` is `M × ℍ` whatever `u` is, and the structure enters the equations
through `u`.

See more: bohn-intro-sw-3-manifolds p.27
Convention: the frame `e` trivialises the bundles: `S (σ)` is `M × ℍ`, and `A₁ (σ) = {A₀ + i a}` for the connection `A₀` of the frame model and the real one-forms `a` of class `L²₁`, given by their three components in `e`; the class `L²₁` is that of the metric making `e` orthonormal, and an element carries the weak derivatives of `ψ` and `a` along `e`, which `ψ` and `a` determine on a Hausdorff σ-compact `M`; `M` need not be compact or oriented. -/
abbrev Configuration [BoundarylessManifold I M] (he : IsLocalFrameOn I E ∞ e univ) : Type _ :=
  ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ)) he)

/-- The perturbed Seiberg-Witten map at the point `x`, as a function of the first-order jet
`J = ((ψ, a), (dψ, da))` of a configuration: the pair of the spinor `D_A ψ` and of the vector
with components `(1/2) q(ψ) (e k) / i - (F_A + i η) (e (k+1), e (k+2)) / i`, that is the components
in the frame of the one-form `((1/2) q(ψ) - ∗(F_A + i η)) / i`.  Here `A = A₀ + i a`, `D_A` is
`SeibergWitten.dirac`, `F_A / i` is `SeibergWitten.curvature`, `q` is `SeibergWitten.quadratic`
for the direction of `u`, and the Hodge star of a two-form `β` has components
`(∗β) (e k) = β (e (k+1), e (k+2))`, indices modulo three. -/
def seibergWittenAt (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  (dirac he u x J.1.2 J.1.1 (fun i => (J.2 i).1),
    fun k => (1 / 2) * (quadratic (direction he u x) J.1.1 (Pi.single k 1)).im
      - (curvature he u x J.1.2 (fun i => (J.2 i).2) (k + 1) (k + 2)
          + η x ![e (k + 1) x, e (k + 2) x]))

/-- The configuration `c = (ψ, A₀ + i a)` is a monopole for the perturbation `i η`, where `η` is
a real two-form on `M`: it solves the perturbed Seiberg-Witten equations
`D_A ψ = 0` and `∗(F_A + i η) = (1/2) q(ψ)` almost everywhere for the volume of the frame, with
the weak derivatives of `ψ` and `a` in the Dirac operator and the curvature.  Equivalently the
perturbed Seiberg-Witten map `SeibergWitten.seibergWittenAt` vanishes at almost every point.
The source's domain is that of smooth nowhere zero fields `u`; outside it, the unit field `n` of
`u` is `0` where `u = 0`, and the derivatives of `n` count as `0` where `n` is not
differentiable.

See more: bohn-intro-sw-3-manifolds p.66
Convention: frame model, `e` orthonormal; spin-c structure of the nowhere zero field `u` (Turaev): spinors `ℍ`-valued, `i` acts by right multiplication by `-n`, `n = u/|u|` (`0` where `u` is, derivative `0` where none exists); `A = A₀ + i a`, `A₀` holding the terms in `dn`; perturbation `i η`; class `L²_1`. -/
def IsMonopole [BoundarylessManifold I M] (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) : Prop :=
  ∀ᵐ x ∂frameVolume e, seibergWittenAt he u η x (c.1 x) = 0

end SeibergWitten
