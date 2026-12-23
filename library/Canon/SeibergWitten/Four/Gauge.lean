/-
Gauge transformations and irreducibility of Seiberg-Witten configurations on a four-manifold.
-/
import Canon.SeibergWitten.Four.Equations

/-!
# The gauge group in dimension four

The gauge group of a spin-c structure consists of the smooth maps `u : X → S¹`.  It acts on
configurations by `(A, ψ) ↦ (A + 2 u⁻¹ du, u⁻¹ ψ)`.

## Main definitions

* `Manifold.SpincStructureFour.Configuration.GaugeEquivalent c c'`: some gauge transformation
  carries `c` to `c'`.
* `Manifold.SpincStructureFour.Configuration.IsIrreducible c`: the spinor is not identically zero.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour.Configuration

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- Two configurations are **gauge equivalent**: a smooth map `u : X → ℂ` with values of modulus
one carries `(A, ψ)` to `(A', ψ') = (A + 2 u⁻¹ du, u⁻¹ ψ)`: in every frame `i`, on its open set,
the real connection forms satisfy `θ' i = θ i + 2 Im (u⁻¹ du)`, and `ψ' = u⁻¹ ψ` everywhere.

Original citation: Morgan, The Seiberg-Witten equations.
See more: standard notion (Becker, On the Riemannian geometry of Seiberg-Witten moduli spaces, arXiv:0709.2084,
§2: the action of the gauge group Map(X, S¹) on configurations)
Convention: a scalar `u` acts on positive and negative spinors by multiplication, so on the determinant line by its square; `u⁻¹ du` is imaginary and `2 Im (u⁻¹ du)` is its real form; connection forms are compared on their open sets only. -/
def GaugeEquivalent (c c' : Configuration S) : Prop :=
  ∃ u : M → ℂ, ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
    (∀ x, c'.spinor.1 x = (u x)⁻¹ • c.spinor.1 x) ∧
    ∀ i, ∀ x ∈ S.baseSet i, ∀ v : TangentSpace (𝓡 4) x,
      c'.connection.form i x ![v] = c.connection.form i x ![v] +
        2 * ((u x)⁻¹ * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v)).im

/-- The configuration `(A, ψ)` is **irreducible**: the spinor `ψ` is not identically zero.  On a
connected manifold these are the configurations fixed by no gauge transformation other than one.

Original citation: Morgan, The Seiberg-Witten equations.
See more: standard notion (del Rio Guerra, Seiberg-Witten invariants of non-simple type and Einstein metrics,
arXiv:math/0002243, §2, Definition 2: irreducible configurations; Nicolaescu, Notes on
Seiberg-Witten Theory, Proposition 2.1.2)
Convention: the definition by the spinor; it is the one by trivial stabilisers for connected manifolds only, which are the ones it is used on. -/
def IsIrreducible (c : Configuration S) : Prop :=
  c.spinor ≠ 0

end Manifold.SpincStructureFour.Configuration
