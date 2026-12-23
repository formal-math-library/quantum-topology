/-
The lift to `SL(2, ℝ)` of the Fuchsian group of a hyperbolic surface that a spin structure picks.
-/
import Canon.Surface.SpinStructure
import Canon.Teichmuller.HolonomyLift
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Spin groups of hyperbolic surfaces

A complete hyperbolic surface `S` is the quotient of the upper half-plane by a Fuchsian group, a
group of Möbius transformations.  An element of this group is a matrix up to sign.  A spin structure
of `S` chooses the signs, in such a way that the chosen matrices are a group: along an immersed
closed curve the holonomy has a canonical lift to `SL(2, ℝ)`, which the spin structure corrects by
its value on the velocity of the curve.

## Main definitions

* `Published2.IsSpinGroup σ p Γ`: the subgroup `Γ` of `SL(2, ℝ)` is the lift of the Fuchsian group
  of a hyperbolic surface for the spin structure `σ`.
-/

open UpperHalfPlane Manifold Manifold.PuncturedTangentBundle Teichmuller
open scoped Manifold ContDiff MatrixGroups

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S]

/-- The subgroup `Γ` of `SL(2, ℝ)` is the **spin group** of a hyperbolic surface: the lift of its
Fuchsian group that the spin structure `σ` picks.  The surface is `S`, with the uniformising
projection `p : ℍ → S`, a local diffeomorphism that presents `S` as the quotient `ℍ / Γ`.  Along an
immersed closed curve `K` of `S` the holonomy has a canonical lift `M` to `SL(2, ℝ)`, which follows
the velocity of `K`.  The group `Γ` contains `M` if `σ` has the value `1` on the closed curve of the
velocity vectors of `K`, that is, if this curve lifts to a closed curve of the double covering `σ`.
Otherwise `Γ` does not contain `M`, but `-M`.

See more: bonahon-wong-quantum-traces p.5
See more: bonahon-wong-quantum-traces p.12
See more: bonahon-wong-quantum-traces p.13
Convention: for a complete hyperbolic metric on the surface itself; the group is the image of the source's homomorphism from the fundamental group. -/
def IsSpinGroup {v₀ : PuncturedTangentBundle I S} (σ : Surface.SpinStructureB I S v₀) (p : ℍ → S)
    (Γ : Subgroup SL(2, ℝ)) : Prop :=
  IsUniformization Γ p ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p ∧
    ∀ (K : C(Circle, S)) (hK : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ => K (Circle.exp t))
      (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ) I (fun t : ℝ => K (Circle.exp t)) t ≠ 0)
      (h : FundamentalGroup (PuncturedTangentBundle I S) v₀) (M : SL(2, ℝ)),
      FundamentalGroup.RepresentsLoop h (tangentLift K hK hreg) →
        IsHolonomyLift p id (fun t => K (Circle.exp (2 * Real.pi * t))) M →
          (M ∈ Γ ↔ σ.toMonoidHom h = 1)

end Published2
