/-
The lift to `SL(2, ℝ)` of the Fuchsian group of a hyperbolic surface that a spin structure picks.
-/
import Canon.Surface.SpinStructure
import Canon.Teichmuller.HolonomyLift
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The spin lift of a Fuchsian group

Let `S` be a complete hyperbolic surface, the quotient of the upper half-plane by a Fuchsian group
of Möbius transformations.  Over each of these transformations lie two matrices of `SL(2, ℝ)`, and
a spin structure on `S` picks one of them.  Follow the direction of an immersed closed curve `γ`
once around: this gives a matrix `M` over the covering transformation of `γ`
(`Teichmuller.IsHolonomyLift`).  The matrix that is picked is `M` when the spin structure is trivial
on the tangent vectors of `γ`, and `-M` when it is not.  The matrices that are picked form a group
that does not contain `-1`, the spin lift of the Fuchsian group.

The holonomy of a hyperbolic 3-manifold has its spin lift in `Hyperbolic.DevelopingPair.IsSpinLift`,
where frames take the place of tangent vectors.

## Main definition

* `Published5.IsSpinLift ξ p Γ`: the group `Γ` is the spin lift, for the spin structure `ξ`, of the
  Fuchsian group of the hyperbolic surface with universal covering `p`.
-/

open UpperHalfPlane Manifold Manifold.PuncturedTangentBundle
open scoped Manifold ContDiff MatrixGroups

namespace Published5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S]

/-- The subgroup `Γ` of `SL(2, ℝ)` is the **spin lift** of the Fuchsian group of the hyperbolic
surface `S` for the spin structure `ξ`, the lift of this group of Möbius transformations to
`SL(2, ℝ)` that `ξ` determines.  The complete hyperbolic metric of `S` is given by the covering
`p : ℍ → S`, a local diffeomorphism that presents `S` as the quotient `ℍ / Γ`.

The group `Γ` does not contain `-1`, so that it has one matrix over each covering transformation;
and for every smooth immersed closed curve `γ` of `S` it contains the matrix `M` that follows the
direction of `γ` once around, when `ξ` is `1` on the loop of the tangent vectors of `γ`, and `-M`
when `ξ` is `-1` on that loop.

See more: Natanzon, Pratoussevitch, Higher Arf functions and topology of the moduli space of higher spin
Riemann surfaces, arXiv:math/0411375, Definition 3.1, Proposition 3.1 (m = 2); Mathews, Spinors and
horospheres, arXiv:2308.09233
See more: R. C. Penner, A. M. Zeitlin, Decorated super-Teichmüller space, J. Differential Geom. 111 (2019), 527–566
Convention: a lift is a subgroup of SL(2, ℝ) that maps bijectively onto the Fuchsian group; a closed geodesic has a matrix of negative trace in Γ exactly when ξ is -1 on its tangent vectors, the spin structure of the circle that extends over a disc; S is connected and need not be of finite type. -/
structure IsSpinLift {v₀ : PuncturedTangentBundle I S} (ξ : Surface.SpinStructureB I S v₀)
    (p : ℍ → S) (Γ : Subgroup SL(2, ℝ)) : Prop where
  /-- The surface is the quotient of the upper half-plane by the group. -/
  isUniformization : Teichmuller.IsUniformization Γ p
  /-- The hyperbolic metric is a smooth metric of the surface. -/
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p
  /-- Over each covering transformation lies one matrix of the group. -/
  neg_one_notMem : -1 ∉ Γ
  /-- The matrix over a closed curve is the one that the spin structure picks. -/
  mem_of_curve : ∀ (γ : C(Circle, S))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) (M : SL(2, ℝ)),
    FundamentalGroup.RepresentsLoop g (tangentLift γ hγ hreg) →
      Teichmuller.IsHolonomyLift p id (fun t => γ (Circle.exp (2 * Real.pi * t))) M →
        (ξ.toMonoidHom g = 1 → M ∈ Γ) ∧ (ξ.toMonoidHom g = -1 → -M ∈ Γ)

end Published5
