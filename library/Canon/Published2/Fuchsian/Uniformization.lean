import Canon.Published2.DisplacementLength
import Canon.Published2.HyperbolicAxis
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Fuchsian uniformisation and closed geodesics

A hyperbolic surface `S`, closed or with punctures, is the quotient of the upper half-plane by a
group of matrices in `SL(2, ℝ)`, which is isomorphic to the fundamental group of `S`.  The elements
that belong to the curves round a puncture are parabolic.  The other non-trivial elements are
hyperbolic, and the axis of each of them projects to a closed geodesic of `S`.

## Main definitions

* `Published2.Fuchsian.IsUniformization ρ p`: the map `p : ℍ → S` is the covering of a surface `S`
  by the upper half-plane whose deck group is the image of the representation `ρ`.
* `Published2.Fuchsian.IsClosedGeodesic h g c`: the closed curve `c` in the uniformised surface `S`
  is the closed geodesic in the class of the element `g` of the fundamental group.
-/

open scoped UpperHalfPlane MatrixGroups

namespace Published2.Fuchsian

/-- The map `p : ℍ → S` is a *Fuchsian uniformisation* of the surface `S` by the representation
`ρ : G → SL(2, ℝ)`: it presents `S` as the quotient `ℍ / Δ` of the upper half-plane by the Fuchsian
group `Δ` of the Möbius transformations of the matrices `ρ g`, and different elements of `G` have
different matrices.  So `p` is the universal covering of `S`, with the group `G` of deck
transformations.

See more: chekhov-fock-quantum-teichmuller p.6
Convention: `G` is the fundamental group of `S`, to which every group `G` with this property is isomorphic; the representation of the source, in `PSL(2, ℝ)`, is lifted to `SL(2, ℝ)`. -/
structure IsUniformization {G S : Type*} [Group G] [TopologicalSpace S] (ρ : G →* SL(2, ℝ))
    (p : ℍ → S) : Prop where
  /-- The map is the covering of a quotient by the group of the matrices. -/
  isQuotientCoveringMap : IsQuotientCoveringMap p ρ.range
  /-- Different elements of the group have different matrices. -/
  injective : Function.Injective ρ

/-- Let `S` be a hyperbolic surface, uniformised by a representation `ρ` of its fundamental group
`G`.  The closed curve `c` in `S` is the *closed geodesic* in the class of the element `g` of `G`:
it is covered by a curve `γ` in the upper half-plane that runs along the axis of the hyperbolic deck
transformation `ρ g` with constant speed, and `ρ g` translates the points of `γ` by one period.  So
the length of `c` is the displacement length of `ρ g`.  It is a simple closed geodesic if `c` is
injective.

See more: chekhov-fock-quantum-teichmuller p.6
Convention: the curve has a direction, that of the translation, and its starting point may be any point of the geodesic; the closed geodesic of a power of `g` is that of `g`, run through several times. -/
def IsClosedGeodesic {G S : Type*} [Group G] [TopologicalSpace S] {ρ : G →* SL(2, ℝ)} {p : ℍ → S}
    (_h : IsUniformization ρ p) (g : G) (c : Circle → S) : Prop :=
  (ρ g : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic ∧ ∃ γ : ℝ → ℍ,
    (∀ t, γ t ∈ HyperbolicAxis.axis (ρ g)) ∧
    (∀ s t, dist (γ s) (γ t) = displacementLength (ρ g) * |s - t|) ∧
    (∀ t, γ (t + 1) = ρ g • γ t) ∧ ∀ t, c (Circle.exp (2 * Real.pi * t)) = p (γ t)

end Published2.Fuchsian
