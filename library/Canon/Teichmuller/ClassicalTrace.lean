/-
The classical trace: the traces of the holonomies of hyperbolic metrics along closed curves,
as Laurent polynomials in the square roots of the shear coordinates.
-/
import Canon.Lemmas.QuantumTrace.Components.Restrict
import Canon.Skein.ChekhovFock
import Canon.Skein.TangleAlgebra
import Canon.Skein.VerticalArc
import Canon.Teichmuller.HolonomyLift
import Canon.Teichmuller.Shear
import Canon.Teichmuller.ShearEvaluation

/-!
# The classical trace homomorphism

Let `S` be a punctured surface with an ideal triangulation.  A hyperbolic structure on `S` is
seen through a developing map on a covering space of `S`, as in `Teichmuller.IsDevelopment`; the
complete metric of a uniformised surface without boundary is the case of the identity of the
upper half-plane.  The structures that have shear coordinates are those whose developing map
sends every lifted face of the triangulation onto an ideal triangle of the hyperbolic plane
(`Teichmuller.IsShearCoordinates`).  For such a structure and a closed curve immersed in `S`,
the trace of the holonomy along the curve, lifted to `SL(2, ℝ)` by means of the tangent of the
curve, is a Laurent polynomial whose variables are the square roots of the structure's shear
coordinates, and this polynomial does not depend on the structure.  The surface need not be connected: a
closed curve lies in one component, and the structures are those of this component.  Sending a
knot with vertical framing to the polynomial of its projection gives, for a surface without
boundary, an algebra homomorphism from the skein algebra at `A = 1` to the commutative algebra of
these Laurent polynomials, the Chekhov–Fock square root algebra at `ω = 1`: the classical trace.

## Main definitions

* `Teichmuller.IsClassicalTrace.IsTraceAlong π dev γ v`: the number `v` is the trace of the
  canonical lift of the holonomy along the closed curve `γ`.
* `Teichmuller.IsClassicalTrace.IsShearOnComponent lam π dev x`: the positive numbers `x` are, on
  one component of the surface, the shear coordinates of a hyperbolic structure.
* `Teichmuller.IsClassicalTrace.IsTraceExpression lam π dev γ P`: the Laurent polynomial `P`
  expresses the trace along the closed curve `γ` in terms of the shear coordinates of one
  hyperbolic structure.
* `Teichmuller.IsClassicalTrace.IsTracePolynomial lam K P`: the Laurent polynomial `P` expresses
  the trace of the holonomy along the knot `K` in terms of the shear coordinates, for all
  hyperbolic structures.
* `Teichmuller.IsClassicalTrace o lam τ`: for a surface without boundary, the algebra
  homomorphism `τ` from the skein algebra at `A = 1` to the balanced Chekhov–Fock algebra at
  `ω = 1` sends every knot to such a polynomial.
-/

open UpperHalfPlane MulOpposite
open scoped Manifold ContDiff MatrixGroups

universe u

namespace Teichmuller

/-- The real number `v` is the trace of the canonical lift to `SL(2, ℝ)` of the holonomy along
the immersed closed curve `γ` of the surface `S`, for the hyperbolic structure with developing
map `dev` on the covering space `X` of `S` with projection `π` (`Teichmuller.IsHolonomyLift`).
The lift is a matrix, not a matrix up to sign, so the trace has a sign: it is `-2` for a small
circle.  It does not depend on the lift of the curve to `X`. -/
def IsClassicalTrace.IsTraceAlong {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    (π : X → S) (dev : X → ℍ) (γ : ℝ → S) (v : ℝ) : Prop :=
  ∃ M : SL(2, ℝ), IsHolonomyLift π dev γ M ∧ v = Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℝ)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F] [Fintype E]

/-- The positive numbers `x e`, one for every edge of the ideal triangulation `lam` of `S`, are the
shear coordinates of a hyperbolic structure on one component `C` of `S`.  The space `X` is the
universal covering space of `C`, with projection `π`, and `dev` is the developing map; so the open
and closed set `C` is connected.  The faces of `lam` in `C` form an ideal triangulation of `C`, and
the numbers `x e` on its edges are the shear parameters of the structure
(`Teichmuller.IsShearCoordinates`).  The numbers on the other edges are arbitrary. -/
def IsClassicalTrace.IsShearOnComponent {X : Type*} [TopologicalSpace X]
    (lam : Surface.IdealTriangulation S F E) (π : X → S) (dev : X → ℍ) (x : E → ℝ) : Prop :=
  (∀ e, 0 < x e) ∧ ∃ (C : Set S) (hC : IsClopen C) (hπ : ∀ a, π a ∈ C),
    IsShearCoordinates (lam.restrictClopen hC) (Set.codRestrict π C hπ) dev fun e => x e

/-- The Laurent polynomial `P` in the variables given by the square root of each shear coordinate
along the ideal triangulation `lam` expresses the trace of the holonomy along the immersed closed
curve `γ` of `S`, for the hyperbolic structure with developing map `dev` on the covering space `X` of a component
of `S`, with projection `π`.  That is: if `x` are the shear coordinates of the structure along the
edges of `lam` and `v` is the trace of the canonical lift of its holonomy along `γ`, then the
value of `P` at the square roots of the numbers `x e` is `v`.  A structure without shear
coordinates, such as one with a lifted face that is not developed onto an ideal triangle,
imposes no condition. -/
def IsClassicalTrace.IsTraceExpression {X : Type*} [TopologicalSpace X]
    (lam : Surface.IdealTriangulation S F E) (π : X → S) (dev : X → ℍ) (γ : ℝ → S)
    (P : Skein.ChekhovFock ℂ 1 lam.side) : Prop :=
  ∀ (x : E → ℝ) (v : ℝ), IsClassicalTrace.IsShearOnComponent lam π dev x →
    IsClassicalTrace.IsTraceAlong π dev γ v → shearEval 1 lam.side x P = (v : ℂ)

/-- The Laurent polynomial `P` in the variables given by the square root of each shear coordinate
along the ideal triangulation `lam` expresses the trace of the holonomy along the knot `K`.  That is: for every
hyperbolic structure on a component of `S`, given by a developing map `dev` on a covering space `X`
of the component with projection `π`, and for every closed curve `γ` of `S` over which `K` is a knot
with vertical framing, `P` expresses the trace of the holonomy of the structure along `γ`
(`Teichmuller.IsClassicalTrace.IsTraceExpression`). -/
def IsClassicalTrace.IsTracePolynomial (lam : Surface.IdealTriangulation S F E)
    (K : Skein.StatedSurfaceTangle (𝓡∂ 2) S) (P : Skein.ChekhovFock ℂ 1 lam.side) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (π : X → S) (dev : X → ℍ) (γ : ℝ → S),
    K.IsVerticalKnot γ → IsClassicalTrace.IsTraceExpression lam π dev γ P

/-- The algebra homomorphism `τ`, from the skein algebra of the oriented surface `S`, without
boundary, at `A = 1` to the balanced Chekhov–Fock algebra at `ω = 1` of the ideal triangulation
`lam`, is the *classical trace homomorphism*: to the class of a knot it associates the Laurent
polynomial that expresses the trace of the holonomy along the knot in terms of the square roots
of the shear coordinates of a hyperbolic metric (`Teichmuller.IsClassicalTrace.IsTracePolynomial`).

In detail, let a hyperbolic metric on `S` be given by a developing map `dev` on a covering
space `X` of `S` with projection `π`, which sends the lifted faces of `lam` onto ideal triangles
of the hyperbolic plane, let `x` be its shear coordinates along the edges of `lam`, let `K` be
a knot with vertical framing in `S × ℝ` whose projection is the immersed closed curve `γ`, and
let `M` be the canonical lift to `SL(2, ℝ)` of the holonomy of the metric along `γ`.  Then the
value of `τ [K]` at the square roots of the numbers `x e` is the trace of `M`.  If `S` is not
connected, this is asked of the hyperbolic metrics on its components
(`Teichmuller.IsClassicalTrace.IsShearOnComponent`).

That such a homomorphism exists is a theorem of Bonahon and Wong.

Convention: `S` need not be connected, a metric being given on one component; `τ` has the codomain `Z¹_λ` of balanced Laurent polynomials, as in Theorem 1 of the source; its introduction writes the fraction algebra `Ẑ¹_λ`, whose Laurent polynomials are exactly these; the skein algebra at `A = 1` carries the opposite of the stacking product, its parameter written `1⁻¹ ^ 2`; a hyperbolic metric is given by a developing map on a covering space that sends the lifted faces onto ideal triangles, as in §1.2 of the source, complete or not.

See more: bonahon-wong-quantum-traces p.2 ; bonahon-wong-quantum-traces p.5 -/
def IsClassicalTrace [BoundarylessManifold (𝓡∂ 2) S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (lam : Surface.IdealTriangulation S F E)
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) lam.side)) : Prop :=
  ∀ K : Skein.StatedSurfaceTangle (𝓡∂ 2) S,
    IsClassicalTrace.IsTracePolynomial lam K
      (τ (op (Skein.CoarseStatedSkein.mk o ℂ _ K)) : Skein.ChekhovFock ℂ 1 lam.side)

end Teichmuller
