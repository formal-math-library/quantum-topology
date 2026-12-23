/-
Configuration space integrals of Jacobi diagrams on a link in Euclidean three-space.
-/
import Canon.Jacobi.TreeDiagram
import Canon.Manifold.SolidAngle
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Configuration space integrals of Jacobi diagrams on a link

Let `γ` be a link in `ℝ³`, a family of disjoint closed curves of period `2π`, and `D` a Jacobi
diagram on as many circles.  A configuration of `D` on the link puts every leg at a point of its
component, in the cyclic order of the diagram, and every trivalent vertex at a point of space, all
these points being distinct.  A two-form `η` on pairs of points, the propagator, is pulled back
along every edge of `D`, and the product of these forms is a form of top degree on the
configurations.  Its integral is the weight of `D` in the perturbative series of Chern–Simons
theory.

## Main definitions

* `Published2.LinkIntegral.gaussForm`: the two-form of Gauss, the usual propagator of `ℝ³`.
* `Published2.LinkIntegral.edgeProduct`: the product of the forms pulled back along the edges.
* `Published2.LinkIntegral.vertexPoint`: the points of the vertices in a configuration.
* `Published2.LinkIntegral.configurationSpace`: the configurations of a diagram on a link.
* `Published2.LinkIntegral.configurationForm`: the form of top degree on the configurations.
* `Published2.LinkIntegral.integral`: the configuration space integral.
-/

open MeasureTheory Jacobi Jacobi.Diagram

noncomputable section

namespace Published2.LinkIntegral

/-- The **two-form of Gauss** on the pairs of distinct points of `ℝ³`: the pull-back of the
rotation-invariant two-form of total integral one on the unit sphere by the map that sends a pair
`(x, y)` to the direction `(y - x) / ‖y - x‖` from the first point to the second.  On two tangent
vectors `(a, b)` and `(a', b')` at `(x, y)` its value is the normalised solid angle form at `y - x`
on `b - a` and `b' - a'`.

See more: poirier-configuration-space-integral p.3
See more: altschuler-freidel-vassiliev-knot-invariants p.6
Convention: the sphere is oriented as the boundary of the unit ball; the value at a pair of equal points, outside the domain of the form, is zero. -/
def gaussForm (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ :=
  (Manifold.solidAngleForm (p.2 - p.1)).compContinuousLinearMap
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) -
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))

/-- The **product of the propagators on the edges** of a uni-trivalent graph `D`, as a form on the
positions of the vertices: every edge pulls back the two-form `η` on pairs of points by the map to
the positions of its two ends, the tail first, and these forms are multiplied.  The value is taken
at the positions `p` of the vertices, on as many tangent vectors as there are half-edges: `w a`,
for a half-edge `a`, is a velocity for every vertex, and the vectors are listed edge by edge, the
one of the tail before the one of the head.

It is the sum over the permutations `σ` of the half-edges, with their signs, of the products over
the edges of the values of `η` on the vectors numbered `σ h` and `σ h'`, for the tail `h` and the
head `h'`, divided by `2` to the number of edges.  As forms of even degree commute, the order of
the edges does not matter.

See more: poirier-configuration-space-integral p.3
See more: altschuler-freidel-vassiliev-knot-invariants p.6
Convention: the directions of the edges are given by the set `T` of the tails, meant to contain one half of every edge; `η` is any two-form on pairs of points, the sources' being the form of Gauss. -/
def edgeProduct {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (η : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (D : Diagram V L) (T : Finset (HalfEdge V L)) (p : V ⊕ L → EuclideanSpace ℝ (Fin 3))
    (w : HalfEdge V L → V ⊕ L → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((2 : ℝ) ^ T.card)⁻¹ * ∑ σ : Equiv.Perm (HalfEdge V L),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ T,
      η (p (vertexOf h), p (vertexOf (D.pair h)))
        ![(w (σ h) (vertexOf h), w (σ h) (vertexOf (D.pair h))),
          (w (σ (D.pair h)) (vertexOf h), w (σ (D.pair h)) (vertexOf (D.pair h)))]

variable {S : Type}

/-- The map from the vertices of a Jacobi diagram `D` to space that belongs to the coordinates
`x = (u, y)` of a **configuration on the link** `γ`: a leg `l` on the component `s` is at the point
of parameter `u l` of the curve `γ s`, and a trivalent vertex `v` is at the point `y v`.

See more: poirier-configuration-space-integral p.3
See more: altschuler-freidel-vassiliev-knot-invariants p.6 -/
def vertexPoint (D : TangleDiagram S) (γ : S → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3))) : D.V ⊕ D.L → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim x.2 fun l => γ (D.site l) (x.1 l)

/-- The **configuration space** of a Jacobi diagram `D` on a link `γ`, a family of closed curves
of period `2π` in `ℝ³`, one for each circle of the diagram.  A configuration is given by a
parameter in `[0, 2π)` for every leg and a point of space for every trivalent vertex, such that the
legs on every circle come in the cyclic order of the diagram and the points of all the vertices are
distinct.

See more: altschuler-freidel-vassiliev-knot-invariants p.6
See more: poirier-configuration-space-integral p.3
Convention: a point of a circle is its parameter in `[0, 2π)`; all the vertices have distinct points, as for Altschuler and Freidel, while Poirier asks this of the ends of an edge alone: the spaces differ by a null set; the curves are meant to be a link, which the definition does not ask. -/
def configurationSpace (D : TangleDiagram S) (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set ((D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3))) :=
  {x | (∀ l, x.1 l ∈ Set.Ico 0 (2 * Real.pi)) ∧
    (∀ s, ∃ r : List D.L, r.IsRotated (D.legs s) ∧ r.Pairwise fun a b => x.1 a < x.1 b) ∧
    Function.Injective (vertexPoint D γ x)}

/-- The form `∧_e ψ_e^*η` of top degree on the configurations of a Jacobi diagram `D` on a link
`γ`, in the coordinates `(u, y)`: the product of the propagators on the edges, evaluated on the
coordinate vectors.  A half-edge at a leg `l` stands for the coordinate `u l`, and the half-edge
`i` at a trivalent vertex `v` for the `i`-th coordinate of the point `y v`; the coordinates are
listed edge by edge, tail before head.  This list orients the configurations: its class changes
with the orientation of a trivalent vertex and with the direction of an edge.

See more: poirier-configuration-space-integral p.3
See more: poirier-configuration-space-integral p.16
See more: poirier-configuration-space-integral p.17
See more: altschuler-freidel-vassiliev-knot-invariants p.7
Convention: the set `T` of the tails gives the directions of the edges; the three half-edges at a trivalent vertex are in their cyclic order; tails come before heads, as for Poirier; Altschuler and Freidel put heads first, so their orientation differs by `-1` to the number of edges. -/
def configurationForm
    (η : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (D : TangleDiagram S) (T : Finset (HalfEdge D.V D.L))
    (γ : S → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3))) : ℝ :=
  edgeProduct η D.graph T (vertexPoint D γ x)
    (Sum.elim (fun a => Pi.single (Sum.inl a.1) (EuclideanSpace.single a.2 1))
      fun l => Pi.single (Sum.inr l) (deriv (γ (D.site l)) (x.1 l)))

/-- The **configuration space integral** `I_γ(D; η)` of a Jacobi diagram `D` on a link `γ` in
`ℝ³`, for a two-form `η` on pairs of points, the propagator: the integral over the configurations
of `D` on the link of the product of the forms that the edges pull back from `η`.  For the form of
Gauss it converges when no edge of `D` has both ends at one trivalent vertex, and the diagram with
one chord between two components gives their linking number.

The configurations are oriented by the orientations of the trivalent vertices, the directions of
the edges and the orientation of the link.  When `η` changes sign under the exchange of the two
points, as the form of Gauss does, the value does not depend on the directions of the edges, and
its product with the class of `D` not on the orientations of the vertices.

See more: poirier-configuration-space-integral p.3
See more: altschuler-freidel-vassiliev-knot-invariants p.7
See more: ohtsuki-problems-invariants p.58
Convention: the set `T` of tails directs the edges; the orientation is Poirier's, that of Altschuler and Freidel differs by `-1` to the number of edges; the integral is read as zero where it does not converge absolutely; any two-form on pairs of points is allowed for `η`, the sources' being Gauss's. -/
def integral
    (η : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (D : TangleDiagram S) (T : Finset (HalfEdge D.V D.L))
    (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ x in configurationSpace D γ, configurationForm η D T γ x

end Published2.LinkIntegral
