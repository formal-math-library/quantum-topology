/-
The compactified configuration space of a Jacobi diagram on a link.
-/
import Canon.Jacobi.KnotCompactification
import Canon.Published2.LinkIntegral.Integral

/-!
# The compactified configuration space of a diagram on a link

Put `ℝ³` in `S³ ⊆ ℝ⁴` by the inverse stereographic projection and let the pole stand for one more,
fixed, point at infinity.  A configuration is recorded by these points and, for every set of them,
by the unit vector of their differences with their barycentre.  The closure of these records is the
compactification of Fulton–MacPherson type: it keeps the directions from which points run together
or off to infinity.

## Main definitions

* `Published2.LinkConfiguration.blowupMap D γ`: the record of a configuration of `D` on a link `γ`.
* `Published2.LinkConfiguration.compactification D γ`: the closure of the records.
-/

open Jacobi Published2.LinkIntegral

noncomputable section

namespace Published2.LinkConfiguration

variable {S : Type}

/-- The **embedding of the configurations** of a Jacobi diagram `D` on a link `γ` into the product
of the blow-ups of all diagonals: it records the points of the vertices in `S³`, one more point
being fixed at the pole, and for every set of these points the unit vector of their differences with
their barycentre.

See more: poirier-configuration-space-integral p.4
See more: thurston-integral-expressions-vassiliev p.11
Convention: the manifold is `S³`, the unit sphere of `ℝ⁴`, and `∞` is its pole `(0, 0, 0, 1)`; off the diagonal a point of a blow-up is recorded by its positions and the unit vector from their barycentre, as in `Jacobi.knotBlowupMap`; a set of one point, or of equal points, gets the zero vector. -/
def blowupMap (D : TangleDiagram S) (γ : S → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3))) :
    (Option (D.V ⊕ D.L) → EuclideanSpace ℝ (Fin 4)) ×
      (Finset (Option (D.V ⊕ D.L)) → Option (D.V ⊕ D.L) → EuclideanSpace ℝ (Fin 4)) :=
  let p : Option (D.V ⊕ D.L) → EuclideanSpace ℝ (Fin 4) := fun a =>
    a.elim (EuclideanSpace.single 3 1) fun a => Knot.stereoInv (vertexPoint D γ x a)
  (p, fun A => diagonalDirection A p)

/-- The **compactified configuration space** of a Jacobi diagram `D` on a link `γ`, a family of
closed curves of period `2π` in `ℝ³`: the closure of the configurations in the product of the
blow-ups of all diagonals.

See more: poirier-configuration-space-integral p.4
See more: thurston-integral-expressions-vassiliev p.11
Convention: a set; that it is a manifold with corners is a theorem; the legs keep the cyclic order of the diagram, while `Jacobi.knotCompactification` has all orders. -/
def compactification (D : TangleDiagram S) (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set ((Option (D.V ⊕ D.L) → EuclideanSpace ℝ (Fin 4)) ×
      (Finset (Option (D.V ⊕ D.L)) → Option (D.V ⊕ D.L) → EuclideanSpace ℝ (Fin 4))) :=
  closure (blowupMap D γ '' configurationSpace D γ)

end Published2.LinkConfiguration
