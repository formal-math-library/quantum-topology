/-
Spaces glued from tetrahedra with ordered vertices.
-/
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Basic

/-!
# Ordered gluings of tetrahedra

Finitely many tetrahedra with ordered vertices whose triangles are glued in pairs by the
order-preserving simplicial maps, such that the tetrahedra can be given signs under which paired
triangles cancel. A finite Δ-complex structure on a closed orientable pseudo 3-manifold is such a
gluing with a homeomorphism from the glued space.

## Main definitions

* `OrderedGluing`: the tetrahedra and the pairing of their triangles.
* `OrderedGluing.Space`: the glued space.
-/

noncomputable section

/-- An **ordered gluing of tetrahedra**, or closed ordered 3-cycle: finitely many tetrahedra,
each with the vertices `0, 1, 2, 3` in this order, and a pairing of all their triangles, the
triangle `(t, i)` being the one of `t` opposite to the vertex `i`, that can be oriented.  The orders
agree on common faces, so the simplicial map that glues paired triangles is the one that preserves
the order of the vertices.  With signs `εₜ = ±1` of the tetrahedra, the triangle `(t, i)` counts
`εₜ (-1)ⁱ` in the boundary of `∑ εₜ t`; the gluing can be oriented when some signs let the two
triangles of every pair cancel, so that this chain is a cycle and the glued space without its
vertices an oriented manifold.

See more: neumann-extended-bloch-group p.10
See more: neumann-extended-bloch-group p.11
See more: gtz-complex-volume-sl p.15
Convention: quasi-simplicial, so simplices need not embed and links need not be connected, as both sources allow; a choice of the signs is not part of the gluing, but is passed where it matters, as the predicate `IsOrientation` on signs; labels of the vertices by group elements are not part of the complex. -/
structure OrderedGluing where
  /-- The number of tetrahedra. -/
  numTet : ℕ
  /-- The triangle to which a triangle is glued. -/
  partner : Fin numTet × Fin 4 → Fin numTet × Fin 4
  /-- Gluing is mutual. -/
  partner_partner : ∀ a, partner (partner a) = a
  /-- No triangle is glued to itself. -/
  partner_ne : ∀ a, partner a ≠ a
  /-- There are signs of the tetrahedra under which paired triangles cancel. -/
  orientable : ∃ ε : Fin numTet → ℤˣ, ∀ f : Fin numTet × Fin 4,
      ε (partner f).1 * (-1) ^ ((partner f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)) := by decide

namespace OrderedGluing

/-- One gluing step: the point `x` of the triangle of `t` opposite to `i` is glued to the point of
the partner triangle with the same barycentric coordinates at the vertices taken in order. -/
def GlueStep (K : OrderedGluing) (a b : Fin K.numTet × stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ i : Fin 4, a.2.1 i = 0 ∧ b.1 = (K.partner (a.1, i)).1 ∧
    ∀ j : Fin 3, b.2.1 ((K.partner (a.1, i)).2.succAbove j) = a.2.1 (i.succAbove j)

/-- The space obtained from an ordered gluing: the disjoint union of the closed tetrahedra with
paired triangles identified.  Its topology, the instance below, is the quotient topology.

See more: neumann-extended-bloch-group p.11
See more: gtz-complex-volume-sl p.15
Convention: the quotient topology is the instance on this type. -/
def Space (K : OrderedGluing) : Type :=
  Quot K.GlueStep

instance (K : OrderedGluing) : TopologicalSpace K.Space :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The map of the `t`-th closed tetrahedron into the glued space. -/
def toSpace (K : OrderedGluing) (t : Fin K.numTet) (x : stdSimplex ℝ (Fin 4)) : K.Space :=
  Quot.mk _ (t, x)

end OrderedGluing

end
