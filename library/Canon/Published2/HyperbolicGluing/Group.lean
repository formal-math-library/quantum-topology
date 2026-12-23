/-
The group of the face pairings of a gluing of ideal tetrahedra.
-/
import Canon.Published2.EdgeDegree
import Canon.Published2.HyperbolicGluing

/-!
# The group of the face pairings of ideal tetrahedra

When ideal tetrahedra that are glued by isometries fit together around every edge, the glued space
is a hyperbolic manifold. Poincaré's polyhedron theorem says when this manifold is the orbit space
of the group that the isometries generate.

## Main definitions

* `Published2.HyperbolicGluing.group`: the group that the face pairings generate.
* `Published2.HyperbolicGluing.cycleElement`, `Published2.HyperbolicGluing.IsEdgeCycle`: the
  products of the face pairings on a walk around an edge, and the condition on the tetrahedra around
  an edge.
* `Published2.HyperbolicGluing.IsProper`: the condition holds at all edges.
* `Published2.HyperbolicGluing.Glued`, `Published2.HyperbolicGluing.Space`: the glued space.
* `Published2.HyperbolicGluing.toOrbitSpace`: its map to the orbit space of the group.
-/

noncomputable section

namespace Published2.HyperbolicGluing

open Hyperbolic IdealTetrahedron
open EdgeDegree (Corner next)
open scoped MatrixGroups

universe u

variable {τ : Type u} (G : HyperbolicGluing τ)

/-- The group of isometries of hyperbolic 3-space that the face pairings generate.

See more: purcell-hyperbolic-knot-theory p.96 -/
def group : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :=
  Subgroup.closure (Set.range fun f => moebius (G.pairing f))

/-- The product of the inverses of the first `n` face pairings that are met on the walk around an
edge which starts at `x`. It carries the tetrahedron reached after `n` steps to its place in the
ring of tetrahedra that are laid around this edge, one after the other, from the first one on. The
product over the whole walk is the cycle transformation of the edge.

See more: standard textbooks -/
def cycleElement (x : Corner τ) : ℕ → (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
  | 0 => 1
  | n + 1 =>
    let y := ((next G.toTetrahedralGluing)^[n] x).1
    cycleElement x n * (moebius (G.pairing (y.1, y.2.2)))⁻¹

/-- The tetrahedra fit together around an edge: the walk around the edge that starts at `x` returns
for the first time after `m` steps, its cycle transformation is the identity, and the dihedral
angles that are met on it have the sum `2π`.

See more: standard textbooks -/
def IsEdgeCycle (x : Corner τ) (m : ℕ) : Prop :=
  let y (i : ℕ) : τ × Fin 4 × Fin 4 := ((next G.toTetrahedralGluing)^[i] x).1
  Function.minimalPeriod (next G.toTetrahedralGluing) x = m ∧ G.cycleElement x m = 1 ∧
    ∑ i ∈ Finset.range m, dihedralAngle (G.idealVertex (y i).1) (y i).2.1 (y i).2.2 = 2 * Real.pi

/-- The face pairings are proper: the tetrahedra fit together around every edge. Then each point of
the glued space has a neighbourhood isometric to a ball of hyperbolic 3-space.

See more: standard textbooks -/
def IsProper : Prop :=
  ∀ x : Corner τ, ∃ m, G.IsEdgeCycle x m

/-- The identification of the points of the tetrahedra: a point of a face of one of the ideal
tetrahedra is glued to its image under the face pairing.

See more: purcell-hyperbolic-knot-theory p.60 -/
def Glued (x y : Σ t, idealSimplex (G.idealVertex t)) : Prop :=
  ∃ a, x.2.1 ∈ face (G.idealVertex x.1) a ∧ (G.partner (x.1, a)).1 = y.1 ∧
    moebius (G.pairing (x.1, a)) x.2 = y.2

/-- The glued space: the quotient of the disjoint union of the ideal tetrahedra by the equivalence
relation that the identifications generate.

See more: purcell-hyperbolic-knot-theory p.60 -/
abbrev Space : Type u :=
  Quot G.Glued

/-- The projection of the tetrahedra onto the glued space. -/
def toSpace (x : Σ t, idealSimplex (G.idealVertex t)) : G.Space :=
  Quot.mk _ x

/-- The natural map from the glued space to the orbit space of the group that the face pairings
generate: a point of one of the tetrahedra goes to its orbit. Poincaré's polyhedron theorem says
that it is a homeomorphism if the face pairings are proper, the glued space is complete and the
tetrahedra form one polyhedron, held together by faces whose pairing is the identity.

See more: standard textbooks -/
def toOrbitSpace : G.Space → MulAction.orbitRel.Quotient G.group Hyperbolic.UpperHalfSpace :=
  Quot.lift (fun x => Quotient.mk _ x.2.1) fun x _ ⟨a, _, _, h⟩ =>
    (Quotient.sound (MulAction.orbitRel_apply.2
      ⟨⟨moebius (G.pairing (x.1, a)), Subgroup.subset_closure ⟨_, rfl⟩⟩, h⟩)).symm

end Published2.HyperbolicGluing
