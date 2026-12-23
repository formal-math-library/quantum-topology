/-
Periodic link diagrams and their quotient diagrams, in terms of codes.
-/
import Canon.Diagram.Basic

/-!
# Periodic link diagrams

A link diagram is periodic of period `p` if the rotation of order `p` about a point of the plane
that lies off the diagram carries it to itself.  Its image in the orbit space of the rotation,
which is again a plane, is the quotient diagram.

## Main definition

* `Published.LinkDiagram.PeriodicCover p D Q`: the diagram `D` is periodic of period `p`, and `Q` is
  its quotient diagram.
-/

namespace Published.LinkDiagram

open _root_.Diagram

/-- A *periodic diagram* `D` of period `p` with its *quotient diagram* `Q`: a rotation of order `p`,
whose centre lies off `D`, carries `D` to itself, and `Q` is the image of `D` in the orbit space.
So `D` covers `Q` cyclically: the rotation permutes the ends of strands at the crossings of `D` in
orbits of length `p`, and these orbits are the ends at the crossings of `Q`.

See more: politarczyk-equivariant-jones-polynomials p.6
See more: politarczyk-equivariant-jones-polynomials p.12
Convention: a diagram is given by its code, up to isotopy of the sphere and the places of its pieces, so the rotation is recorded by what it does to the ends of strands; it keeps overcrossings, and directions are not recorded. -/
structure PeriodicCover (p : ℕ) (D Q : PD) where
  /-- The period is positive. -/
  pos : 0 < p
  /-- Where the rotation takes the ends of strands at the crossings. -/
  turn : Equiv.Perm D.Dart
  /-- The image of an end in the quotient diagram. -/
  proj : D.Dart → Q.Dart
  /-- The rotation keeps the cyclic order of the ends at a crossing. -/
  turn_rot : ∀ d, turn (D.rot d) = D.rot (turn d)
  /-- The rotation takes arcs to arcs. -/
  turn_edge : ∀ d, turn (D.edge d) = D.edge (turn d)
  /-- Only the full turns leave an end where it is. -/
  turn_pow_eq_iff : ∀ k d, (turn ^ k) d = d ↔ p ∣ k
  /-- A connected piece that comes back to its place before a full turn surrounds the centre, and
  then it is carried to itself by the rotation. -/
  turn_mem_ball : ∀ k d, ¬ p ∣ k → ((turn ^ k) d).1 ∈ D.ball d.1 D.numCrossings →
    (turn d).1 ∈ D.ball d.1 D.numCrossings
  /-- The ends of the quotient diagram are the orbits of the rotation. -/
  proj_surjective : Function.Surjective proj
  /-- Two ends have one image if the rotation takes one to the other. -/
  proj_eq_iff : ∀ d d', proj d = proj d' ↔ ∃ k : ℕ, (turn ^ k) d = d'
  /-- The cyclic order of the ends at a crossing passes to the quotient. -/
  proj_rot : ∀ d, proj (D.rot d) = Q.rot (proj d)
  /-- The arcs pass to the quotient. -/
  proj_edge : ∀ d, proj (D.edge d) = Q.edge (proj d)
  /-- The overcrossings pass to the quotient. -/
  isOver_proj : ∀ d, Q.isOver (proj d) = D.isOver d
  /-- The number of components of `Q` without crossings that surround the centre. -/
  around : ℕ
  /-- They are some of the components without crossings. -/
  around_le : around ≤ Q.loops
  /-- A component of `Q` without crossings is the image of one component of `D` if it surrounds the
  centre, and of `p` components if it does not. -/
  loops_eq : D.loops = around + p * (Q.loops - around)

end Published.LinkDiagram
