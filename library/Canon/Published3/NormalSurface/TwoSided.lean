/-
Two-sided normal surfaces in terms of their coordinates.
-/
import Canon.Published3.NormalSurface.PieceCoordinates

/-!
# Transverse orientations of normal surfaces

A normal surface, or an almost normal surface with an octagon, is glued from its pieces along normal
arcs.  A transverse orientation picks one side of each piece so that neighbouring pieces agree.

## Main definitions

* `Published3.NormalSurface.IsTwoSided g x`: the surface with the coordinates `x` has a transverse
  orientation.
-/

namespace Published3.NormalSurface

variable {τ : Type*}

/-- The pieces of the tetrahedron `t` with a normal arc that cuts off the corner `b` of the face
opposite to `a`, in the order of their arcs from that corner.  A piece is named by its tetrahedron,
its type and its number among the parallel pieces of this type, counted from their first side. -/
def arcPieces (x : τ × Fin 10 → ℕ) (t : τ) (a b : Fin 4) : List (τ × Fin 10 × ℕ) :=
  (List.finRange 10).flatMap fun k =>
    let pieces := (List.range (x (t, k))).map fun i => (t, k, i)
    if k ∈ arcTypes a b then if b ∈ pieceSide k then pieces else pieces.reverse else []

/-- The normal or almost normal surface with the coordinates `x` is **two-sided**: it has a
transverse orientation.  This points to one side of each piece, and where two pieces meet along a
normal arc in a face it points to the same side of the arc.  A side of a piece is given by the
vertices of the tetrahedron on it.

See more: hass-lagarias-pippenger-complexity p.27
Convention: for coordinates that solve the matching equations, with no two types of squares or octagons in one tetrahedron; the arcs that cut off a corner of a face are glued in their order from it; the source has no octagons. -/
def IsTwoSided (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) : Prop :=
  ∃ side : τ × Fin 10 × ℕ → Finset (Fin 4),
    (∀ D, side D = pieceSide D.2.1 ∨ side D = (pieceSide D.2.1)ᶜ) ∧
      ∀ t a b, b ≠ a → ∀ p ∈ List.zip (arcPieces x t a b)
        (arcPieces x (g.partner (t, a)).1 (g.partner (t, a)).2 (g.vertexMap (t, a) b)),
          b ∈ side p.1 ↔ g.vertexMap (t, a) b ∈ side p.2

end Published3.NormalSurface
