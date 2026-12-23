/-
Transverse orientations of normal surfaces given by their normal coordinates.
-/
import Canon.NormalSurfaces.Counting

/-!
# Transverse orientations of normal surfaces

A normal disc of a tetrahedron has two sides, and the corners of the tetrahedron on these sides are
a set of corners and its complement. A transverse orientation of a normal surface turns each of its
discs to one side, so that discs with a common arc in a face are turned to the same side of the arc.

## Main definitions

* `Published3.NormalSurface.arcDiscs x t a c`: the discs of the surface with an arc around a corner
  of a face.
* `Published3.NormalSurface.IsTransverseOrientation G x s`: the sides `s` of the discs form a
  transverse orientation.
-/

namespace Published3.NormalSurface

open NormalSurfaces

variable {n : ℕ}

/-- The discs of a normal surface with the coordinates `x` that have an arc around the corner `c` in
the face opposite to the corner `a` of the tetrahedron `t`, in order from the corner: the triangles
at `c` and then the quadrilaterals that separate `a` and `c` from the other two corners. Parallel
triangles are numbered from their corner and parallel quadrilaterals from the side of the corner
`0`. -/
def arcDiscs (x : Fin n × Fin 7 → ℕ) (t : Fin n) (a c : Fin 4) : List (Σ k, Fin (x (t, k))) :=
  (List.finRange 7).flatMap fun k =>
    let discs := (List.finRange (x (t, k))).map (Sigma.mk k)
    if k.val = c.val then discs
    else if 4 ≤ k.val ∧ (a ∈ discSide k ↔ c ∈ discSide k) then
      if c ∈ discSide k then discs else discs.reverse
    else []

/-- The sides `s` of its discs form a **transverse orientation** of the normal surface with the
normal coordinates `x`. The surface is turned to the side of a disc `D` of the tetrahedron `t` that
has the corners in `s t D`, and the discs with a common arc in a face are turned to the same side of
the arc: both or none of them to the side of the corner that the arc cuts off.

See more: lackenby-certification-knottedness p.79
Convention: a side of a disc is given by the corners of the tetrahedron on that side; the discs of one type are parallel, and their arcs around a corner of a face meet in the order of their distances from the corner, equally many on the two sides of the face; faces may be free. -/
def IsTransverseOrientation (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ)
    (s : ∀ t, (Σ k, Fin (x (t, k))) → Finset (Fin 4)) : Prop :=
  (∀ t D, s t D = discSide D.1 ∨ s t D = (discSide D.1)ᶜ) ∧
    ∀ t a u σ, G.pairing (t, a) = some (u, σ) → ∀ c, c ≠ a →
      List.Forall₂ (fun D E => c ∈ s t D ↔ σ c ∈ s u.1 E) (arcDiscs x t a c)
        (arcDiscs x u.1 u.2 (σ c))

end Published3.NormalSurface
