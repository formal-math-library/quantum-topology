/-
Normal arcs in the faces of a gluing of polyhedra.
-/
import Canon.Published3.PolyhedralGluing.Basic

/-!
# Normal arcs

A normal arc in a triangle joins two different sides, and so cuts off a corner. Disjoint normal arcs
are known up to isotopy from the numbers of arcs that cut off the three corners.

## Main definitions

* `Published3.PolyhedralGluing.cornerArc G w`: the normal arcs with the numbers `w` at the corners.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-- The number of crossings of normal arcs with the side `d` of a face, when `w d` arcs cut off the
corner at which `d` starts and `w (G.next d)` arcs the corner at which it ends. -/
def sideCount (w : D → ℕ) (d : D) : ℕ :=
  w d + w (G.next d)

/-- The system of disjoint **normal arcs** in the faces with given numbers of arcs at the corners:
`w d` arcs cut off the corner at which the side `d` starts.

The function sends one end of an arc to its other end. The first `w d` crossings of the side `d` are
joined with the last ones of the side before `d`, and its other crossings with the first ones of the
side after `d`, each time so that the crossings nearest to the corner belong to one arc.

See more: lackenby-algorithms-3-manifold-theory p.11
See more: lackenby-algorithms-3-manifold-theory p.13
See more: lackenby-algorithms-3-manifold-theory p.21
Convention: the faces of the source are triangles; in a face with more sides these are the arcs that cut off a corner. -/
def cornerArc (w : D → ℕ) (p : Crossing (G.sideCount w)) : Crossing (G.sideCount w) :=
  if h : p.2.1 < w p.1 then
    ⟨G.next.symm p.1, ⟨w (G.next.symm p.1) + (w p.1 - 1 - p.2.1), by
      simp only [sideCount, Equiv.apply_symm_apply]
      omega⟩⟩
  else
    ⟨G.next p.1, ⟨w p.1 + w (G.next p.1) - 1 - p.2.1, by
      have := p.2.2
      simp only [sideCount] at this ⊢
      omega⟩⟩

end Published3.PolyhedralGluing
