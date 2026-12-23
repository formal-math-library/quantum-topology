/-
Normal surfaces made of flat discs.
-/
import Canon.NormalSurfaces.Counting

/-!
# Flat normal surfaces

A plane that passes through no vertex of a tetrahedron and meets it cuts it in a triangle or in a
square, a flat normal disc.  A normal surface in a space glued from tetrahedra is flat when all its
discs are.

## Main definitions

* `Published3.IsFlatNormalDisc P D`: the flat normal discs that separate the corners in `P` from the
  other ones.
* `Published3.IsFlatNormalSurface G S x`: the flat normal surfaces with the coordinates `x`.
-/

namespace Published3

open NormalSurface NormalSurfaces

/-- The subset `D` of the tetrahedron is a **flat normal disc** that separates the corners in `P`
from the other corners: it is the part of the tetrahedron in a plane that leaves the corners in `P`
on one side and the others on the other side.  It is a triangle when one corner is separated from
three, and a square when two are separated from two.

See more: standard textbooks
Convention: a plane is the set where an affine function vanishes, which is given by its values at the corners; flatness refers to the affine structure of the standard simplex; when all corners or none are in `P` the set is empty. -/
def IsFlatNormalDisc (P : Finset (Fin 4)) (D : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∃ c : Fin 4 → ℝ, (∀ i ∈ P, c i < 0) ∧ (∀ i ∉ P, 0 < c i) ∧ D = {y | affineValue c y = 0}

/-- The subset `S` of the glued space is a **flat normal surface** with the coordinates `x`: in
every tetrahedron `t` it is a union of pairwise disjoint flat normal discs, `x (t, k)` of them of
the type `k`.  The types `0` to `3` are the triangles at these corners, the types `4`, `5` and `6`
the squares that separate the corners `01`, `02` and `03` from the other two.

See more: standard textbooks
Convention: as in `NormalSurfaces.HasNormalCoordinates`, where the discs may be curved; faces of tetrahedra may be free. -/
def IsFlatNormalSurface {n : ℕ} (G : PartialGluing n) (S : Set G.space) (x : Fin n × Fin 7 → ℕ) :
    Prop :=
  ∀ t, ∃ D : (Σ k : Fin 7, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
    (∀ p, IsFlatNormalDisc (discSide p.1) (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
      {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} = ⋃ p, D p

end Published3
