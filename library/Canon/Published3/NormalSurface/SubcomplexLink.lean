/-
The normal coordinates of the boundary of a small neighbourhood of a subcomplex.
-/
import Canon.NormalSurfaces.Counting

/-!
# Links of subcomplexes

The boundary of a small neighbourhood of a subcomplex `K` of a triangulation is a normal surface
when corners of a tetrahedron that are joined by edges in `K` span a simplex in `K`.  For a single
vertex it is the vertex link.

## Main definition

* `Published3.NormalSurface.subcomplexLinkCoordinates g K`: its normal coordinates.
-/

namespace Published3.NormalSurface

variable {τ : Type*} (g : TetrahedralGluing τ) (K : Set g.space)

/-- The corners of the tetrahedron `t` that are joined to its corner `a` by edges of `t` in `K`,
itself included when it lies in `K`. -/
noncomputable def joinedCorners (t : τ) (a : Fin 4) : Finset (Fin 4) :=
  open scoped Classical in {b | Relation.TransGen (fun i j => g.simplexSet t {i, j} ⊆ K) a b}

/-- The normal coordinates of the link of a subcomplex `K` of a triangulation, that is, of the
normal surface that bounds a small neighbourhood of `K`.  In each tetrahedron the edges in `K` join
the corners in `K` in groups, and for every group, unless it is the set of all corners, there is one
normal disc that separates it from the other corners.

See more: standard textbooks
Convention: `K` is a union of simplices, among them the simplex spanned by each group of corners; the ten coordinates of `TetrahedralGluing.HasPieceCoordinates`, those of octagons `0`. -/
noncomputable def subcomplexLinkCoordinates : τ × Fin 10 → ℕ := fun p =>
  Fin.append (fun k : Fin 7 => ((Finset.univ.image (joinedCorners g K p.1)).filter fun P =>
    P = NormalSurfaces.discSide k ∨ P = (NormalSurfaces.discSide k)ᶜ).card) (0 : Fin 3 → ℕ) p.2

end Published3.NormalSurface
