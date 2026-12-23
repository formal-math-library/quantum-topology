import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Grid.Diagram
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# A triangulation of the exterior of a link given by a grid diagram

A grid diagram with `n` columns and `n` rows puts its link into the join of two circles, whose
points are the columns and the rows: each `O` and each `X` becomes the segment of the join from its
column to its row. When both circles are divided into `n` edges, the join is a triangulation of the
3-sphere with `n²` tetrahedra, which contains the link in its 1-skeleton (Dynnikov). For the
exterior the edges of the circles are halved, which gives `4 n²` tetrahedra. The exterior of the
link is then triangulated by the simplices of the second barycentric subdivision that do not meet
the link.

* `Published5.simplicialExterior K L`: the exterior of a subcomplex `L` of a simplicial complex `K`.
* `Published5.gridSphere n`: the join of two circles with `n` edges.
* `Published5.gridLink G`: the link of the grid diagram `G`, a subcomplex of `gridSphere n`.
* `Published5.gridExterior G`: the exterior of the link.
-/

namespace Published5

open DefectTQFT

/-- The **exterior** of the subcomplex `L` of the simplicial complex `K`: the simplices of the
second barycentric subdivision of `K` that do not meet `L`. What is left out is the regular
neighbourhood of `L` that consists of the open simplices whose closure meets `L`.

Convention: `K` and `L` may be any complexes; the source takes a triangulated 3-sphere and a knot or link in its 1-skeleton.

See more: hass-lagarias-pippenger-complexity p.9 -/
def simplicialExterior {V : Type*} (K L : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (Finset (Finset V)) where
  faces := {c | c ∈ (barycentricSubdivision (barycentricSubdivision K)).faces ∧
    ∀ d ∈ c, d ∉ (barycentricSubdivision L).faces}
  isRelLowerSet_faces := fun _ hc =>
    ⟨((barycentricSubdivision _).isRelLowerSet_faces hc.1).1, fun _ hdc hd =>
      ⟨((barycentricSubdivision _).isRelLowerSet_faces hc.1).2 hdc hd,
        fun e he => hc.2 e (hdc he)⟩⟩

/-- **Dynnikov's triangulation** of the 3-sphere: the join of two circles with `n` edges each. Its
vertices are the columns `inl i` and the rows `inr j` of the grid, its tetrahedra the sets
`{inl i, inl (i + 1), inr j, inr (j + 1)}`, the numbers being taken modulo `n`.

Convention: `n` is at least `3`, since two edges do not make a circle that is a simplicial complex; for smaller `n` the value is a simplex or empty.

See more: lackenby-polynomial-reidemeister p.30 -/
def gridSphere (n : ℕ) : PreAbstractSimplicialComplex (Fin n ⊕ Fin n) where
  faces := {s | s.Nonempty ∧ ∃ i j : Fin n,
    s ⊆ {.inl i, .inl (finRotate n i), .inr j, .inr (finRotate n j)}}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ h => h.imp fun _ h => hts.trans h⟩⟩

/-- The **link of a grid diagram** in Dynnikov's triangulation: it has an edge from the column `i`
to the row `j` for each square `(i, j)` that is decorated with an `O` or an `X`. The columns are the
points in which the link meets one of the two circles, the rows those on the other.

See more: lackenby-polynomial-reidemeister p.30 -/
def gridLink {n : ℕ} (G : Grid.Diagram n) : PreAbstractSimplicialComplex (Fin n ⊕ Fin n) where
  faces := {s | s.Nonempty ∧ ∃ i j : Fin n, (j = G.O i ∨ j = G.X i) ∧ s ⊆ {.inl i, .inr j}}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ h => h.imp fun _ h => ⟨h.1, hts.trans h.2⟩⟩⟩

/-- The triangulated **exterior of the link of a grid diagram**. Every edge of the two circles is
halved, so the column or row `i` gets the number `2 i` and the join has `4 n²` tetrahedra. The
exterior consists of the simplices of the second barycentric subdivision of this join that do not
meet the link.

Convention: the neighbourhood of the link is removed by leaving out simplices of the second subdivision, not by truncating the tetrahedra; for the empty diagram, `n = 0`, the exterior is empty.

See more: hass-lagarias-pippenger-complexity p.9
See more: lackenby-polynomial-reidemeister p.30 -/
def gridExterior {n : ℕ} (G : Grid.Diagram n) :
    PreAbstractSimplicialComplex (Finset (Finset (Fin (2 * n) ⊕ Fin (2 * n)))) :=
  simplicialExterior (gridSphere (2 * n))
    ((gridLink G).map (Sum.map (fun i => ⟨2 * i, by omega⟩) fun j => ⟨2 * j, by omega⟩))

end Published5
