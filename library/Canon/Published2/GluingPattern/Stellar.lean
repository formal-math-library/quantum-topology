/-
The parts of a triangulation that the 2-3 move, the 1-4 move and the stellar face move exchange.
-/
import Canon.Published2.GluingPattern.Basic

/-!
# The bipyramid and its subdivisions

Two tetrahedra with a common face form a bipyramid over a triangle.  The 2-3 move replaces them by
three tetrahedra around the edge that joins the two apexes.  The stellar move on the common face
puts a new vertex into it, which divides each of the two tetrahedra into three.  The 1-4 move puts a
new vertex into a single tetrahedron, which is divided into four.

The patterns that replace each other have the same boundary triangles, with the same labels of the
vertices.

## Main definitions

* `Published2.GluingPattern.twoBipyramid`: two tetrahedra with a common face.
* `Published2.GluingPattern.threeBipyramid`: three tetrahedra around a common edge.
* `Published2.GluingPattern.faceStar`: the six tetrahedra around a point of a face.
* `Published2.GluingPattern.tetrahedron`: a single tetrahedron.
* `Published2.GluingPattern.coneTetrahedra`: the four tetrahedra around a point of a tetrahedron.
-/

namespace Published2.GluingPattern

/-- The *bipyramid of two tetrahedra*: the tetrahedra `0` and `1`, glued along their faces opposite
to the vertex `3`, with the same labels.  The common vertices `0, 1, 2` are the equator and the
vertices `3` are the two poles.  The boundary triangle `(i, k)` has the vertices of the tetrahedron
`i` other than the vertex `k` of the equator; the pole has the label `k` in it and the others keep
theirs.

This is what the 2-3 move removes.

See more: rst-traversing-three-manifold p.7 -/
def twoBipyramid : GluingPattern (Fin 2) (Fin 2 × Fin 3) where
  partner
    | .inl (i, k) => if h : (k : ℕ) < 3 then .inr (i, ⟨k, h⟩) else .inl (i.rev, 3)
    | .inr (i, k) => .inl (i, k.castSucc)
  vertexMap
    | .inl (_, k) => Equiv.swap k 3
    | .inr (_, k) => Equiv.swap k.castSucc 3
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_apex := by decide
  vertexMap_partner := by decide

/-- The *bipyramid of three tetrahedra*: the tetrahedra `0`, `1`, `2` have an edge in common, which
joins the two poles, and each of them has two vertices of the equator.  In the tetrahedron `k` the
label `3` is the pole `0`, the label `k` is the pole `1`, and the two other labels are the vertices
of the equator with these labels.  The face `l` of the tetrahedron `k` is glued to the face `k` of
the tetrahedron `l`, by the exchange of `k` and `l`.  The boundary triangles are those of
`twoBipyramid`, with the same labels.

This is what the 2-3 move puts in.

See more: rst-traversing-three-manifold p.7 -/
def threeBipyramid : GluingPattern (Fin 3) (Fin 2 × Fin 3) where
  partner
    | .inl (k, l) => if h : (l : ℕ) < 3 then
        if (l : ℕ) = k then .inr (0, k) else .inl (⟨l, h⟩, k.castSucc) else .inr (1, k)
    | .inr (i, k) => .inl (k, if i = 0 then k.castSucc else 3)
  vertexMap
    | .inl (k, l) => if l = 3 then 1 else if (l : ℕ) = k then Equiv.swap l 3 else
        Equiv.swap k.castSucc l
    | .inr (i, k) => if i = 0 then Equiv.swap k.castSucc 3 else 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_apex := by decide
  vertexMap_partner := by decide

/-- The *star of a point in a face*: the bipyramid after the stellar move on the common face of its
two tetrahedra.  A new vertex divides this face into three triangles and each tetrahedron into
three.  The tetrahedron `(i, k)` is the part of the tetrahedron `i` of `twoBipyramid` opposite to
the vertex `k` of the equator: the new vertex has the label `k` in it and the others keep theirs.
The boundary triangles are those of `twoBipyramid`, with the same labels.

See more: rst-traversing-three-manifold p.13 -/
def faceStar : GluingPattern (Fin 2 × Fin 3) (Fin 2 × Fin 3) where
  partner
    | .inl ((i, k), l) => if h : (l : ℕ) < 3 then
        if (l : ℕ) = k then .inr (i, k) else .inl ((i, ⟨l, h⟩), k.castSucc)
        else .inl ((i.rev, k), 3)
    | .inr (i, k) => .inl ((i, k), k.castSucc)
  vertexMap
    | .inl ((_, k), l) => if l = 3 then 1 else if (l : ℕ) = k then Equiv.swap l 3 else
        Equiv.swap k.castSucc l
    | .inr (_, k) => Equiv.swap k.castSucc 3
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_apex := by decide
  vertexMap_partner := by decide

/-- A *single tetrahedron* with its four faces on the boundary.  The boundary triangle `k` has the
vertices of the tetrahedron other than `k`; the vertex `3` has the label `k` in it and the others
keep theirs.

This is what the 1-4 move removes.

See more: rst-traversing-three-manifold p.7 -/
def tetrahedron : GluingPattern Unit (Fin 4) where
  partner
    | .inl (_, k) => .inr k
    | .inr k => .inl ((), k)
  vertexMap
    | .inl (_, k) => Equiv.swap k 3
    | .inr k => Equiv.swap k 3
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_apex := by decide
  vertexMap_partner := by decide

/-- The *four tetrahedra around a point of a tetrahedron*: the cones from a new vertex inside it
over its four faces.  The tetrahedron `k` is the cone over the face opposite to the vertex `k`: the
new vertex has the label `k` in it and the others keep theirs.  The boundary triangles are those of
`tetrahedron`, with the same labels.

This is what the 1-4 move puts in.

See more: rst-traversing-three-manifold p.13 -/
def coneTetrahedra : GluingPattern (Fin 4) (Fin 4) where
  partner
    | .inl (k, l) => if l = k then .inr k else .inl (l, k)
    | .inr k => .inl (k, k)
  vertexMap
    | .inl (k, l) => if l = k then Equiv.swap k 3 else Equiv.swap k l
    | .inr k => Equiv.swap k 3
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_apex := by decide
  vertexMap_partner := by decide

end Published2.GluingPattern
