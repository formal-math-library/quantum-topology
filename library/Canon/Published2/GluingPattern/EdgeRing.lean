/-
The tetrahedra around an edge of a triangulation, before and after the stellar move on this edge.
-/
import Canon.Published2.GluingPattern.Basic

/-!
# The star of an edge

The tetrahedra of a triangulation around an edge are glued to each other in a cycle.  The stellar
move on the edge puts a new vertex on it, which cuts each of these tetrahedra into two.

The two patterns have the same boundary triangles, with the same labels of the vertices.

## Main definitions

* `Published2.GluingPattern.ring`: tetrahedra glued in a cycle around a common edge.
* `Published2.GluingPattern.edgeStar`: the same after the stellar move on this edge.
-/

namespace Published2.GluingPattern

variable (n : ℕ) [NeZero n]

/-- The *ring of `n` tetrahedra* around a common edge.  The tetrahedra are numbered modulo `n`, and
the common edge has the ends `0` and `1` in each of them.  The face of each tetrahedron with the
vertices `0, 1, 3` is glued to the face of the next tetrahedron with the vertices `0, 1, 2`.

The boundary triangle `(j, a)` is the face of the tetrahedron `j` opposite to the end `a` of the
common edge; the vertex `3` has the label `a` in it and the others keep theirs.

See more: neumann-extended-bloch-group p.18
See more: rst-traversing-three-manifold p.13
Convention: in a simplicial complex `n` is at least `3`; here it may also be `2`, when two tetrahedra have two faces in common, or `1`, when two faces of one tetrahedron are glued to each other. -/
def ring : GluingPattern (Fin n) (Fin n × Fin 2) where
  partner
    | .inl (j, 0) => .inr (j, 0)
    | .inl (j, 1) => .inr (j, 1)
    | .inl (j, 2) => .inl (j + 1, 3)
    | .inl (j, 3) => .inl (j - 1, 2)
    | .inr (j, a) => .inl (j, a.castAdd 2)
  vertexMap
    | .inl (_, l) => if l < 2 then Equiv.swap l 3 else Equiv.swap 2 3
    | .inr (_, a) => Equiv.swap (a.castAdd 2) 3
  partner_partner := by
    rintro (⟨j, l⟩ | ⟨j, a⟩)
    · fin_cases l <;> simp
    · fin_cases a <;> simp
  partner_ne := by
    rintro (⟨j, l⟩ | ⟨j, a⟩)
    · fin_cases l <;> simp
    · fin_cases a <;> simp
  vertexMap_apex := by
    rintro (⟨j, l⟩ | ⟨j, a⟩)
    · fin_cases l <;> rfl
    · fin_cases a <;> rfl
  vertexMap_partner := by
    rintro (⟨j, l⟩ | ⟨j, a⟩)
    · fin_cases l <;> simp
    · fin_cases a <;> simp

/-- The *star of a point of an edge*: the ring of `n` tetrahedra after the stellar move on their
common edge.  A new vertex is put on this edge, and each tetrahedron is cut into two by the triangle
that the new vertex forms with the opposite edge.

The tetrahedron `(j, a)` is the part of the tetrahedron `j` of `ring n` without the end `a` of the
old edge: the new vertex has the label `a` in it and the others keep theirs.  The boundary triangles
are those of `ring n`, with the same labels.

See more: rst-traversing-three-manifold p.13
Convention: the source makes the move for `n` at least `2`; here `n` may also be `1`. -/
def edgeStar : GluingPattern (Fin n × Fin 2) (Fin n × Fin 2) where
  partner
    | .inl ((j, a), 2) => .inl ((j + 1, a), 3)
    | .inl ((j, a), 3) => .inl ((j - 1, a), 2)
    | .inl ((j, a), l) => if l = a.castAdd 2 then .inr (j, a) else
        .inl ((j, a.rev), a.castAdd 2)
    | .inr (j, a) => .inl ((j, a), a.castAdd 2)
  vertexMap
    | .inl ((_, a), l) => if 2 ≤ l then Equiv.swap 2 3 else
        if l = a.castAdd 2 then Equiv.swap l 3 else Equiv.swap 0 1
    | .inr (_, a) => Equiv.swap (a.castAdd 2) 3
  partner_partner := by
    rintro (⟨⟨j, a⟩, l⟩ | ⟨j, a⟩)
    · fin_cases a <;> fin_cases l <;> simp
    · fin_cases a <;> simp
  partner_ne := by
    rintro (⟨⟨j, a⟩, l⟩ | ⟨j, a⟩)
    · fin_cases a <;> fin_cases l <;> simp
    · fin_cases a <;> simp
  vertexMap_apex := by
    rintro (⟨⟨j, a⟩, l⟩ | ⟨j, a⟩)
    · fin_cases a <;> fin_cases l <;> rfl
    · fin_cases a <;> rfl
  vertexMap_partner := by
    rintro (⟨⟨j, a⟩, l⟩ | ⟨j, a⟩)
    · fin_cases a <;> fin_cases l <;> simp
    · fin_cases a <;> simp

end Published2.GluingPattern
