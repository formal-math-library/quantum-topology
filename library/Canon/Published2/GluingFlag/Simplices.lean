/-
The cells of the flags of a gluing of tetrahedra are its simplices.
-/
import Canon.Lemmas.Links2.GluingFlag.Simplices

/-!
# Simplices of a gluing as cells of flags

The vertices, edges, triangles and tetrahedra of a gluing of tetrahedra correspond to the orbits of
the flags under three of the four involutions.

## Main definitions

* `Published2.GluingFlag.vertexEquiv`, `edgeEquiv`, `faceEquiv`, `tetrahedronEquiv`: the bijections
  from the cells of dimension `0`, `1`, `2`, `3` to the simplices.
-/

noncomputable section

namespace Published2.GluingFlag

universe u

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- The bijection from the cells of dimension zero of the flags of a gluing of tetrahedra to the
vertices of the glued space.  It takes the cell of a flag to the vertex of the flag.

See more: standard textbooks -/
def vertexEquiv : Cell g {0}ᶜ ≃ g.idealVertices :=
  Cell.equiv (fun F => ⟨g.vertex F.1 (F.2 0), (F.1, F.2 0), rfl⟩)
    (fun ⟨_, ⟨t, a⟩, h⟩ => ⟨(t, Equiv.swap 0 a),
      Subtype.ext ((congrArg (g.vertex t) (Equiv.swap_apply_left 0 a)).trans h)⟩)
    (Subtype.ext_iff.trans vertex_eq_iff)

/-- The bijection from the cells of dimension one of the flags of a gluing of tetrahedra to the
edges of the gluing.  It takes the cell of a flag to the edge of the flag.

See more: standard textbooks -/
def edgeEquiv : Cell g {1}ᶜ ≃ g.Edge :=
  Cell.equiv (fun F => g.edge F.1 (F.2 0) (F.2 1) (F.2.injective.ne (by decide)))
    (Quot.ind fun ⟨t, e, he⟩ => by
      induction e with | _ a b
      obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b := by
        revert a b
        decide
      exact ⟨(t, σ), rfl⟩)
    edge_eq_iff

/-- The bijection from the cells of dimension two of the flags of a gluing of tetrahedra to the
triangles of the gluing.  It takes the cell of a flag to the triangle of the flag.

See more: standard textbooks -/
def faceEquiv : Cell g {2}ᶜ ≃ g.Face :=
  Cell.equiv (fun F => Quot.mk _ (F.1, F.2 3))
    (Quot.ind fun ⟨t, a⟩ => ⟨(t, Equiv.swap 3 a),
      congrArg (fun a => Quot.mk _ (t, a)) (Equiv.swap_apply_left 3 a)⟩)
    face_eq_iff

/-- The bijection from the cells of dimension three of the flags of a gluing of tetrahedra to the
tetrahedra.  It takes the cell of a flag to the tetrahedron of the flag.

See more: standard textbooks -/
def tetrahedronEquiv : Cell g {3}ᶜ ≃ τ :=
  Cell.equiv Prod.fst (fun t => ⟨(t, 1), rfl⟩) tetrahedron_eq_iff

end Published2.GluingFlag
