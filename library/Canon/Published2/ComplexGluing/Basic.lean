/-
The gluing of tetrahedra given by a simplicial complex of dimension three.
-/
import Canon.Lemmas.Links2.ComplexGluing.Matching
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# The gluing of tetrahedra given by a simplicial complex

A simplicial complex of dimension three without boundary is made of tetrahedra that are glued along
their common faces, each face belonging to two of them.  With the vertices of every tetrahedron
numbered from `0` to `3` the complex thus becomes a gluing of tetrahedra: a pairing of the faces
with a bijection of the vertices for each pair.

The complex is given by its tetrahedra, a family of injective maps `v t : Fin 4 ↪ V`, where `v t a`
is the vertex number `a` of the tetrahedron `t`.  Its face opposite to this vertex is `(t, a)`.

## Main definitions

* `Published2.ComplexGluing.IsClosed v`: every face belongs to exactly two tetrahedra.
* `Published2.ComplexGluing.gluing h`: the gluing of tetrahedra given by the complex.
-/

noncomputable section

namespace Published2.ComplexGluing

variable {V : Type*}

/-- The tetrahedra make up a complex without boundary: for every face `f` of one of them there is
exactly one other face `f'` with the same three vertices.

See more: standard textbooks
Convention: different tetrahedra may have the same four vertices. -/
def IsClosed {τ : Type*} (v : τ → Fin 4 ↪ V) : Prop :=
  ∀ f : τ × Fin 4, ∃! f' : τ × Fin 4,
    f' ≠ f ∧ ({f'.2}ᶜ : Finset (Fin 4)).map (v f'.1) = ({f.2}ᶜ : Finset (Fin 4)).map (v f.1)

/-- The gluing of tetrahedra given by a complex of dimension three without boundary: every face is
glued to the other face with the same vertices, each vertex to itself.  In numbers, the vertex with
the number `a` in the one tetrahedron goes to its number in the other, and the vertex opposite to
the face goes to the vertex opposite to the other face.

See more: standard textbooks -/
def gluing {τ : Type*} {v : τ → Fin 4 ↪ V} (h : IsClosed v) : TetrahedralGluing τ where
  partner f := (h f).choose
  vertexMap f := Equiv.ofBijective
    (fun a => if a = f.2 then (h f).choose.2 else Function.invFun (v (h f).choose.1) (v f.1 a))
    (bijective_matching (h f).choose_spec.1.2)
  partner_partner f := (h _).unique (h _).choose_spec.1
    ⟨(h f).choose_spec.1.1.symm, (h f).choose_spec.1.2.symm⟩
  partner_ne f := (h f).choose_spec.1.1
  vertexMap_self f := if_pos rfl
  vertexMap_partner f := by
    have hf : (h (h f).choose).choose = f := (h _).unique (h _).choose_spec.1
      ⟨(h f).choose_spec.1.1.symm, (h f).choose_spec.1.2.symm⟩
    refine eq_inv_of_mul_eq_one_left (Equiv.ext fun a => ?_)
    simp only [Equiv.Perm.mul_apply, Equiv.ofBijective_apply, hf]
    exact matching_matching (h f).choose_spec.1.2 a

end Published2.ComplexGluing
