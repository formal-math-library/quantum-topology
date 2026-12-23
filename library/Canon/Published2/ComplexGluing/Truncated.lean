/-
The gluing of truncated tetrahedra given by a simplicial complex with ideal vertices.
-/
import Canon.Published2.ComplexGluing.Basic
import Canon.Topology.Triangulation.Ideal

/-!
# The gluing of truncated tetrahedra given by a simplicial complex

In an ideal triangulation of a 3-manifold the tetrahedra are truncated at the ideal vertices.  When
the triangulation is a simplicial complex, it is given by its tetrahedra, with numbered vertices,
and by the set of the ideal vertices.

## Main definitions

* `Published2.ComplexGluing.truncatedGluing h I`: the gluing of the truncated tetrahedra.
-/

noncomputable section

namespace Published2.ComplexGluing

variable {V : Type*}

/-- The gluing of truncated tetrahedra given by a finite complex of dimension three without boundary
in which the vertices in `I` are ideal: the tetrahedra are truncated at their vertices in `I`.

See more: standard textbooks -/
def truncatedGluing {τ : Type} [Finite τ] {v : τ → Fin 4 ↪ V} (h : IsClosed v) (I : Set V) :
    TruncatedTetrahedralGluing where
  ι := τ
  finite := inferInstance
  toTetrahedralGluing := gluing h
  truncated t a := v t a ∈ I
  truncated_glue f a ha := by
    have : v (h f).choose.1 ((gluing h).vertexMap f a) = v f.1 a := by
      rw [gluing, Equiv.ofBijective_apply, if_neg ha]
      exact (apply_invFun (h f).choose_spec.1.2 ha).2
    rw [← this]
    rfl

end Published2.ComplexGluing
