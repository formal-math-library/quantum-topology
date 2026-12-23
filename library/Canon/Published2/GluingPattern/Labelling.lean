/-
Gluing patterns given by labels of the vertices.
-/
import Canon.Published2.GluingPattern.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Gluing patterns given by labels

In a simplicial complex a simplex is known by its vertices. So a part of a triangulation that is a
simplicial complex can be given by tetrahedra with labelled vertices: two faces with the same labels
are glued, in the only way that keeps the labels.

## Main definitions

* `Published2.GluingPattern.IsLabelling P v w`: the labels `v` of the vertices of the tetrahedra and
  `w` of the vertices of the boundary triangles give the gluing pattern `P`.
-/

namespace Published2.GluingPattern

variable {τ β V : Type*}

/-- The labels of the three vertices of a triangle of a gluing pattern, with `none` in the place of
the opposite vertex. -/
def triangleLabel (v : τ → Fin 4 → V) (w : β → Fin 3 → V) : (τ × Fin 4) ⊕ β → Fin 4 → Option V :=
  Sum.elim (fun f => Function.update (some ∘ v f.1) f.2 none) fun b => Fin.snoc (some ∘ w b) none

/-- A *labelling* of a gluing pattern. The vertices of the tetrahedra have the labels `v` and those
of the boundary triangles have the labels `w`, and the tetrahedra form a simplicial complex whose
vertices are the labels. This means that a tetrahedron and a triangle are known by the labels of
their vertices: different tetrahedra have different sets of labels, and a bijection between the
vertices of two different triangles keeps the labels exactly when the triangles are glued by it. The
boundary triangles are those that belong to only one tetrahedron.

See more: standard textbooks
Convention: vertices with the same label need not be joined by glued triangles, so tetrahedra may meet in a vertex or an edge only. -/
structure IsLabelling (P : GluingPattern τ β) (v : τ → Fin 4 → V) (w : β → Fin 3 → V) : Prop where
  /-- Tetrahedra with the same set of labels are equal. -/
  range_injective : Function.Injective fun t => Set.range (v t)
  /-- A bijection of the vertices of two triangles keeps the labels exactly when it glues them, or
  when it is the identity of one triangle. -/
  triangleLabel_comp_iff : ∀ f g (σ : Equiv.Perm (Fin 4)),
    triangleLabel v w g ∘ σ = triangleLabel v w f ↔
      g = f ∧ σ = 1 ∨ g = P.partner f ∧ σ = P.vertexMap f
  /-- A boundary triangle is glued to a face of a tetrahedron. -/
  exists_partner : ∀ b, ∃ f, P.partner (.inr b) = .inl f

end Published2.GluingPattern
