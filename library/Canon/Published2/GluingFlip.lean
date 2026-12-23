/-
Bistellar flips of gluings of tetrahedra.
-/
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Bistellar flips

A bistellar flip, or Pachner move, of a triangulated 3-manifold takes out tetrahedra that are glued
to each other like some of the facets of a 4-simplex, and puts tetrahedra in their place that are
glued to each other like the other facets.

The 4-simplex has the vertices `0, …, 4`, and its facet `i` is the one opposite to the vertex `i`.
The facets `i` and `j` have a face in common.  It is opposite to `j` in the first one and to `i` in
the second one.

## Main definitions

* `Published2.GluingFlip.Patch g F`: tetrahedra of the gluing `g` that are glued to each other like
  the facets in `F` of the 4-simplex.
* `Published2.GluingFlip.IsFlip p q`: the flip that replaces the patch `p` by the patch `q`.
-/

namespace Published2.GluingFlip

open Equiv

universe u v

/-- A *patch* of the gluing `g`: different tetrahedra of `g`, one for each facet in `F` of the
4-simplex, which are glued to each other like these facets.

See more: neumann-extended-bloch-group p.31
Convention: the other faces of these tetrahedra may be glued to each other as well. -/
structure Patch {τ : Type u} (g : TetrahedralGluing τ) (F : Finset (Fin 5)) where
  /-- The tetrahedron that stands for a facet. -/
  tetrahedron : F ↪ τ
  /-- The vertex of the 4-simplex for which a vertex of such a tetrahedron stands. -/
  name (i : F) : Fin 4 ≃ {v : Fin 5 // v ≠ i}
  /-- Two of the tetrahedra are glued along their common face.  The vertices keep their names,
  except that the two vertices opposite to the face correspond to each other. -/
  glued (i j : F) (a : Fin 4) : (name i a : Fin 5) = j →
    (g.partner (tetrahedron i, a)).1 = tetrahedron j ∧
      ∀ c, (name j (g.vertexMap (tetrahedron i, a) c) : Fin 5) = swap (i : Fin 5) j (name i c)

variable {τ : Type u} {σ : Type v} {F G : Finset (Fin 5)} {g : TetrahedralGluing τ}
  {L : TetrahedralGluing σ}

/-- The face `y` takes the place of the face `x` when the patch `p` is replaced by the patch `q`,
while `e` and `π` carry the other old tetrahedra and their vertices to the other new ones.  The
bijection `φ` of the vertices carries `x` to `y`.  Either `x` is a face of a kept tetrahedron and is
carried along, or it is the common face of an old facet `i` and a new facet `j`, and now belongs
to `j`. -/
def TakesPlace (p : Patch g F) (q : Patch L G)
    (e : {t // t ∉ Set.range p.tetrahedron} ≃ {s // s ∉ Set.range q.tetrahedron})
    (π : {t // t ∉ Set.range p.tetrahedron} → Perm (Fin 4)) (x : τ × Fin 4) (y : σ × Fin 4)
    (φ : Perm (Fin 4)) : Prop :=
  y.2 = φ x.2 ∧
    ((∃ h : x.1 ∉ Set.range p.tetrahedron, y.1 = e ⟨x.1, h⟩ ∧ φ = π ⟨x.1, h⟩) ∨
      ∃ i j, x.1 = p.tetrahedron i ∧ y.1 = q.tetrahedron j ∧ (p.name i x.2 : Fin 5) = j ∧
        ∀ c, (q.name j (φ c) : Fin 5) = swap (i : Fin 5) j (p.name i c))

/-- The gluing `L` arises from the gluing `g` by the *bistellar flip*, or *Pachner move*, that
replaces the patch `p` by the patch `q`.  The two patches stand for complementary facets of the
4-simplex, and there is at least one facet in each.  Everything else is kept: the other tetrahedra,
and the gluing of all faces that do not lie between two tetrahedra of one patch.

See more: neumann-extended-bloch-group p.31
See more: rst-traversing-three-manifold p.7
Convention: the vertices of the kept tetrahedra may be labelled anew. -/
def IsFlip (p : Patch g F) (q : Patch L G) : Prop :=
  F.Nonempty ∧ G.Nonempty ∧ IsCompl F G ∧ ∃ e π, ∀ x y φ y' φ',
    TakesPlace p q e π x y φ → TakesPlace p q e π (g.partner x) y' φ' →
      L.partner y = y' ∧ L.vertexMap y = φ' * g.vertexMap x * φ⁻¹

end Published2.GluingFlip
