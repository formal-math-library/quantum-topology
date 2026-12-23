/-
Isomorphisms of gluings of tetrahedra and the bijections of simplices that they induce.
-/
import Canon.Published2.GluingFlag.Simplices

/-!
# Isomorphisms of gluings of tetrahedra

## Main definitions

* `Published2.GluingIso.Iso`: an isomorphism of gluings.
* `Published2.GluingIso.Iso.vertexEquiv`, `Iso.edgeEquiv`, `Iso.faceEquiv`: the induced bijections
  of the vertices, edges and triangles.
-/

noncomputable section

namespace Published2.GluingIso

open GluingFlag

universe u v

variable {τ : Type u} {τ' : Type v}

/-- An isomorphism of two gluings of tetrahedra: a bijection of the tetrahedra with a relabelling of
the four vertices of each tetrahedron that carries the face pairing and the vertex maps of the first
gluing to those of the second.

See more: coward-lackenby-upper-bound p.5
Convention: the gluings have no data on triangles, edges and vertices, so the bijections of these simplices are not part of an isomorphism but induced by it. -/
structure Iso (K : TetrahedralGluing τ) (L : TetrahedralGluing τ') where
  /-- The bijection of the tetrahedra. -/
  tetrahedron : τ ≃ τ'
  /-- The vertex of the image tetrahedron to which a vertex of a tetrahedron goes. -/
  relabel : τ → Equiv.Perm (Fin 4)
  /-- Partners go to partners. -/
  partner_eq : ∀ f, L.partner (tetrahedron f.1, relabel f.1 f.2) =
    (tetrahedron (K.partner f).1, relabel (K.partner f).1 (K.partner f).2)
  /-- The vertex maps correspond. -/
  vertexMap_eq : ∀ f, L.vertexMap (tetrahedron f.1, relabel f.1 f.2) =
    relabel (K.partner f).1 * K.vertexMap f * (relabel f.1)⁻¹

namespace Iso

variable {K : TetrahedralGluing τ} {L : TetrahedralGluing τ'} (e : Iso K L)

/-- The bijection of the flags. -/
private def flagEquiv : Flag τ ≃ Flag τ' :=
  e.tetrahedron.prodShear fun t => Equiv.mulLeft (e.relabel t)

private theorem flagEquiv_adjacent (j : Fin 4) (F : Flag τ) :
    e.flagEquiv (adjacent K j F) = adjacent L j (e.flagEquiv F) := by
  by_cases hj : j = 3
  · subst hj
    rw [adjacent_three, adjacent_three]
    change _ = ((L.partner (e.tetrahedron F.1, e.relabel F.1 (F.2 3))).1,
      L.vertexMap (e.tetrahedron F.1, e.relabel F.1 (F.2 3)) * (e.relabel F.1 * F.2))
    rw [e.partner_eq (F.1, F.2 3), e.vertexMap_eq (F.1, F.2 3)]
    refine Prod.ext rfl ?_
    change e.relabel _ * (_ * _) = _
    group
  · rw [adjacent_of_ne hj, adjacent_of_ne hj]
    exact Prod.ext rfl (mul_assoc _ _ _).symm

private theorem mk_flagEquiv {J : Set (Fin 4)} {F F' : Flag τ} :
    Cell.mk L J (e.flagEquiv F) = Cell.mk L J (e.flagEquiv F') ↔
      Cell.mk K J F = Cell.mk K J F' := by
  constructor
  · intro h
    have := eq_of_mk_eq (f := fun F => Cell.mk K J (e.flagEquiv.symm F)) (fun j hj F => ?_) h
    · simpa using this
    · obtain ⟨F, rfl⟩ := e.flagEquiv.surjective F
      rw [← flagEquiv_adjacent, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        Cell.mk_adjacent hj]
  · refine eq_of_mk_eq (f := fun F => Cell.mk L J (e.flagEquiv F)) fun j hj F => ?_
    rw [flagEquiv_adjacent, Cell.mk_adjacent hj]

/-- The bijection of the cells of flags. -/
private def cellEquiv (J : Set (Fin 4)) : Cell K J ≃ Cell L J :=
  Cell.equiv (fun F => Cell.mk L J (e.flagEquiv F))
    (fun c => c.exists_mk.elim fun F h => ⟨e.flagEquiv.symm F, by simpa using h⟩) e.mk_flagEquiv

/-- The bijection of the vertices of two gluings that an isomorphism induces.  The vertex `a` of a
tetrahedron `t` goes to the vertex `e.relabel t a` of the tetrahedron `e.tetrahedron t`.

See more: coward-lackenby-upper-bound p.5 -/
def vertexEquiv : K.idealVertices ≃ L.idealVertices :=
  (GluingFlag.vertexEquiv K).symm.trans ((e.cellEquiv _).trans (GluingFlag.vertexEquiv L))

/-- The bijection of the edges of two gluings that an isomorphism induces.  The edge `a b` of a
tetrahedron `t` goes to the edge of `e.tetrahedron t` between `e.relabel t a` and `e.relabel t b`.

See more: coward-lackenby-upper-bound p.5 -/
def edgeEquiv : K.Edge ≃ L.Edge :=
  (GluingFlag.edgeEquiv K).symm.trans ((e.cellEquiv _).trans (GluingFlag.edgeEquiv L))

/-- The bijection of the triangles of two gluings that an isomorphism induces.  The triangle
opposite the vertex `a` of a tetrahedron `t` goes to the triangle of `e.tetrahedron t` opposite
`e.relabel t a`.

See more: coward-lackenby-upper-bound p.5 -/
def faceEquiv : K.Face ≃ L.Face :=
  (GluingFlag.faceEquiv K).symm.trans ((e.cellEquiv _).trans (GluingFlag.faceEquiv L))

end Iso

end Published2.GluingIso
