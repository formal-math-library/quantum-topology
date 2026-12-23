/-
The face pairing graph of a gluing of tetrahedra, and unions of components.
-/
import Canon.Combinatorics.Multigraph.TuttePolynomial
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Data.Sym.Sym2

/-!
# The face pairing graph of a gluing of tetrahedra

A gluing of tetrahedra pairs their faces.  The face pairing graph has the tetrahedra as its
vertices and the pairs of glued faces as its edges.  The gluing is connected when this graph is,
and a set of tetrahedra that no edge leaves carries a gluing of its own.

## Main definitions

* `Published2.GluingComponents.facePairingGraph g`: the face pairing graph, a multigraph.
* `Published2.GluingComponents.IsConnected g`: the gluing `g` is connected.
* `Published2.GluingComponents.restrict g S hS`: the gluing of the tetrahedra in `S`.
-/

universe u

namespace Published2.GluingComponents

variable {τ : Type u}

/-- The **face pairing graph** of a gluing of tetrahedra: the multigraph whose vertices are the
tetrahedra and whose edges are the pairs of faces that are glued to each other.  The edge of such a
pair links the tetrahedra to which the two faces belong.  So tetrahedra that are glued along several
faces are linked by several edges, and two faces of one tetrahedron that are glued to each other
give a loop.

See more: standard notion (Burton, Face pairing graphs and 3-manifold enumeration) -/
def facePairingGraph (g : TetrahedralGluing τ) : Graph τ (Sym2 (τ × Fin 4)) where
  vertexSet := Set.univ
  IsLink e t t' := (∃ f, e = s(f, g.partner f)) ∧ e.map Prod.fst = s(t, t')
  isLink_symm _ _ := ⟨fun _ _ h => ⟨h.1, h.2.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := by
    have := Sym2.eq_iff.1 (h.2.symm.trans h'.2)
    tauto
  left_mem_of_isLink _ _ _ _ := trivial

/-- A gluing of tetrahedra is **connected** when its face pairing graph is: any two tetrahedra are
joined by a chain of tetrahedra in which each is glued to the next along a face.

See more: standard notion (Burton, Face pairing graphs and 3-manifold enumeration)
Convention: the gluing without tetrahedra is connected. -/
def IsConnected (g : TetrahedralGluing τ) : Prop :=
  ∀ t t' : τ, (facePairingGraph g).Reachable t t'

/-- The gluing of the tetrahedra in `S`, for a set `S` of tetrahedra of the gluing `g` such that
every face of a tetrahedron in `S` is glued to a face of a tetrahedron in `S`.  The faces are glued
as in `g`.  Such a set is a union of components of the face pairing graph, and the glued space of
the tetrahedra in `S` is a subcomplex of that of `g`.

See more: standard textbooks -/
def restrict (g : TetrahedralGluing τ) (S : Set τ) (hS : ∀ f, f.1 ∈ S → (g.partner f).1 ∈ S) :
    TetrahedralGluing S where
  partner f := (⟨(g.partner (f.1, f.2)).1, hS _ f.1.2⟩, (g.partner (f.1, f.2)).2)
  vertexMap f := g.vertexMap (f.1, f.2)
  partner_partner f := by
    ext <;> simp [g.partner_partner]
  partner_ne f h := g.partner_ne (f.1, f.2) (congrArg (fun x : S × Fin 4 => ((x.1 : τ), x.2)) h)
  vertexMap_self f := g.vertexMap_self (f.1, f.2)
  vertexMap_partner f := g.vertexMap_partner (f.1, f.2)

end Published2.GluingComponents
