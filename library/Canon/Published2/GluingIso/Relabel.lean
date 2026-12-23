/-
Relabelling of a gluing of tetrahedra.
-/
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Relabelling a gluing of tetrahedra

## Main definitions

* `Published2.GluingIso.relabel g e π`: the gluing `g` with its tetrahedra renamed by `e` and their
  vertices renumbered by `π`.
-/

namespace Published2.GluingIso

universe u v

/-- The gluing that arises from a gluing `g` of tetrahedra by **relabelling**: the tetrahedron `t`
is renamed `e t`, and its vertex `a` becomes the vertex `π t a`.  Two faces are glued in the new
gluing when the faces that they were before are, and the vertex maps are conjugated accordingly.
The gluings that arise in this way are those isomorphic to `g`.

See more: standard notion (Burton, isomorphism of triangulations) -/
def relabel {τ : Type u} {τ' : Type v} (g : TetrahedralGluing τ) (e : τ ≃ τ')
    (π : τ → Equiv.Perm (Fin 4)) : TetrahedralGluing τ' where
  partner f := e.prodShear π (g.partner ((e.prodShear π).symm f))
  vertexMap f :=
    π (g.partner ((e.prodShear π).symm f)).1 * g.vertexMap ((e.prodShear π).symm f) *
      (π ((e.prodShear π).symm f).1)⁻¹
  partner_partner f := by
    rw [Equiv.symm_apply_apply, g.partner_partner, Equiv.apply_symm_apply]
  partner_ne f h := g.partner_ne ((e.prodShear π).symm f) <| by rw [Equiv.eq_symm_apply, h]
  vertexMap_self f := by
    obtain ⟨f, rfl⟩ := (e.prodShear π).surjective f
    rw [Equiv.symm_apply_apply]
    change π _ (g.vertexMap f ((π f.1).symm (π f.1 f.2))) = π _ _
    rw [Equiv.symm_apply_apply, g.vertexMap_self]
  vertexMap_partner f := by
    simp only [Equiv.symm_apply_apply, g.partner_partner, g.vertexMap_partner, mul_inv_rev, inv_inv,
      mul_assoc]

end Published2.GluingIso
