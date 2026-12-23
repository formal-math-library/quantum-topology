/-
The 3-1 move on closed surfaces glued from triangles.
-/
import Canon.Lemmas.Links2.TriangleGluing.SideBefore
import Mathlib.Logic.Function.Basic

/-!
# The 3-1 move on a gluing of triangles

## Main definitions

* `Published2.TriangleGluing.CanMerge`: three triangles that are glued around a common vertex like
  the parts of a triangle cut from an inner point to its vertices.
* `Published2.TriangleGluing.merge`: the surface in which they are replaced by one triangle.
-/

universe u

namespace Published2.TriangleGluing

variable {τ : Type u} (g : TriangleGluing τ)

/-- The **3-1 move can be performed** on the triangles `t 0`, `t 1`, `t 2`: they are different, and
they are glued around a common vertex like the three parts of a triangle with the vertices `0, 1, 2`
that is cut along the segments from an inner point to the vertices.  The part `t k` has the inner
point in place of the vertex `k`.  The bijection `e k` tells the vertices of `t k`: the inner point
is `e k k`, and the vertex `l ≠ k` of the large triangle is `e k l`.

See more: rst-traversing-three-manifold p.4 -/
structure CanMerge (t : Fin 3 → τ) (e : Fin 3 → Equiv.Perm (Fin 3)) : Prop where
  /-- The three triangles are different. -/
  injective : Function.Injective t
  /-- The parts `t k` and `t l` are glued along the segment from the inner point to the vertex of
  the large triangle that is neither `k` nor `l`. -/
  partner_eq : ∀ k l, k ≠ l → g.partner (t k, e k l) = (t l, e l k)
  /-- The gluing along this segment fixes the inner point. -/
  vertexMap_eq : ∀ k l, k ≠ l → g.vertexMap (t k, e k l) (e k k) = e l l

variable {g} {t : Fin 3 → τ} {e : Fin 3 → Equiv.Perm (Fin 3)}

/-- The surface after the **3-1 move**: the common vertex of the triangles `t 0`, `t 1`, `t 2` is
removed with the three segments that end there, and the three triangles become one triangle, called
`none`.  Its side `k` is the side of `t k` opposite the removed vertex.  All sides that remain are
glued as before.

See more: rst-traversing-three-manifold p.4 -/
noncomputable def merge (h : g.CanMerge t e) : TriangleGluing (Option {x // x ∉ Set.range t}) :=
  let partner s := Function.invFun (sideBefore t e) (g.partner (sideBefore t e s))
  have hp s : sideBefore t e (partner s) = g.partner (sideBefore t e s) :=
    Function.invFun_eq (exists_sideBefore h.injective h.partner_eq s)
  have hpp s : partner (partner s) = s :=
    sideBefore_injective h.injective (by rw [hp, hp, g.partner_partner])
  { partner
    vertexMap s := (vertexBefore t e (partner s))⁻¹ * g.vertexMap (sideBefore t e s) *
      vertexBefore t e s
    partner_partner := hpp
    partner_ne s hs := g.partner_ne (sideBefore t e s) (by rw [← hp, hs])
    vertexMap_self s := by
      have h1 := g.vertexMap_self (sideBefore t e s)
      rw [← hp] at h1
      exact (Equiv.symm_apply_eq _).2 h1
    vertexMap_partner s := by
      rw [hpp, hp, g.vertexMap_partner, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc] }

end Published2.TriangleGluing
