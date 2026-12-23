/-
Coverings of triangulations given by voltages on the faces.
-/
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Voltage coverings of triangulations

Take one copy of every tetrahedron of a triangulation for each element of a group `G`, and glue the
copies over each face with a shift by an element of `G`, the voltage of the face.  The result is a
triangulation on which `G` acts, with the given one as its quotient.

## Main definition

* `Published3.voltageCover g z hz`: the covering of the gluing `g` with the voltages `z`.
-/

namespace Published3

universe u v

variable {τ : Type u} {G : Type v} [Group G]

/-- The **derived covering** of the triangulation `g` with the voltages `z`.  There is a tetrahedron
`(t, h)` for each tetrahedron `t` of `g` and each element `h` of the group `G`, the copy of `t` in
the sheet `h`.  If the face `f` of `t` is glued to a face of `t'` in `g`, the same face of the copy
`(t, h)` is glued in the same way to that of the copy `(t', h * z f)`.  Passing through a face in
the other direction has the inverse voltage.

Original citation: Gross, Tucker, Topological Graph Theory.
See more: Schluchter, Cosets, voltages, and derived embeddings, arXiv:1411.4358, Section 2.2
Convention: the usual construction for graphs, applied to the dual graph of the triangulation; the map to `g` is a covering over the edges when the product of the voltages around every edge is `1`, and may be branched there otherwise. -/
def voltageCover (g : TetrahedralGluing τ) (z : τ × Fin 4 → G)
    (hz : ∀ f, z (g.partner f) = (z f)⁻¹) : TetrahedralGluing (τ × G) where
  partner f := (((g.partner (f.1.1, f.2)).1, f.1.2 * z (f.1.1, f.2)), (g.partner (f.1.1, f.2)).2)
  vertexMap f := g.vertexMap (f.1.1, f.2)
  partner_partner f := by
    simp only [Prod.mk.eta, hz, g.partner_partner, mul_inv_cancel_right]
  partner_ne f h := g.partner_ne (f.1.1, f.2)
    (congrArg (fun x : (τ × G) × Fin 4 => (x.1.1, x.2)) h)
  vertexMap_self f := g.vertexMap_self (f.1.1, f.2)
  vertexMap_partner f := g.vertexMap_partner (f.1.1, f.2)

end Published3
