/-
The empty framed link and the framed Hopf links of surgery presentations.
-/
import Canon.Knot.IntFramed
import Canon.Knot.Standard

/-!
# Standard framed links

In surgery presentations of 3-manifolds the components of a link carry integers, their framings.
The simplest such links are the link without components and the Hopf link.

## Main definitions

* `Published2.FramedLink.empty`: the framed link without components in the 3-sphere.
* `Published2.FramedLink.hopf a b`: the Hopf link in `ℝ³` with framings `a` and `b`.
-/

open scoped Manifold

noncomputable section

namespace Published2.FramedLink

/-- The empty framed link in the 3-sphere: it has no component, and so no framing.  Surgery along
it gives the 3-sphere.

See more: detcherry-kalfagianni-yang-tv-volume p.7 -/
def empty : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 where
  toLink := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  framing := Fin.elim0

/-- The `(a, b)`-framed Hopf link `H_{a,b}`: the two circles of the Hopf link in `ℝ³`, which have
linking number `-1`, the first one with framing `a` and the second one with framing `b`.

See more: bbc-spin-modular-categories p.20 -/
def hopf (a b : ℤ) : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 where
  toLink := Knot.hopfLink
  framing := ![a, b]

end Published2.FramedLink
