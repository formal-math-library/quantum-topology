/-
The links `L_{p,q}` of the thickened torus.
-/
import Canon.Skein.Cable
import Canon.Skein.Torus
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The links `L_{p,q}` of the thickened torus

The essential simple closed curves of the torus are labelled, up to isotopy and orientation, by
the pairs of coprime integers `(p, q)` up to sign: the curve of slope `(p, q)` winds `p` times
along the first circle factor and `q` times along the second.  A vertical annulus over such a
curve is a framed link of the thickened torus, and its isotopy class is the link `L_{p,q}`.

## Main definitions

* `Skein.torusLink p q`: the isotopy class `L_{p,q}` of the vertical annulus over the curve of
  slope `(p, q)`.
-/

open scoped Manifold

noncomputable section

namespace Skein

/-- The link `L_{p,q}` of the thickened torus `(Circle × Circle) × ℝ`: the isotopy class of the
framed link which is the vertical annulus over the curve of slope `(p, q)` of the torus, the set
of the points `((w ^ p, w ^ q), t)` with `w` on the circle and `-1 ≤ t ≤ 1`.  For coprime `p`
and `q` the curve is a simple closed curve in the homology class `p a + q b`, where `a` and `b`
are the classes of the two circle factors `w ↦ (w, 1)` and `w ↦ (1, w)`; the curve at height
`0` is the core of the annulus, and a quarter turn about the core lays the annulus flat in the
level torus of height `0`, so that this is the class of an annulus parallel to the boundary.
Framed links are not oriented: the pairs `(p, q)` and `(-p, -q)` give the same set, hence the
same link.

See more: frohman-gelca-lofaro-a-polynomial p.7
See more: frohman-gelca-lofaro-a-polynomial p.8
Convention: the annulus is vertical, the curve times the heights from -1 to 1 in `(Circle × Circle) × ℝ`, isotopic to one in a level torus; `a`, `b` are the two circle factors, the `(p, q)` curve is the set of the `(w ^ p, w ^ q)`. A pair not coprime gets the link of its reduced pair, `(0, 0)` the empty link. -/
def torusLink (p q : ℤ) :
    LinkClass (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) :=
  Quotient.mk (FramedLink.isotopySetoid (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      ((Circle × Circle) × ℝ))
    (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (torusCurve p q ×ˢ Set.Icc (-1 : ℝ) 1))

end Skein
