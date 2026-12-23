/-
The links of the torus and of the once-punctured torus labelled by pairs of integers.
-/
import Canon.Surface.PuncturedTorus
import Mathlib.Analysis.Complex.Circle

/-!
# Links of the torus labelled by pairs of integers

A pair of integers `v = (p, q)` labels a link of the torus `Circle × Circle` without trivial
components: with `g = gcd (p, q)`, it is made of `g` parallel copies of the simple closed curve
of slope `(p / g, q / g)`.  The pairs `(p, q)` and `(-p, -q)` label the same link, and `(0, 0)`
labels the empty link.  The same pairs label links of the once-punctured torus, the loop round
the puncture being left out.

## Main definitions

* `Skein.torusMulticurve v`: the link of the torus labelled by `v`, as a set of points.
* `Skein.puncturedTorusMulticurve v`: the link of the once-punctured torus labelled by `v`.

## Implementation notes

For coprime `a` and `b` the curve of slope `(a, b)` is `z ↦ (z ^ a, z ^ b)`; its points are the
solutions of `x₁ ^ b = x₂ ^ a`, and its translates are the curves `x₁ ^ b = ζ x₂ ^ a`, for `ζ`
on the circle.  For `(p, q) = (g a, g b)` the equation `x₁ ^ q = -x₂ ^ p` says that
`x₁ ^ b = ζ x₂ ^ a` with `ζ ^ g = -1`, so its solutions form `g` of these translates.  None of
them passes through the point `(1, 1)`, the point that the once-punctured torus lacks, so one
set of points serves both surfaces.
-/

namespace Skein

/-- The link of the torus `Circle × Circle` labelled by the pair of integers `v = (p, q)`, as a
set of points of the torus: the set of all `(x₁, x₂)` with `x₁ ^ q = -x₂ ^ p`.

Let `g` be the greatest common divisor of `p` and `q`.  The set is the union of `g` pairwise
disjoint simple closed curves, each of them a translate of the curve
`z ↦ (z ^ (p / g), z ^ (q / g))` of slope `(p / g, q / g)`: these are `g` parallel copies of
that curve.  The pairs `(p, q)` and `(-p, -q)` give the same set.  For `(p, q) = (0, 0)` the
equation reads `1 = -1`, and the set is empty.

See more: bullock-przytycki-multiplicative p.6
See more: bullock-przytycki-multiplicative p.6
Convention: the torus is Circle × Circle, and the curve of slope p/q, for coprime p and q, is z ↦ (z ^ p, z ^ q), which winds p times along the first factor; the link is one set of points in its isotopy class: the copies are the translates of that curve on which x₁ ^ q = -x₂ ^ p, so they avoid the point (1, 1); the pair (0, 0) labels the empty link. -/
def torusMulticurve (v : ℤ × ℤ) : Set (Circle × Circle) :=
  {x | x.1 ^ v.2 = -x.2 ^ v.1}

/-- The link of the once-punctured torus `Surface.puncturedTorus` labelled by the pair of
integers `v = (p, q)`: the points of the punctured torus which lie on the link
`Skein.torusMulticurve v` of the torus.  That link avoids the point removed, so this is the same
set of points, seen in the punctured torus: `gcd (p, q)` parallel copies of the curve of slope
`(p / g, q / g)`, where `g = gcd (p, q)`.  The loop round the puncture is not one of these
links: in the skein algebra its class is a central element, and the classes of the labelled
links, multiplied by its powers, form a basis.

See more: bullock-przytycki-multiplicative p.6
See more: bullock-przytycki-multiplicative p.6
Convention: the torus with one boundary component is taken as the once-punctured torus, the torus Circle × Circle without the point (1, 1), and its boundary curve as the loop round the puncture; the copies are the curves of the torus on which x₁ ^ q = -x₂ ^ p, none of which passes through (1, 1). -/
def puncturedTorusMulticurve (v : ℤ × ℤ) : Set Surface.puncturedTorus :=
  {x | (x : Circle × Circle) ∈ torusMulticurve v}

end Skein
