/-
Torus links in the 3-sphere.
-/
import Canon.Knot.Torus

/-!
# Torus links

For integers `n`, `m` without common factor and `L ≥ 0` the torus link of type `(L n, L m)` is made
of `L` parallel copies of the torus knot of type `(n, m)` on an unknotted torus of the 3-sphere.

## Main definitions

* `Published3.torusLink p q`: the torus link `T(p, q)`.
-/

open scoped Manifold

namespace Published3

/-- The torus link `T(p, q)` in the 3-sphere, for integers `p` and `q`.  It has `d = gcd(p, q)`
components, which are parallel copies of the torus knot `T(p / d, q / d)` on the Clifford torus
`|z₁| = |z₂| = 1/√2` of `S³ ⊂ ℂ²`.

See more: lmv-knots-links-branes p.22
See more: lmv-knots-links-branes p.24
Convention: the link is the set of the points of the Clifford torus with `(√2 z₁)^p = (√2 z₂)^q`, directed by increasing angles for positive `p`, `q`; so its linking numbers are then positive, and p.22 counts them with the opposite sign; `T(0, 0)` is the empty link. -/
noncomputable def torusLink (p q : ℤ) :
    Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Int.gcd p q) :=
  Knot.torusLink p q

end Published3
