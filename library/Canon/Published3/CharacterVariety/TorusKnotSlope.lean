import Canon.Skein.CharacterVariety.TorusKnot

/-!
# Slopes in the group of a torus knot

For an integer `n` the group of the torus knot `T(2, 2n+1)` is `⟨a, b | a² = b²ⁿ⁺¹⟩`. The meridian
`m = a b⁻ⁿ` and the longitude `ℓ = a² m⁻⁴ⁿ⁻²` generate the subgroup of the boundary torus of the
knot exterior. The curve of slope `p/q` on this torus has the class `m^p ℓ^q`, which the Dehn
filling of slope `p/q` kills.

## Main definition

* `Published3.torusKnotSlope n p q`: the element of slope `p/q`.
-/

namespace Published3

/-- The element `m^p ℓ^q` of the group of the torus knot `T(2, 2n+1)`, the class of the curve of
**slope** `p/q` on the boundary of the knot exterior, for the meridian `m` and the longitude
`ℓ = a² m⁻⁴ⁿ⁻²`.

See more: detcherry-kalfagianni-sikora-small-manifolds p.33
Convention: `p` and `q` are any integers; a simple closed curve has coprime ones. -/
def torusKnotSlope (n p q : ℤ) : TorusKnotGroup n :=
  TorusKnotGroup.meridian n ^ p * TorusKnotGroup.longitude n ^ q

end Published3
