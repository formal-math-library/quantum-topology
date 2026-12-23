/-
The operators of the boundary curves `Φ₀`, `Φ₁`, `Φ₃` on the skein module of the thickened
twice-punctured disc.
-/
import Canon.Skein.Algebra
import Canon.Skein.TwicePuncturedDisc.Orientation
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiArcInsert

/-!
# The operators of the curves `Φ₀`, `Φ₁`, `Φ₃`

A link `Φ` in the boundary of a 3-manifold `M` acts on the Kauffman bracket skein module of
`M` by `L ↦ Φ ∪ L`: the curve is pushed a little into the manifold, framed parallel to the
boundary, and added to a link that has first been moved away from the boundary.  For the
thickened twice-punctured disc `D × [-1, 1]` Lê uses the boundary curves `Φ_i` of the bands
`α_i × [-1, 1]` over the standard arcs of `D`.  This file gives the operators of `Φ₀`, `Φ₁` and
`Φ₃`; the operator of the curve `Φ₄` is `Skein.TwicePuncturedDisc.phiFour`.

A link that misses the band over the arc is an eigenvector of the operator with the eigenvalue
`-(A² + A⁻²)`, the value of a trivial knot; a link that crosses the band is not, in general.

## Main definitions

* `Skein.TwicePuncturedDisc.phiZero`, `phiOne`, `phiThree`: the operators of the curves `Φ₀`,
  `Φ₁`, `Φ₃`.
-/

open Set TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The operator `Φ₀` on the Kauffman bracket skein module of the thickened twice-punctured
disc, over the commutative ring `R` at the unit `A`: the linear map which sends the class of a
framed link `L` to the class of the framed link `phiZeroInsert L`, the union of the shrunk copy
`phiZeroShrink '' L` of the link with the framed knot swept out by the band `phiZeroBand`.  This
assignment respects isotopy and the skein relations, and the operator is the map that it induces
on the skein module.

The knot is the curve `Φ₀`, the boundary of the band over the arc `α₀` between the two holes,
pushed into the thickened disc and framed parallel to the boundary: the ellipse with the
half-axes `15 / 16` and `1 / 4` about the origin, at the height `2 sin θ` over its point of
angle `θ`, with the vertical framing.  The shrinking squeezes all heights into
`(-1 / 4, 1 / 4)` and pushes the points near `(1, 0)` and near `(-1, 0)` away from the walls
of the two holes, so that the knot runs above the shrunk link over the upper half plane, below
it over the lower half plane, and passes from the one to the other next to the two walls.

See more: le-roots-of-unity p.7
See more: le-roots-of-unity p.11
Convention: the thickened disc is the product of the interior of the disc with the line of heights, as for `generator`, and the collar of its boundary is the part outside the range of `phiZeroShrink`; the curve, the boundary of `α₀ × [-1, 1]`, is pushed into that collar; the ring `R` and the unit `A` are arbitrary, the source having `ℂ[t, t⁻¹]` and `t`, or `ℂ` and `ξ`. -/
def phiZero (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra orientation R A →ₗ[R] SkeinAlgebra orientation R A :=
  SkeinModule.lift (thickenedOrientation orientation) R A
    (fun L => SkeinModule.mk (thickenedOrientation orientation) R A (phiZeroInsert L))
    (fun _ _ h => mk_phiZeroInsert_eq_of_isotopic R A h)
    (fun _ _ _ h => mk_phiZeroInsert_skeinTriple R A h)
    (fun _ _ h => mk_phiZeroInsert_trivialUnion R A h)

/-- The operator `Φ₁` on the Kauffman bracket skein module of the thickened twice-punctured
disc, over the commutative ring `R` at the unit `A`: the linear map which sends the class of a
framed link `L` to the class of the framed link `phiOneInsert L`, the union of the shrunk copy
`phiOneShrink '' L` of the link with the framed knot swept out by the band `phiOneBand`.  This
assignment respects isotopy and the skein relations, and the operator is the map that it induces
on the skein module.

The knot is the curve `Φ₁`, the boundary of the band over the arc `α₁` between the outer circle
and the left hole, pushed into the thickened disc and framed parallel to the boundary: the
ellipse with the half-axes `7 / 16` and `1 / 8` about `(-7 / 2, 0)`, at the height `2 sin θ`
over its point of angle `θ`, with the vertical framing.  The shrinking squeezes all heights into
`(-1 / 4, 1 / 4)` and pushes the points near `(-4, 0)` and near `(-3, 0)` away from the outer
wall and from the wall of the left hole.

See more: le-roots-of-unity p.7
See more: le-roots-of-unity p.11
Convention: the thickened disc is the product of the interior of the disc with the line of heights, as for `generator`, and the collar of its boundary is the part outside the range of `phiOneShrink`; the curve, the boundary of `α₁ × [-1, 1]`, is pushed into that collar; the ring `R` and the unit `A` are arbitrary, the source having `ℂ[t, t⁻¹]` and `t`, or `ℂ` and `ξ`. -/
def phiOne (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra orientation R A →ₗ[R] SkeinAlgebra orientation R A :=
  SkeinModule.lift (thickenedOrientation orientation) R A
    (fun L => SkeinModule.mk (thickenedOrientation orientation) R A (phiOneInsert L))
    (fun _ _ h => mk_phiOneInsert_eq_of_isotopic R A h)
    (fun _ _ _ h => mk_phiOneInsert_skeinTriple R A h)
    (fun _ _ h => mk_phiOneInsert_trivialUnion R A h)

/-- The operator `Φ₃` on the Kauffman bracket skein module of the thickened twice-punctured
disc, over the commutative ring `R` at the unit `A`: the linear map which sends the class of a
framed link `L` to the class of the framed link `phiThreeInsert L`, the union of the shrunk copy
`phiThreeShrink '' L` of the link with the framed knot swept out by the band `phiThreeBand`.
This assignment respects isotopy and the skein relations, and the operator is the map that it
induces on the skein module.

The knot is the curve `Φ₃`, the boundary of the band over the arc `α₃` on the vertical axis,
which separates the two holes, pushed into the thickened disc and framed parallel to the
boundary: the ellipse with the half-axes `1 / 4` and `63 / 16` about the origin, at the height
`2 cos θ` over its point of angle `θ`, with the vertical framing.  The shrinking squeezes all
heights into `(-1 / 4, 1 / 4)` and pushes the points near `(0, 4)` and near `(0, -4)` away from
the outer wall.

See more: le-roots-of-unity p.7
See more: le-roots-of-unity p.11
Convention: the thickened disc is the product of the interior of the disc with the line of heights, as for `generator`, and the collar of its boundary is the part outside the range of `phiThreeShrink`; the curve, the boundary of `α₃ × [-1, 1]`, is pushed into that collar; the ring `R` and the unit `A` are arbitrary, the source having `ℂ[t, t⁻¹]` and `t`, or `ℂ` and `ξ`. -/
def phiThree (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra orientation R A →ₗ[R] SkeinAlgebra orientation R A :=
  SkeinModule.lift (thickenedOrientation orientation) R A
    (fun L => SkeinModule.mk (thickenedOrientation orientation) R A (phiThreeInsert L))
    (fun _ _ h => mk_phiThreeInsert_eq_of_isotopic R A h)
    (fun _ _ _ h => mk_phiThreeInsert_skeinTriple R A h)
    (fun _ _ h => mk_phiThreeInsert_trivialUnion R A h)

end Skein.TwicePuncturedDisc
