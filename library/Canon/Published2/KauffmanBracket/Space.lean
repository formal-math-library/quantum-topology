/-
The Kauffman bracket of framed links of Euclidean 3-space and of the 3-sphere.
-/
import Canon.Lemmas.Links2.KauffmanBracket.EmptyLink

/-!
# The Kauffman bracket of framed links of space

The Kauffman bracket skein module of `ℝ³` is free of rank one, with the class of the empty link as
a basis.  The coordinate in this basis is a linear form on the skein module, and its value at the
class of a framed link is the Kauffman bracket of the framed link: the invariant of framed links
which is given by the skein relation, the value of a trivial component and the value `1` on the
empty link.  The same holds for the 3-sphere.

## Main definitions

* `Published2.KauffmanBracket.spaceBracket A`: the Kauffman bracket on the skein module of `ℝ³`.
* `Published2.KauffmanBracket.linkValue A L`: the Kauffman bracket of the framed link `L` of `ℝ³`.
* `Published2.KauffmanBracket.sphereBracket o A`: the Kauffman bracket on the skein module of the
  3-sphere.
-/

open scoped Manifold

noncomputable section

namespace Published2

namespace KauffmanBracket

open Skein

variable {R : Type*} [CommRing R]

/-- The **Kauffman bracket on the skein module of `ℝ³`** at the unit `A` of the commutative ring
`R`: the linear form which gives an element of the Kauffman bracket skein module its coordinate in
the basis formed by the class of the empty link.  So `x` is `spaceBracket A x` times the class of
the empty link.

See more: przytycki-fundamentals-kbsm p.7
Convention: the value at the empty link is 1, so a framed link with the bracket `b` in the source's normalisation, where the trivial knot has value 1, has the value `(-A ^ 2 - A⁻¹ ^ 2) * b`; the skein module of `ℝ³` is that of the 3-sphere without a point. -/
def spaceBracket (A : Rˣ) : SkeinModule (Manifold.Orientation.euclidean 3) R A →ₗ[R] R :=
  (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton R (SkeinModule (Manifold.Orientation.euclidean 3) R A)
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅))
    (bijective_toSpanSingleton_mk_empty A)).symm

/-- The **Kauffman bracket of the framed link `L` of `ℝ³`** at the unit `A` of the commutative ring
`R`: the element `r` of `R` such that the class of `L` in the Kauffman bracket skein module of `ℝ³`
is `r` times the class of the empty link.  It is the invariant of unoriented framed links which
satisfies the skein relation with the coefficients `A` and `A⁻¹`, is multiplied by
`-A ^ 2 - A⁻¹ ^ 2` when a trivial component is added, and is `1` on the empty link.

See more: sikora-skein-theory-su p.5
Convention: the variable of the source's Laurent polynomials is replaced by any unit of any commutative ring, the source's case being the variable in `ℤ[A, A⁻¹]`; links lie in `ℝ³`, the 3-sphere without a point. -/
def linkValue (A : Rˣ) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : R :=
  spaceBracket A (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L)

/-- The **Kauffman bracket on the skein module of the 3-sphere**, with the orientation `o`, at the
unit `A` of the commutative ring `R`: the linear form which gives an element of the Kauffman bracket
skein module its coordinate in the basis formed by the class of the empty link.

See more: przytycki-fundamentals-kbsm p.7
Convention: the value at the empty link is 1, so a framed link with the bracket `b` in the source's normalisation, where the trivial knot has value 1, has the value `(-A ^ 2 - A⁻¹ ^ 2) * b`. -/
def sphereBracket
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (A : Rˣ) :
    SkeinModule o R A →ₗ[R] R :=
  (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton R (SkeinModule o R A) (SkeinModule.mk o R A ∅))
    (bijective_toSpanSingleton_mk_empty_sphere o A)).symm

end KauffmanBracket

end Published2
