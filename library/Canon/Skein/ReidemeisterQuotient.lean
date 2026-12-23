/-
The algebra of links modulo the second, the marked second and the third move, and the skein
algebra as a quotient of it.
-/
import Canon.Skein.MulticurveLinkMoves
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-!
# The Reidemeister quotient of the links of a marked surface

Muller observes that his product of links needs fewer relations than his skein algebra: modulo
the second, the marked second and the third Reidemeister move, the class of "`X` drawn on top of
`Y`" depends only on the classes of `X` and `Y`.  So the links form an algebra `A` under this
product before any skein relation is imposed, and the skein algebra is a quotient algebra of `A`.

## Main definitions

* `Skein.MulticurveLink.IsSuperposition X Y Z`: `Z` is `X` drawn on top of `Y`.
* `Kauffman.reidemeisterSkeinQuotient o M R`: the algebra `A`.
* `Kauffman.reidemeisterSkeinQuotient.ofLinks o R`: the linear map from the free module on the
  classes of links to `A`.
* `Kauffman.reidemeisterSkeinQuotient.skeinQuotient M o R v`: the skein algebra as a quotient of
  `A`.
-/

open scoped Manifold ContDiff

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

namespace Skein.MulticurveLink

open Classical in
/-- The link `Z` is the **superposition** `X · Y`: its curves are those of `X` together with those
of `Y`, each strand of `X` lies strictly above each strand of `Y` through the same point, marked
or not, and two strands of one of the links keep their order. The order is read on the directions
in which strands leave a point, each of which belongs to one strand by transversality.

See more: muller-skein-cluster-marked-surfaces p.11 -/
def IsSuperposition (X Y Z : MulticurveLink I M) : Prop :=
  Z.curves = X.curves + Y.curves ∧
    ∀ p v w, Z.Above p v w ↔ X.Above p v w ∨ Y.Above p v w ∨
      ((∃ a, X.HasDirection p a v) ∧ ∃ b, Y.HasDirection p b w)

end Skein.MulticurveLink

namespace Kauffman

open Skein

/-- The relations of the algebra `A` of links, between elements of the free algebra on the
classes of links: a link without curves is `1`, the product of two links is the superposition
`X · Y`, and two links related by the second move, the marked second move or the third move are
equal.  The modified first move is not among them. -/
def superpositionRelations (o : Manifold.Orientation I S) (M : Set S) (R : Type*) [CommRing R]
    (a b : FreeAlgebra R (MulticurveLinkClass I M)) : Prop :=
  (∃ X : MulticurveLink I M, X.curves = 0 ∧ a = .ι R (.mk X) ∧ b = 1) ∨
    (∃ X Y Z : MulticurveLink I M, X.IsSuperposition Y Z ∧
      a = .ι R (.mk X) * .ι R (.mk Y) ∧ b = .ι R (.mk Z)) ∨
    ∃ X Y : MulticurveLink I M, (X.IsReidemeisterTwo o Y ∨ X.IsMarkedReidemeisterTwo o Y ∨
      X.IsReidemeisterThree o Y) ∧ a = .ι R (.mk X) ∧ b = .ι R (.mk Y)

/-- Muller's algebra `A`: the homotopy classes of links in a marked surface, with coefficients in
`R`, modulo the second Reidemeister move, the marked second move and the third move, multiplied
by superposition: the product of `X` and `Y` is `X` drawn on top of `Y`, after a homotopy which
makes their union transverse.  The unit is the empty link.  No skein relation and no form of the
first move is imposed.

See more: muller-skein-cluster-marked-surfaces p.12
See more: muller-skein-cluster-marked-surfaces p.12
Convention: any commutative ring of coefficients, the source's being Laurent polynomials in a square root of q. The algebra is given by generators and relations; the source divides the free module on the links by the moves and shows that superposition is well defined there. -/
abbrev reidemeisterSkeinQuotient (o : Manifold.Orientation I S) (M : Set S) (R : Type*)
    [CommRing R] : Type _ :=
  RingQuot (superpositionRelations o M R)

namespace reidemeisterSkeinQuotient

variable (o : Manifold.Orientation I S) (R : Type*) [CommRing R]

/-- The linear map from the free module on the classes of links to `A`. -/
def ofLinks : (MulticurveLinkClass I M →₀ R) →ₗ[R] reidemeisterSkeinQuotient o M R :=
  Finsupp.linearCombination R fun c =>
    RingQuot.mkAlgHom R (superpositionRelations o M R) (.ι R c)

/-- The element of `A` given by a link. -/
def mk (X : MulticurveLink I M) : reidemeisterSkeinQuotient o M R :=
  ofLinks o R (.single (.mk X) 1)

/-- The relations of the skein algebra, between elements of `A`: the images of Muller's Kauffman
bracket skein relations are zero. -/
def skeinQuotientRelations (v : Rˣ) (a b : reidemeisterSkeinQuotient o M R) : Prop :=
  ∃ x ∈ MulticurveLink.skeinRelations I M o R v, a = ofLinks o R x ∧ b = 0

variable (M) in
/-- The skein algebra of a marked surface as a quotient algebra of `A`: the algebra `A` divided by
the Kauffman bracket skein relations.

See more: muller-skein-cluster-marked-surfaces p.12
See more: muller-skein-cluster-marked-surfaces p.12
Convention: any commutative ring with a chosen unit v for q^(1/2); the relations are those of `Skein.MulticurveLink.skeinRelations`. -/
abbrev skeinQuotient (v : Rˣ) : Type _ :=
  RingQuot (skeinQuotientRelations (M := M) o R v)

variable (M) in
/-- The projection of `A` onto the skein algebra. -/
def toSkeinQuotient (v : Rˣ) : reidemeisterSkeinQuotient o M R →ₐ[R] skeinQuotient M o R v :=
  RingQuot.mkAlgHom R _

end reidemeisterSkeinQuotient

end Kauffman
