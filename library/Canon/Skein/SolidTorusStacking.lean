/-
The skein algebra of the solid torus, an annulus times a line, is the algebra of polynomials in
the core.
-/
import Canon.Lemmas.Skein.AnnulusPowerBasis
import Canon.Skein.CurveClass

/-!
# The skein module of the solid torus is the polynomial algebra in its core

The solid torus is an annulus times an interval.  Putting one framed link above another along
the interval turns its Kauffman bracket skein module into an algebra, and Frohman and Gelca
recall that this algebra is the polynomial algebra in the curve `α` that runs once around the
solid torus: there is an isomorphism onto the ring of polynomials in `X` which takes `α` to `X`.

Here the solid torus is the thickened annulus `(S¹ × ℝ) × ℝ`, the annulus being `S¹ × ℝ`, and
its skein module with the stacking product is the skein algebra of the annulus.

## Main definitions

* `Skein.annulusCoreClass R A`: the class `α` of the core circle `S¹ × 0` of the annulus.
* `Skein.annulusPolynomialEquiv R A`: the isomorphism of algebras onto `R[X]` which takes `α`
  to `X`.
-/

open Polynomial

noncomputable section

namespace Skein

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class `α` of the core of the solid torus, in the skein algebra of the annulus `S¹ × ℝ`:
the class of the core circle `S¹ × 0` of the annulus with its vertical framing, the framed knot
`(S¹ × 0) × [-1, 1]` of the thickened annulus. -/
def annulusCoreClass : SkeinAlgebra annulusOrientation R A :=
  curveClass annulusOrientation R A (Set.range fun a : Circle => (a, (0 : ℝ)))

/-- The **skein module of the solid torus is the polynomial ring in its core**: the isomorphism
of `R`-algebras from the skein algebra of the annulus `S¹ × ℝ`, which is the skein module of the
solid torus `(S¹ × ℝ) × ℝ` with the product that puts one framed link above the other, onto
`R[X]` which takes the class `α` of the core to `X`.  It is the inverse of the evaluation of
polynomials at `α`, which is bijective (`Skein.bijective_aeval_annulus_core`); in particular the
powers `αⁿ`, with `α⁰` the class of the empty link, are a basis.

See more: frohman-gelca-torus p.3
See more: frohman-gelca-torus p.7
Convention: the solid torus is the open one `(S¹ × ℝ) × ℝ`, an annulus times the line; any commutative ring `R` and unit `A` stand for `ℂ` and a nonzero complex number `t`. -/
def annulusPolynomialEquiv : SkeinAlgebra annulusOrientation R A ≃ₐ[R] R[X] :=
  (AlgEquiv.ofBijective (aeval (annulusCoreClass R A)) (bijective_aeval_annulus_core R A)).symm

end Skein
