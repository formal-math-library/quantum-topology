import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Nullstellensatz

/-!
# `M`-essential equality

In the AJ conjecture a polynomial in the two variables `M` and `L` is only considered up to
factors depending on `M` alone, and its zero set only up to lines on which `M` is constant.

## Main definitions

* `QHolonomic.IsMEssentiallyEqual f g`: the polynomials `f, g ∈ k[M][L]` differ by a nonzero
  rational function of `M`.
* `QHolonomic.IsMEssentiallyEqualSet V W`: the algebraic subsets `V`, `W` of the plane become
  equal after adding to each finitely many lines `{p | p 1 = c}`.
-/

namespace QHolonomic

/-- `M`-essential equality of two polynomials in the variables `M` and `L` over a domain `k`,
written as polynomials in `L` whose coefficients are polynomials in `M`: the quotient `f / g`
does not depend on `L`, that is, `a * f = b * g` for some nonzero polynomials `a` and `b` in `M`
alone. The sources take `f` and `g` nonzero; here the zero polynomial is `M`-essentially equal
only to itself.

See more: le-colored-jones-a-polynomial p.3; garoufalidis-characteristic-deformation p.7
Convention: the outer variable of `Polynomial (Polynomial k)` is `L` and the inner variable is `M`; the source takes `f` and `g` nonzero, and outside that domain the zero polynomial is `M`-essentially equal only to itself. -/
def IsMEssentiallyEqual {k : Type*} [CommRing k] [IsDomain k] (f g : Polynomial (Polynomial k)) :
    Prop :=
  ∃ a b : Polynomial k, a ≠ 0 ∧ b ≠ 0 ∧ Polynomial.C a * f = Polynomial.C b * g

/-- `M`-essential equality of two algebraic subsets of the plane `ℂ²`: `V` and `W` are algebraic
sets, that is, zero loci of ideals of the polynomial ring in two variables, and they become the
same set once each of them is enlarged by finitely many lines `{p | p 1 = c}`, `c ∈ ℂ`, the lines
parallel to the `L`-axis.

See more: le-colored-jones-a-polynomial p.3
Convention: a point `p : Fin 2 → ℂ` has `L`-coordinate `p 0` and `M`-coordinate `p 1`; the source defines the relation for algebraic subsets only, and outside that domain it is false here: a set that is not algebraic is `M`-essentially equal to no set. -/
def IsMEssentiallyEqualSet (V W : Set (Fin 2 → ℂ)) : Prop :=
  (∃ I : Ideal (MvPolynomial (Fin 2) ℂ), V = MvPolynomial.zeroLocus ℂ I) ∧
    (∃ J : Ideal (MvPolynomial (Fin 2) ℂ), W = MvPolynomial.zeroLocus ℂ J) ∧
    ∃ S T : Finset ℂ, V ∪ {p | p 1 ∈ S} = W ∪ {p | p 1 ∈ T}

end QHolonomic
