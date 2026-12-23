import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The balanced polynomial modules of the nilHecke algebra

The polynomial ring has the derivation that squares the variables.  Adding the multiplication by a
linear form gives the differentials of the polynomial modules of the nilHecke algebra, whose grading
is centred at zero.

## Main definitions

* `Published2.NilHecke.squareDerivation k σ`: the derivation `x_i ↦ x_i²` of polynomials.
* `Published2.NilHecke.twistedDifferential α`: the differential of the module `P_n(α)`.
* `Published2.NilHecke.balancedDifferential k n`: the differential of the module `P_n⁺`.
* `Published2.NilHecke.balancedGrading k n`: the grading of these modules.
-/

noncomputable section

open MvPolynomial

namespace Published2.NilHecke

/-- The derivation of the polynomial ring that squares the variables, `∂ x_i = x_i²`.

See more: khovanov-qi-approach-categorification-some p.26
Convention: any set of variables and any ring of coefficients, the source's being a field of characteristic `p`, where the `p`-th iterate is zero. -/
def squareDerivation (k σ : Type*) [CommRing k] :
    Derivation k (MvPolynomial σ k) (MvPolynomial σ k) :=
  mkDerivation k fun i => X i ^ 2

/-- The differential of the polynomial module `P_n(α)` in the variables `x_1, …, x_n`: it is
`f ↦ ∂ f + (α_1 x_1 + ⋯ + α_n x_n) f`, where the derivation `∂` squares the variables.

See more: khovanov-qi-approach-categorification-some p.26
Convention: the scalars `α_i` are arbitrary; in characteristic `p` the `p`-th iterate is zero when they lie in the prime field. -/
def twistedDifferential {k : Type*} [CommRing k] {n : ℕ} (α : Fin n → k) :
    Module.End k (MvPolynomial (Fin n) k) :=
  (squareDerivation k (Fin n)).toLinearMap + LinearMap.mul k _ (∑ i, α i • X i)

/-- The differential of the polynomial module `P_n⁺`: that of `P_n(α)` for
`α = (1 - n, 2 - n, …, 0)`.

See more: khovanov-qi-approach-categorification-some p.46
Convention: the variables are numbered from `0`, so that `α_i = i + 1 - n`. -/
def balancedDifferential (k : Type*) [CommRing k] (n : ℕ) :
    Module.End k (MvPolynomial (Fin n) k) :=
  twistedDifferential fun i => (i : k) + 1 - n

/-- The grading of the balanced polynomial module in `n` variables: every variable has degree `2`
and the polynomial `1` has degree `n (1 - n) / 2`.

See more: khovanov-qi-approach-categorification-some p.26
Convention: any ring of coefficients. -/
def balancedGrading (k : Type*) [CommRing k] (n : ℕ) (d : ℤ) :
    Submodule k (MvPolynomial (Fin n) k) :=
  weightedHomogeneousSubmodule k (fun _ => (2 : ℤ)) (d + n.choose 2)

end Published2.NilHecke
