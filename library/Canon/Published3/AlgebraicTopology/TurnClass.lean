import Canon.Lemmas.ConfigurationSpace.CircleClass

/-!
# The class of degree one of a function without zeros

A continuous function `h : X → ℂ` without zeros pulls the generator of the first cohomology of the
punctured plane back to a class of `X`, which counts the turns of `h` around `0`.

## Main definitions

* `Published3.turnClass R h hne`: this class, with coefficients in the ring `R`.
-/

open AlgebraicTopology

noncomputable section

namespace Published3

/-- The **class of a function without zeros** `h : X → ℂ ∖ {0}` in the first cohomology of `X`: the
pull-back along `h` of the generator of `H¹(ℂ ∖ {0}; R)`.  Its value on a loop of `X` is the number
of turns that `h` makes around `0` along the loop.

See more: standard textbooks
Convention: the generator has the value `1` on the loop that runs once counterclockwise around `0`; it is pulled back from the unit circle along `h / |h|`. -/
def turnClass (R : Type*) [CommRing R] {X : Type} [TopologicalSpace X] (h : C(X, ℂ))
    (hne : ∀ x, h x ≠ 0) : singularCohomologyB R X R 1 :=
  directionClass R h hne

end Published3
