/-
The two-dimensional theory of a commutative Frobenius algebra on surfaces given by their components.
-/
import Canon.Lemmas.Frobenius.StateSumMaps

/-!
# The theory of a commutative Frobenius algebra on surfaces

A commutative Frobenius algebra `A` over `R` defines a two-dimensional topological quantum field
theory `F_A`, which sends a closed one-manifold to the tensor power of `A` over its circles.  Up to
diffeomorphism a compact oriented surface is given by its components, their genera and the component
of each boundary circle, so these data determine its linear map.

## Main definitions

* `Published2.FrobeniusTheory.surfaceMap R A ι ο g`: the map of the surface with components `K`,
  boundary circles attached by `ι` and `ο`, and genera `g`.
-/

open scoped TensorProduct

noncomputable section

namespace Published2.FrobeniusTheory

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A] {C C' K : Type*} [Fintype C] [Fintype C'] [Fintype K] [DecidableEq C']
  [DecidableEq K]

/-- The linear map `F_A(S)` from the tensor power of `A` over `C` to the one over `C'` that the
two-dimensional theory of the commutative Frobenius algebra `A` gives to a compact oriented surface
`S` from the circles `C` to the circles `C'`.  The surface is given up to diffeomorphism by the set
`K` of its components, the component `ι x` or `ο y` of each boundary circle, and the genus `g k` of
each component.

On a pure tensor `⨂ a x` the component `k` gets the element `z k = h ^ g k * ∏ a x`, the product
over its incoming circles, with `h` the handle element.  The value is the tensor product over the
components of `ε (z k)`, `z k`, `Δ (z k)`, … when `k` has no, one, two, … outgoing circles, the
coproduct being iterated.

See more: khovanov-functor-valued-tangles p.62
See more: khovanov-functor-valued-tangles p.8 -/
def surfaceMap (ι : C → K) (ο : C' → K) (g : K → ℕ) : (⨂[R] _ : C, A) →ₗ[R] ⨂[R] _ : C', A :=
  FrobeniusAlgebra.stateSum R A ι ο g

end Published2.FrobeniusTheory
