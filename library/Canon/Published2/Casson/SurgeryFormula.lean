/-
The change of Casson's invariant under `1/n` surgery on a knot.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Algebra.LaurentDerivative
import Canon.DehnSurgery.Knot
import Canon.Knot.Complement
import Canon.Manifold3.FiniteType

/-!
# The change in Casson's surgery formula

By Casson's surgery formula the `1/n` surgery on a knot `K` in an integral homology 3-sphere
changes Casson's invariant by `n/2` times the second derivative at `1` of the Alexander polynomial
of `K`.

## Main definition

* `Published2.Casson.IsSurgeryChange K n d`: the integer `d` is the change of Casson's invariant
  under `1/n` surgery on `K`.
-/

open scoped Manifold ContDiff LaurentPolynomial

namespace Published2.Casson

/-- The integer `d` is the **change of Casson's invariant under `1/n` surgery** on the knot `K` in
an integral homology 3-sphere `M`, as Casson's surgery formula gives it: `d = n/2 · Δ''(1)`, where
`Δ` is the Alexander polynomial of `K` with `Δ(T⁻¹) = Δ(T)` and `Δ(1) = 1`.

See more: ni-wu-cosmetic-surgeries-knots p.7
See more: meilhan-borromean-casson p.2
Convention: the equation is multiplied by `2`; the sources' case is that of an integral homology sphere `M`, and in other 3-manifolds a knot without a normalised Alexander polynomial has no such `d`. -/
def IsSurgeryChange {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (K : Knot.Link (𝓡 3) M 1) (n d : ℤ) : Prop :=
  ∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ ∧
    2 * d = n * LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
      (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ))

end Published2.Casson
