/-
The coefficients of a normalized exchange relation, from their ratio.
-/
import Canon.RingTheory.ClusterAlgebra.ExchangePattern

/-!
# Normalized exchange coefficients

An exchange relation `x x' = p⁺ M⁺ + p⁻ M⁻` with coefficients in a semifield `P` is normalized if
`p⁺ ⊕ p⁻ = 1`. Its coefficients are then determined by their ratio, and every element of `P` is
such a ratio.

* `Published.Cluster.normalizedCoefficients` is the bijection between the elements of `P` and the
  normalized pairs.
* `Published.Cluster.exchangeCoefficients` are the two coefficients in the group ring `ℤP`, over
  which the exchange relation is written.

The auxiliary addition `⊕` of a semifield is written `+`.
-/

namespace Published.Cluster

open ClusterAlgebra

/-- The *normalized coefficients* of ratio `u` in a semifield `P`: the pair
`p⁺ = u / (1 ⊕ u)`, `p⁻ = 1 / (1 ⊕ u)`. It is the only pair with `p⁺ ⊕ p⁻ = 1` and `p⁺ / p⁻ = u`, so
this is a bijection between `P` and the pairs with `p⁺ ⊕ p⁻ = 1`; its inverse takes the ratio.

See more: fomin-zelevinsky-cluster-algebras-i p.18
See more: fomin-zelevinsky-cluster-algebras-ii p.4 -/
def normalizedCoefficients (P : Type*) [CoefficientSemifield P] :
    P ≃ {p : P × P // p.1 + p.2 = 1} where
  toFun u := ⟨(u / (1 + u), 1 / (1 + u)), by
    simp only [div_eq_mul_inv]
    rw [← CoefficientSemifield.add_mul, add_comm u 1, mul_inv_cancel]⟩
  invFun p := p.1.1 / p.1.2
  left_inv u := by simp
  right_inv := by
    rintro ⟨⟨p, q⟩, h⟩
    have h1 : 1 + p / q = (p + q) / q := by
      rw [div_eq_mul_inv (p + q), CoefficientSemifield.add_mul, mul_inv_cancel, add_comm,
        div_eq_mul_inv]
    rw [show p + q = 1 from h] at h1
    simp [h1]

/-- The *exchange coefficients* of a semifield `P`: the normalized coefficients
`p⁺ = u / (1 ⊕ u)` and `p⁻ = 1 / (1 ⊕ u)` of ratio `u`, as elements of the integer group ring `ℤP`.
They are the coefficients of the exchange relation `x x' = p⁺ M⁺ + p⁻ M⁻` whose coefficient in `P`
is `u`.

See more: fomin-zelevinsky-cluster-algebras-ii p.4
See more: fomin-zelevinsky-cluster-algebras-i p.18 -/
noncomputable def exchangeCoefficients {P : Type*} [CoefficientSemifield P] (u : P) :
    MonoidAlgebra ℤ P × MonoidAlgebra ℤ P :=
  ((normalizedCoefficients P u).1).map (MonoidAlgebra.of ℤ P) (MonoidAlgebra.of ℤ P)

end Published.Cluster
