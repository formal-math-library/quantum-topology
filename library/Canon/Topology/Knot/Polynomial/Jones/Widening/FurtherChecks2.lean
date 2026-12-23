import Canon.Topology.Knot.Polynomial.Jones

open LaurentPolynomial

namespace Khovanov.PlaneDiagram

variable (D : PlaneDiagram)

/-- On a diagram every resolution of which has a circle, the bracket is
`⟨D⟩ = (-A² - A⁻²) · A^n Σ_{L ⊆ I} A^{-2|L|} (-A² - A⁻²)^{c(L) - 1}` (`A = T 1`): `δ` divides the
bracket, and `⟨D⟩ / δ` is the bracket normalised at the unknot.
Catalogue: qt-con-kauffman-bracket. -/
theorem kauffmanBracket_eq_mul (h : ∀ L ∈ D.crossingFinset.powerset, 0 < D.numCircles L) :
    D.kauffmanBracket = (-T 2 - T (-2)) * (T (D.crossingFinset.card : ℤ) *
      ∑ L ∈ D.crossingFinset.powerset,
        T (-2 * (L.card : ℤ)) * (-T 2 - T (-2)) ^ (D.numCircles L - 1)) := by
  rw [kauffmanBracket, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (h L hL)
  rw [hm, Nat.add_sub_cancel_left, pow_add, pow_one,
    show (D.crossingFinset.card : ℤ) - 2 * (L.card : ℤ) =
      D.crossingFinset.card + -2 * (L.card : ℤ) by ring, T_add]
  ring

/-- `(-T 1 - T (-1)) V_D = (-1)^{n₊ + n₋} Σ_{L ⊆ I} T (n₊ - 2n₋ + |L|) (-T 1 - T (-1))^{c(L)}` on a
diagram every resolution of which has a circle: `V` times the unknot's factor is the state sum with
the full circle count, the truncation `c(L) - 1` of the definition being exact there.
Catalogue: qt-def-jones-polynomial. -/
theorem mul_jonesPolynomial (D : Khovanov.PlaneDiagram)
    (h : ∀ L ∈ D.crossingFinset.powerset, 0 < D.numCircles L) :
    (-T 1 - T (-1) : ℤ[T;T⁻¹]) * D.jonesPolynomial = (-1) ^ (D.numPos + D.numNeg) *
      ∑ L ∈ D.crossingFinset.powerset,
        T ((D.numPos : ℤ) - 2 * D.numNeg + L.card) * (-T 1 - T (-1)) ^ D.numCircles L := by
  rw [jonesPolynomial, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (h L hL)
  rw [hm, Nat.add_sub_cancel_left, pow_add, pow_one]
  ring

end Khovanov.PlaneDiagram
