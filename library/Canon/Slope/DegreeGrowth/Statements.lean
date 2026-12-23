/-
Extreme degrees of the coloured Jones polynomials of adequate diagrams.
-/
import Canon.LinkPoly.ColoredJonesRatio
import Canon.Diagram.Adequate

/-!
# Degrees of the coloured Jones polynomials of adequate diagrams

For an `A`-adequate diagram the lowest power of `q` in the reduced coloured Jones polynomial
`J(n)` is quadratic in `n` up to a linear error, with leading coefficient minus half the number of
negative crossings; for a knot diagram it is given exactly by the crossings and the circles of the
all-`A` state.  The `B`-adequate diagrams and the highest power of `q` behave in the mirror way.
For a knot diagram `J(n)` is a Laurent polynomial in `q` with integer coefficients.
-/

namespace LinkPoly

/-- Degrees of the reduced coloured Jones polynomials `J(n)` of an oriented link diagram `D` with
`c₊` positive and `c₋` negative crossings, `c` crossings in all, and `v_A`, `v_B` circles in its
all-`A` and all-`B` states; `j*(n)` and `j(n)` are the lowest and the highest power of
`q = A ^ (-4)` in `J(n)`.

* If `D` is `A`-adequate, then `J(n) ≠ 0` and `|j*(n) + c₋ / 2 * n ^ 2| ≤ C * n` for all `n ≥ 1`,
  for some constant `C`.
* If `D` is `B`-adequate, then `J(n) ≠ 0` and `|j(n) - c₊ / 2 * n ^ 2| ≤ C * n` for all `n ≥ 1`,
  for some constant `C`.
* If `D` has one component, then for all `n ≥ 1` the function `J(n)` is not zero and is a
  Laurent polynomial in `q` with integer coefficients, that is, a Laurent polynomial `g` in `A`
  with integer coefficients in which only powers `A ^ k` with `k` divisible by `4` occur; the
  numbers `j*(n) - (n - 1) / 2` and `j(n) + (n - 1) / 2` are the lowest and the highest power of
  `q` in the unreduced coloured Jones polynomial, which is `J(n)` times the quantum integer of
  `n`, its value on the unknot; and
  `2 * (j*(n) - (n - 1) / 2) ≥ -c₋ * n ^ 2 + (c - v_A) * n + v_A - c₊` for all `n ≥ 1`, with
  equality for all `n ≥ 1` if `D` is `A`-adequate, while equality for a single `n ≥ 3` forces `D`
  to be `A`-adequate; likewise
  `2 * (j(n) + (n - 1) / 2) ≤ c₊ * n ^ 2 + (v_B - c) * n + c₋ - v_B` for all `n ≥ 1`, with equality
  for all `n ≥ 1` if `D` is `B`-adequate, while equality for a single `n ≥ 3` forces `D` to be
  `B`-adequate.

Catalogue: qt-lem-degree-growth-of-colored-jones-for-adequate-diagrams
Convention: for a diagram with `c` components `J(n)` is the displayed quotient times the sign `(-1) ^ ((n - 1) * (c - 1))`, as `LinkPoly.coloredJones` is normalised; the sign is `1` for a knot and changes neither the non-vanishing nor the degrees in the two parts for links
First proved or stated (we believe): Lê (2006), The colored Jones polynomial and the A-polynomial of knots [bounds, alternating knots]; Futer, Kalfagianni, Purcell (2011), Slopes and colored Jones polynomials of adequate knots [adequate link diagrams]; Kalfagianni, Lee (2014), On the degree of the colored Jones polynomial [converse]. -/
theorem qDegree_coloredJonesRatio_of_adequate (D : Diagram.PD) (o : D.Orientation)
    (cp cm vA vB : ℕ)
    (hcp : cp = (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card)
    (hcm : cm = (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (hvA : vA = D.numCircles fun _ : Fin D.numCrossings => false)
    (hvB : vB = D.numCircles fun _ : Fin D.numCrossings => true) :
    (D.IsAAdequate → (∀ n : ℕ, 1 ≤ n → coloredJonesRatio D o n ≠ 0) ∧
      ∃ C : ℚ, ∀ n : ℕ, 1 ≤ n →
        |minQDegree (coloredJonesRatio D o n) + (cm : ℚ) / 2 * (n : ℚ) ^ 2| ≤ C * n) ∧
    (D.IsBAdequate → (∀ n : ℕ, 1 ≤ n → coloredJonesRatio D o n ≠ 0) ∧
      ∃ C : ℚ, ∀ n : ℕ, 1 ≤ n →
        |maxQDegree (coloredJonesRatio D o n) - (cp : ℚ) / 2 * (n : ℚ) ^ 2| ≤ C * n) ∧
    (D.numComponentsB = 1 →
      (∀ n : ℕ, 1 ≤ n → coloredJonesRatio D o n ≠ 0 ∧
        ∃ g : LaurentPolynomial ℤ, coloredJonesRatio D o n = toRatFunc g ∧
          ∀ k : ℤ, g.coeff k ≠ 0 → 4 ∣ k) ∧
      (∀ n : ℕ, 1 ≤ n →
        minQDegree (toRatFunc (coloredJones D o n)) =
          minQDegree (coloredJonesRatio D o n) - ((n : ℚ) - 1) / 2 ∧
        maxQDegree (toRatFunc (coloredJones D o n)) =
          maxQDegree (coloredJonesRatio D o n) + ((n : ℚ) - 1) / 2) ∧
      (∀ n : ℕ, 1 ≤ n →
        -(cm : ℚ) * (n : ℚ) ^ 2 + ((D.numCrossings : ℚ) - vA) * n + vA - cp ≤
          2 * (minQDegree (coloredJonesRatio D o n) - ((n : ℚ) - 1) / 2)) ∧
      (D.IsAAdequate → ∀ n : ℕ, 1 ≤ n →
        2 * (minQDegree (coloredJonesRatio D o n) - ((n : ℚ) - 1) / 2) =
          -(cm : ℚ) * (n : ℚ) ^ 2 + ((D.numCrossings : ℚ) - vA) * n + vA - cp) ∧
      (∀ n : ℕ, 3 ≤ n →
        2 * (minQDegree (coloredJonesRatio D o n) - ((n : ℚ) - 1) / 2) =
          -(cm : ℚ) * (n : ℚ) ^ 2 + ((D.numCrossings : ℚ) - vA) * n + vA - cp →
        D.IsAAdequate) ∧
      (∀ n : ℕ, 1 ≤ n →
        2 * (maxQDegree (coloredJonesRatio D o n) + ((n : ℚ) - 1) / 2) ≤
          (cp : ℚ) * (n : ℚ) ^ 2 + ((vB : ℚ) - D.numCrossings) * n + cm - vB) ∧
      (D.IsBAdequate → ∀ n : ℕ, 1 ≤ n →
        2 * (maxQDegree (coloredJonesRatio D o n) + ((n : ℚ) - 1) / 2) =
          (cp : ℚ) * (n : ℚ) ^ 2 + ((vB : ℚ) - D.numCrossings) * n + cm - vB) ∧
      (∀ n : ℕ, 3 ≤ n →
        2 * (maxQDegree (coloredJonesRatio D o n) + ((n : ℚ) - 1) / 2) =
          (cp : ℚ) * (n : ℚ) ^ 2 + ((vB : ℚ) - D.numCrossings) * n + cm - vB →
        D.IsBAdequate)) := sorry

end LinkPoly
