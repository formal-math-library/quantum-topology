/-
Tests for the normalised Kauffman bracket of a diagram of an oriented `(m, n)`-tangle.
-/
import Canon.Tangle.NormalizedKauffmanBracket
import Canon.Tangle.KauffmanBracket.Sanity
import Canon.Lemmas.Tangle.CrossingBracketValue

/-!
# Tests for the normalised Kauffman bracket of an oriented `(m, n)`-tangle diagram

`K(D)` is `TangleB.PD.normalizedKauffmanBracket m n D o`; `q` is `LaurentPolynomial.T 1`.

* Positive and negative crossings: a crossing is positive exactly if its `0`-resolution respects
  the orientation, and negative exactly if its `1`-resolution does, so `y(D)` and `x(D)` are
  `TangleB.PD.yCount` and `TangleB.PD.xCount`; every crossing is one of the two.  The crossing
  with the strand from the lower left to the upper right in front is positive when both strands
  are directed upwards and negative when one of them is reversed; its mirror image is negative.
* `K(D)` is `TangleB.PD.normalizedBracket`, the normalised bracket for any numbers of end
  points, and `K(D) = (-1) ^ x(D) * q ^ (3 * x(D) - c) * ⟨D⟩` for a diagram with `c` crossings.
* `(1, 1)`-tangles: for a positive crossing of two strands directed upwards `K(D) = q⁻¹ ⟨D⟩`, that
  is `q⁻¹` times the two vertical arcs minus `q⁻²` times the other pairing; for a negative
  crossing it is `q` times the two vertical arcs minus `q²` times the other pairing; reversing
  one strand of the positive crossing makes it negative, and then `K(D) = -q² ⟨D⟩`.  So `K`
  tells the two crossings apart, depends on the orientation, and is not the bracket `⟨D⟩`
  itself.
* A strand pushed over another one, in the same or in the opposite direction, has the normalised
  bracket of two strands that do not cross: the pairing by two vertical arcs.
* `(0, 0)`-tangles are link diagrams: the Hopf link with two positive crossings has
  `1 + q⁻² + q⁻⁴ + q⁻⁶`, and in general `K(D)` is the unnormalised Jones polynomial of the link
  diagram with `q` replaced by `q⁻¹`.
-/

namespace TangleB

namespace NormalizedKauffmanBracketSanity

open PD Example LaurentPolynomial

/-! ### Positive and negative crossings -/

section Crossings

variable {a b : ℕ}

/-- The arc of a resolution at the end `i` of the crossing `c`: it leads to the next end
counterclockwise or clockwise. -/
theorem smooth_mk (D : PD a b) (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    D.smooth s (c, i) = (c, if D.isOver (c, i) = s c then i + 1 else i - 1) := by
  unfold smooth
  split <;> rfl

/-- A crossing is positive exactly if its `0`-resolution respects the orientation: `y(D)` is
`TangleB.PD.yCount`. -/
theorem positiveCrossings_eq_yCount (D : PD a b) (o : D.Orientation) :
    normalizedKauffmanBracket.positiveCrossings D o = D.yCount o := by
  have key : ∀ (v : ZMod 4 → Bool) (w : Bool), v 2 = !v 0 → v 3 = !v 1 →
      ((∃ i : ZMod 4, ((decide (i = 1 ∨ i = 3)) == w) = true ∧ v i = true ∧ v (i + 1) = true) ↔
        ∀ i : ZMod 4,
          v (if ((decide (i = 1 ∨ i = 3)) == w) = false then i + 1 else i - 1) = !v i) := by
    decide
  unfold normalizedKauffmanBracket.positiveCrossings yCount
  congr 1
  refine Finset.filter_congr fun c _ => ?_
  have h := key (fun i => o.out (Sum.inl (c, i))) (D.oddOver c) (o.out_opp (c, 0))
    (o.out_opp (c, 1))
  simp only [smooth_mk]
  exact h

/-- A crossing is negative exactly if its `1`-resolution respects the orientation: `x(D)` is
`TangleB.PD.xCount`. -/
theorem negativeCrossings_eq_xCount (D : PD a b) (o : D.Orientation) :
    normalizedKauffmanBracket.negativeCrossings D o = D.xCount o := by
  have key : ∀ (v : ZMod 4 → Bool) (w : Bool), v 2 = !v 0 → v 3 = !v 1 →
      ((∃ i : ZMod 4, ((decide (i = 1 ∨ i = 3)) == w) = true ∧ v i = true ∧ v (i - 1) = true) ↔
        ∀ i : ZMod 4,
          v (if ((decide (i = 1 ∨ i = 3)) == w) = true then i + 1 else i - 1) = !v i) := by
    decide
  unfold normalizedKauffmanBracket.negativeCrossings xCount
  congr 1
  refine Finset.filter_congr fun c _ => ?_
  have h := key (fun i => o.out (Sum.inl (c, i))) (D.oddOver c) (o.out_opp (c, 0))
    (o.out_opp (c, 1))
  simp only [smooth_mk]
  exact h

/-- Every crossing of an oriented diagram is either positive or negative. -/
theorem negativeCrossings_add_positiveCrossings (D : PD a b) (o : D.Orientation) :
    normalizedKauffmanBracket.negativeCrossings D o +
      normalizedKauffmanBracket.positiveCrossings D o = D.numCrossings := by
  rw [negativeCrossings_eq_xCount, positiveCrossings_eq_yCount]
  exact PD.xCount_add_yCount D o

/-- The crossing with the strand from the lower left to the upper right in front is positive
when both strands are directed upwards, and negative when one of the two is reversed; its mirror
image, with both strands directed upwards, is negative. -/
theorem crossings_crossing :
    normalizedKauffmanBracket.positiveCrossings (crossing true) (crossingOrient true true) = 1 ∧
      normalizedKauffmanBracket.negativeCrossings (crossing true) (crossingOrient true true) = 0 ∧
      normalizedKauffmanBracket.positiveCrossings (crossing true) (crossingOrient true false) = 0 ∧
      normalizedKauffmanBracket.negativeCrossings (crossing true) (crossingOrient true false) = 1 ∧
      normalizedKauffmanBracket.positiveCrossings (crossing false) (crossingOrient false true) = 0 ∧
      normalizedKauffmanBracket.negativeCrossings (crossing false) (crossingOrient false true) =
        1 := by
  decide

end Crossings

/-! ### The formula -/

/-- The normalised Kauffman bracket of a diagram of an `(m, n)`-tangle is the normalised bracket
`TangleB.PD.normalizedBracket` of a diagram with `2 n` bottom and `2 m` top end points. -/
theorem normalizedKauffmanBracket_eq (m n : ℕ) (D : PD (2 * n) (2 * m)) (o : D.Orientation) :
    normalizedKauffmanBracket m n D o = D.normalizedBracket o := by
  unfold normalizedKauffmanBracket normalizedBracket
  rw [negativeCrossings_eq_xCount, positiveCrossings_eq_yCount]

/-- `K(D) = (-1) ^ x(D) * q ^ (2 * x(D) - y(D)) * ⟨D⟩`, coefficient by coefficient. -/
theorem normalizedKauffmanBracket_apply (m n : ℕ) (D : PD (2 * n) (2 * m)) (o : D.Orientation)
    (τ : TemperleyLiebB.Diagram (2 * n) (2 * m)) :
    normalizedKauffmanBracket m n D o τ =
      (-1 : LaurentPolynomial ℤ) ^ D.xCount o * T (2 * (D.xCount o : ℤ) - D.yCount o) *
        D.bracket τ :=
  (normalizedKauffmanBracket_eq m n D o).symm ▸ PD.normalizedBracket_apply D o τ

/-- Every crossing is counted by exactly one of `x(D)` and `y(D)`, so for a diagram with `c`
crossings `K(D) = (-1) ^ x(D) * q ^ (3 * x(D) - c) * ⟨D⟩`. -/
theorem normalizedKauffmanBracket_eq_of_numCrossings (m n : ℕ) (D : PD (2 * n) (2 * m))
    (o : D.Orientation) :
    D.xCount o + D.yCount o = D.numCrossings ∧
      normalizedKauffmanBracket m n D o =
        ((-1 : LaurentPolynomial ℤ) ^ D.xCount o * T (3 * (D.xCount o : ℤ) - D.numCrossings)) •
          D.bracket :=
  ⟨PD.xCount_add_yCount D o,
    (normalizedKauffmanBracket_eq m n D o).trans (PD.normalizedBracket_eq_of_xCount D o).2⟩

/-! ### One crossing -/

/-- For a positive crossing of two strands directed upwards, `K(D) = q⁻¹ ⟨D⟩`. -/
theorem normalizedKauffmanBracket_crossing_true :
    normalizedKauffmanBracket 1 1 (crossing true) (crossingOrient true true) =
      (T (-1) : LaurentPolynomial ℤ) • (crossing true).bracket :=
  (normalizedKauffmanBracket_eq 1 1 _ _).trans PD.normalizedBracket_crossing_true

/-- The normalised bracket of a positive crossing of two strands directed upwards is `q⁻¹` times
the two vertical arcs minus `q⁻²` times the other pairing; for a negative crossing it is `q` times
the two vertical arcs minus `q²` times the other pairing. -/
theorem normalizedKauffmanBracket_crossing :
    normalizedKauffmanBracket 1 1 (crossing true) (crossingOrient true true) one22 = T (-1) ∧
      normalizedKauffmanBracket 1 1 (crossing true) (crossingOrient true true) cupCap = -T (-2) ∧
      normalizedKauffmanBracket 1 1 (crossing false) (crossingOrient false true) one22 = T 1 ∧
      normalizedKauffmanBracket 1 1 (crossing false) (crossingOrient false true) cupCap = -T 2 := by
  simp only [normalizedKauffmanBracket_eq]
  exact PD.normalizedBracket_crossing

/-- The normalised bracket tells a positive crossing from a negative one. -/
theorem normalizedKauffmanBracket_crossing_true_ne_false :
    normalizedKauffmanBracket 1 1 (crossing true) (crossingOrient true true) one22 ≠
      normalizedKauffmanBracket 1 1 (crossing false) (crossingOrient false true) one22 := by
  rw [normalizedKauffmanBracket_crossing.1, normalizedKauffmanBracket_crossing.2.2.1]
  exact fun h => PD.T_neg_one_ne.2 h.symm

/-- With one of the two strands reversed, the crossing with the strand from the lower left to
the upper right in front is negative, and `K(D) = -q² ⟨D⟩`. -/
theorem normalizedKauffmanBracket_crossing_true_reversed :
    normalizedKauffmanBracket 1 1 (crossing true) (crossingOrient true false) =
      (-T 2 : LaurentPolynomial ℤ) • (crossing true).bracket := by
  unfold normalizedKauffmanBracket
  rw [crossings_crossing.2.2.2.1, crossings_crossing.2.2.1]
  norm_num

/-- The normalised bracket depends on the orientation: with one of the two strands reversed, the
crossing with the strand from the lower left to the upper right in front is negative, and the
coefficient of the two vertical arcs is `-q²` instead of `q⁻¹`. -/
theorem normalizedKauffmanBracket_crossing_reversed :
    normalizedKauffmanBracket 1 1 (crossing true) (crossingOrient true false) one22 = -T 2 := by
  rw [normalizedKauffmanBracket_apply, PD.count_crossing.2.2.2.2.1,
    show (crossing true).yCount (crossingOrient true false) = 0 from by decide,
    PD.bracket_crossing_true.1]
  have e : (2 * ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = 2 := by norm_num
  rw [e, pow_one, mul_one, neg_one_mul]

/-- The normalised bracket is not the bracket: for a positive crossing the coefficients of the
two vertical arcs are `q⁻¹` and `1`. -/
theorem normalizedKauffmanBracket_crossing_ne_bracket :
    normalizedKauffmanBracket 1 1 (crossing true) (crossingOrient true true) one22 ≠
      (crossing true).bracket one22 := by
  rw [normalizedKauffmanBracket_crossing.1, PD.bracket_crossing_true.1]
  exact PD.T_neg_one_ne.1

/-! ### Invariance under the second move -/

/-- Pushing a strand over another one that runs in the same direction does not change the
normalised bracket: it is the pairing by two vertical arcs. -/
theorem normalizedKauffmanBracket_bigon :
    normalizedKauffmanBracket 1 1 bigon bigonUp one22 = 1 ∧
      normalizedKauffmanBracket 1 1 bigon bigonUp cupCap = 0 := by
  simp only [normalizedKauffmanBracket_eq]
  exact PD.normalizedBracket_bigon

/-- The same for two strands that run in opposite directions. -/
theorem normalizedKauffmanBracket_bigonUpDown :
    normalizedKauffmanBracket 1 1 bigon bigonUpDown one22 = 1 ∧
      normalizedKauffmanBracket 1 1 bigon bigonUpDown cupCap = 0 := by
  simp only [normalizedKauffmanBracket_eq]
  exact PD.normalizedBracket_bigonUpDown

/-! ### Link diagrams -/

/-- The normalised bracket of the diagram of the Hopf link with two positive crossings, a
`(0, 0)`-tangle, is `1 + q⁻² + q⁻⁴ + q⁻⁶`. -/
theorem normalizedKauffmanBracket_hopf :
    normalizedKauffmanBracket 0 0 hopf hopfUp empty00 = 1 + T (-2) + T (-4) + T (-6) := by
  rw [normalizedKauffmanBracket_eq]
  exact PD.normalizedBracket_hopf

/-- The normalised bracket of an oriented diagram of a `(0, 0)`-tangle is the unnormalised Jones
polynomial of its link diagram with `q` replaced by `q⁻¹`, as the coefficient of the empty
pairing. -/
theorem normalizedKauffmanBracket_eq_invert_unnormalizedJones (D : PD (2 * 0) (2 * 0))
    (o : D.Orientation) :
    normalizedKauffmanBracket 0 0 D o =
      Finsupp.single empty00
        (invert (LinkPoly.unnormalizedJones (PD.toLinkCode D) (PD.Orientation.toLinkCode o))) :=
  (normalizedKauffmanBracket_eq 0 0 D o).trans
    (PD.normalizedBracket_eq_invert_unnormalizedJones D o)

end NormalizedKauffmanBracketSanity

end TangleB
