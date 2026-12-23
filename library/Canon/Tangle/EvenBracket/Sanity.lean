/-
Tests for the bracket of a diagram of an `(m, n)`-tangle.
-/
import Canon.Tangle.EvenBracket
import Canon.Tangle.KauffmanBracket.Sanity

/-!
# Tests for the bracket of a diagram of an `(m, n)`-tangle

The bracket is computed on the example codes of `Canon.Lemmas.Tangle.ExampleCodes` with an even
number of end points on both lines: a crossing and two strands that cross twice (`m = n = 1`),
vertical strands (`m = n`), and the Hopf link and disjoint circles (`m = n = 0`).
-/

namespace TangleB

namespace PD

open Example LaurentPolynomial

/-! ### Morphisms of the Temperley–Lieb category between small objects -/

/-- The identity of the object `1`: the crossingless pairing of `2` bottom and `2` top points by
two vertical arcs. -/
def idOne : TemperleyLiebB.Diagram (2 * 1) (2 * 1) :=
  ⟨TemperleyLiebB.idPartner 2, by decide⟩

/-- The other crossingless pairing of `2` bottom and `2` top points: an arc joining the two bottom
points and an arc joining the two top points. -/
def turnOne : TemperleyLiebB.Diagram (2 * 1) (2 * 1) :=
  ⟨Sum.map (Equiv.swap 0 1) (Equiv.swap 0 1), by decide⟩

/-- The identity of the object `0`: the empty pairing of no points. -/
def idZero : TemperleyLiebB.Diagram (2 * 0) (2 * 0) :=
  ⟨id, by decide⟩

/-! ### The state sum -/

/-- The bracket of a diagram of an `(m, n)`-tangle is the bracket of its code. -/
theorem kauffmanBracket_eq_bracket (m n : ℕ) (D : PD (2 * n) (2 * m)) :
    kauffmanBracket m n D = D.bracket :=
  rfl

/-- The coefficient of a crossingless pairing `τ` in the bracket of a diagram of an
`(m, n)`-tangle: every resolution whose arcs pair the end points as `τ` does contributes `-q⁻¹` to
the number of its `1`-resolutions, times `q + q⁻¹` for each of its closed curves. -/
theorem kauffmanBracket_apply (m n : ℕ) (D : PD (2 * n) (2 * m))
    (τ : TemperleyLiebB.Diagram (2 * n) (2 * m)) :
    kauffmanBracket m n D τ = ∑ s ∈ Finset.univ.filter (fun s : D.State => D.partner s = τ.1),
      (-T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
        (T 1 + T (-1)) ^ D.numCircles s :=
  bracket_apply D τ

/-- For a diagram with `k` crossings the sum has `2 ^ k` terms, one for each resolution, and none
of them is left out: every resolution is a flat tangle, so its arcs pair the end points without
crossing, and it enters with the weight `(-q⁻¹) ^ #(s)` times `q + q⁻¹` for each closed curve. -/
theorem kauffmanBracket_eq_sum (m n : ℕ) (D : PD (2 * n) (2 * m)) :
    Fintype.card D.State = 2 ^ D.numCrossings ∧
      kauffmanBracket m n D = ∑ s : D.State,
        Finsupp.single (D.pairing s (isDiagram_partner_of_code D s))
          ((-T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
            (T 1 + T (-1)) ^ D.numCircles s) :=
  ⟨card_state D, bracket_eq_sum D⟩

/-! ### Values -/

/-- The bracket of a crossing is its `0`-resolution minus `q⁻¹` times its `1`-resolution.  For
the crossing with the strand from the lower left to the upper right in front these are the two
vertical arcs and the pairing of the two bottom points and of the two top points; for the other
crossing they change their roles. -/
theorem kauffmanBracket_crossing :
    kauffmanBracket 1 1 (crossing true) =
        Finsupp.single idOne 1 - Finsupp.single turnOne (T (-1)) ∧
      kauffmanBracket 1 1 (crossing false) =
        Finsupp.single turnOne 1 - Finsupp.single idOne (T (-1)) := by
  have hne : one22 ≠ cupCap := by decide
  change kauffmanBracket 1 1 (crossing true) =
        Finsupp.single one22 1 - Finsupp.single cupCap (T (-1)) ∧
      kauffmanBracket 1 1 (crossing false) =
        Finsupp.single cupCap 1 - Finsupp.single one22 (T (-1))
  constructor
  · refine Finsupp.ext fun τ => ?_
    rcases diagram22_cases τ with rfl | rfl
    · rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, sub_zero]
      exact bracket_crossing_true.1
    · rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, zero_sub]
      exact bracket_crossing_true.2
  · refine Finsupp.ext fun τ => ?_
    rcases diagram22_cases τ with rfl | rfl
    · rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, zero_sub]
      exact bracket_crossing_false.1
    · rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, sub_zero]
      exact bracket_crossing_false.2

/-- The bracket of the diagram of `2 * n` vertical strands, a diagram of an `(n, n)`-tangle, is
the identity morphism of the object `n`: the pairing of each bottom point with the top point above
it. -/
theorem kauffmanBracket_strands (n : ℕ) (τ : TemperleyLiebB.Diagram (2 * n) (2 * n)) :
    kauffmanBracket n n (strands (2 * n)) τ =
      if τ.1 = TemperleyLiebB.idPartner (2 * n) then 1 else 0 :=
  bracket_strands (2 * n) τ

/-- The bracket of two strands that cross twice, one of them in front at both crossings, is
`-q⁻¹` times the two vertical arcs: the three resolutions that join the two bottom points
cancel. -/
theorem kauffmanBracket_bigon :
    kauffmanBracket 1 1 bigon idOne = -T (-1) ∧ kauffmanBracket 1 1 bigon turnOne = 0 :=
  bracket_bigon

/-- A closed curve without crossings is an endomorphism of the object `0` with the value
`q + q⁻¹`: the bracket of `k` disjoint closed curves is `(q + q⁻¹) ^ k`. -/
theorem kauffmanBracket_circles (k : ℕ) :
    kauffmanBracket 0 0 (circles k) idZero = (T 1 + T (-1)) ^ k :=
  bracket_circles k

/-- The bracket of the diagram of the Hopf link with two crossings is `q² + 1 + q⁻² + q⁻⁴`. -/
theorem kauffmanBracket_hopf : kauffmanBracket 0 0 hopf idZero = T 2 + 1 + T (-2) + T (-4) :=
  bracket_hopf

/-- A closed component without crossings multiplies the bracket by `q + q⁻¹`. -/
theorem kauffmanBracket_loops_add (m n : ℕ) (D : PD (2 * n) (2 * m)) (k : ℕ) :
    kauffmanBracket m n { D with loops := D.loops + k } =
      (T 1 + T (-1) : LaurentPolynomial ℤ) ^ k • kauffmanBracket m n D :=
  bracket_loops_add D k

/-! ### Link diagrams -/

/-- For a diagram without end points, a diagram of a `(0, 0)`-tangle, the bracket is the Kauffman
bracket of the link diagram in the variable `q`, with `q` replaced by `q⁻¹`, times the empty
pairing: a `1`-resolution has the weight `-q⁻¹` here and `-q` there. -/
theorem kauffmanBracket_eq_invert_qBracket (D : PD 0 0) :
    kauffmanBracket 0 0 D = Finsupp.single idZero (invert (LinkPoly.qBracket D.toLinkCode)) :=
  bracket_eq_invert_qBracket D

end PD

end TangleB
