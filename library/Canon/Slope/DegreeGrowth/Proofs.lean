/-
Extreme degrees of the coloured Jones polynomials of adequate diagrams: proof.
-/
import Canon.Slope.DegreeGrowth.Statements
import Canon.Lemmas.LinkPoly.ColoredJonesAdequate
import Canon.Lemmas.LinkPoly.ColoredJonesIntegral

/-!
# Degrees of the coloured Jones polynomials of adequate diagrams: proof

The coloured Jones polynomial `J(n)` of a diagram `D` is, up to a sign and a power of `A`, the
Kauffman bracket of the combination `S_{n-1}(D)` of blackboard cables of `D`.  Among these cables
the one with `n - 1` copies of every component has the largest number of crossings plus twice
the number of circles of the all-`A` state, namely `c (n - 1) ^ 2 + 2 (n - 1) v_A`; this bounds
the exponents of the bracket of `S_{n-1}(D)`, and the coefficient at this exponent is that of the
bracket of the full cable.  It does not vanish when `D` is `A`-adequate, because the cables of an
`A`-adequate diagram are `A`-adequate, and it vanishes for `n ≥ 3` when the planar diagram `D` is
not `A`-adequate.  The statements on the highest power of `q` follow by passing to the mirror
image.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- **Degrees of the coloured Jones polynomials of adequate diagrams.**  Let `D` be an oriented
planar link diagram with `c₊` positive and `c₋` negative crossings and `v_A`, `v_B` circles in
its all-`A` and all-`B` states.  If `D` is `A`-adequate, no reduced coloured Jones polynomial
`J(n)` vanishes and the lowest power of `q` in `J(n)` differs from `-c₋ / 2 * n ^ 2` by at most a
constant times `n`; if `D` is `B`-adequate, no `J(n)` vanishes and the highest power of `q`
differs from `c₊ / 2 * n ^ 2` by at most a constant times `n`.  If `D` has one component, no
`J(n)` vanishes, every `J(n)` is a Laurent polynomial in `q` with integer coefficients, and the
lowest and the highest power of `q`, shifted by `(n - 1) / 2`, which are the lowest and the
highest power of `q` in the unreduced coloured Jones polynomial, are bounded
by the quadratic polynomials of Kalfagianni and Tran in `n`, with equality for all `n` when `D`
is `A`-adequate, respectively `B`-adequate, and equality for a single `n ≥ 3` forces this
adequacy.

Route: the proof of Lemma 6 of Futer, Kalfagianni and Purcell, carried through for all three
parts of the statement.  The degrees of `J(n)` are read off the Kauffman bracket of
`S_{n-1}(D)` (`LinkPoly.coloredJones_eq_sign_mul_T_mul_multiBracket`,
`LinkPoly.qDegree_coloredJonesRatio_of_multiBracket`).  Lemma 5.4 of Lickorish, the bound
`c + 2 v_A` on the exponents of the bracket, attained for an `A`-adequate diagram, is
`LinkPoly.supportedIn_kauffmanBracket` (on `StateSum.stateSum_supportedIn`) and
`Diagram.PD.coeff_kauffmanBracket_top_ne_zero` (on `StateSum.coeff_stateSum_top`).  The facts on
the cable `D^m` quoted in the proof of Lemma 6 are `Diagram.PD.dartCircle_cable_ne` (it is
`A`-adequate), `Diagram.PD.numCrossings_cable_const` (it has `m ^ 2 * c` crossings) and
`Diagram.PD.numCircles_cable_const` (its all-`A` state has `m * v_A` circles).  Equation (3) of
that paper, that `S_n(D)` is `D^n` plus lower cablings, is
`LinkPoly.coeff_multiBracket_chebyshevS_top` and
`LinkPoly.coeff_multiBracket_chebyshevS_eq_zero_of_lt`, and that the lower cablings have brackets
of lower degree is `Diagram.PD.numCrossings_cable_add_lt` and
`Diagram.PD.numCrossings_cable_add_le`.  The passage to the mirror image for the `B`-adequate
case is `LinkPoly.coeff_multiBracket_chebyshevS_mirror` (on `Diagram.PD.cable_mirror`) with
`Diagram.PD.isAAdequate_mirror`.  Lemma 3.6 of Kalfagianni and Tran is given there without
proof, as a summary of Lemma 5.4 of Lickorish, Proposition 2.1 of Lê and Theorem 3.1 of
Kalfagianni and Lee; here its inequalities for every knot diagram are
`LinkPoly.coeff_multiBracket_chebyshevS_eq_zero_of_top_lt`, its equalities for adequate diagrams
are `LinkPoly.coeff_multiBracket_chebyshevS_top_ne_zero`, its converse for one `n ≥ 3` is
`LinkPoly.coeff_multiBracket_chebyshevS_top_eq_zero`, and that `J(n)` does not vanish for a knot
diagram is `LinkPoly.multiBracket_chebyshevS_ne_zero` with
`Diagram.PD.numComponents_cable_const`.  That `J(n)` is then a Laurent polynomial in `q` with
integer coefficients is `LinkPoly.exists_coloredJonesRatio_eq_toRatFunc`.
Departures: (1) cabling is componentwise, so the lower cablings are the cables `D.cable m` with
numbers of copies `m i ≤ N` of the parity of `N`, and the bound for them is not quoted but
proved: the circles of the all-`A` state of such a cable are followed inside the cable with `N`
copies of every component, where they return to the copies that are kept after crossing the
removed ones (`StateCircles.Cable.first_return`, `Equiv.Perm.card_cycles_le_of_first_return`,
`StateCircles.Cable.card_cycles_weighted_le`).  (2) The converse is not quoted from Kalfagianni
and Lee but proved by another argument: a loop of the all-`A` state graph of
`D` gives loops of the state graph of the cable with `k ≥ 2` copies, the loops of a cable of a
diagram of genus zero split its circles simultaneously (`StateCircles.Cable.numCircles_loops`,
`StateCircles.Cable.numCircles_insert_of_base_loop`), and so the states that contribute to the top
coefficient cancel in pairs (`StateSum.coeff_stateSum_top_eq_zero`,
`Diagram.PD.coeff_kauffmanBracket_cable_top_eq_zero`); that the code is planar
(`Diagram.PD.isPlanar`) is used here and in (5) only.  (3) That `J(n)` does not vanish for a
knot diagram is proved by evaluating the brackets at `A = -1`, where the cable with `k` copies
takes the value `(-2) ^ k` (`LinkPoly.bracketAt_neg_one`) and the Chebyshev polynomial `S_N`
does not vanish at `-2`.
(4) The circles of the cable are counted on a model of the cable by darts
(`StateCircles.Cable.card_cycles`, `StateCircles.Cable.not_circleSetoid_pairB`), identified with
the code of the cable by `Diagram.PD.cableEquiv`.  (5) That `J(n)` of a knot is a Laurent
polynomial in `q` with integer coefficients is taken for granted in both sources; here it is
proved, through the Temperley–Lieb algebra.  The cable of `D` with `k` copies is cut open along
the copies of one arc (`Diagram.PD.cableCutOpen`), which gives a planar tangle code
(`Diagram.PD.IsPlanar.cableCutOpen`) whose Kauffman bracket `W k` in the Temperley–Lieb category
(`TangleB.RawPD.kauffmanSumAt`) closes up to the bracket of the cable
(`Diagram.PD.closedSumAt_cutCable_swap`, `TangleB.RawPD.markovTrace_kauffmanSumAt`).  A cap
on two neighbouring copies of the cut cable with `k + 2` copies can be removed together with the two
copies (`StateCircles.Cable.stateSumAt_cutEdge_cap`,
`Diagram.PD.closedSumAt_cutCable_cap`): the two capped copies pass through every crossing
they meet by the second Reidemeister move for state sums (`StateCircles.stateSumAt_bigon`,
`StateCircles.stateSumAt_ladder`), for a knot they run
once around the diagram (`Diagram.PD.sameCycle_baseStrandPerm`,
`StateCircles.Cable.exists_strand_period`), and what is left is the cable with `k` copies
(`StateCircles.stateSumAt_subdiagram`, `StateCircles.Cable.exists_passes_embed`).  The pairing of
Temperley–Lieb diagrams with the ways of closing them up is nondegenerate at the loop value
`-A ^ 2 - A ^ (-2)` (`TemperleyLiebB.eq_of_pairSum_eq`), so cups and caps slide through the family
`W` (`TemperleyLiebB.compose_cupAt_eq_of_pairSum`, `TemperleyLiebB.compose_capAt_eq_of_pairSum`),
and then the Jones–Wenzl elements show that the bracket of `S_N(D)` is a Laurent polynomial
times the bracket of `S_N(O)` (`TemperleyLiebB.trace_jonesWenzl`,
`LinkPoly.multiBracket_chebyshevS_of_slides`,
`LinkPoly.exists_multiBracket_chebyshevS_eq_mul_eval`; the diagram without crossings is
`LinkPoly.multiBracket_eq_eval_of_numCrossings_eq_zero`).  The exponents of the two brackets lie
in classes modulo `4` that make the quotient, with the factor of the writhe, a Laurent polynomial
in `A ^ 4` (`LinkPoly.mem_gradeBy_of_multiBracket_chebyshevS_eq`,
`LinkPoly.exists_coloredJonesRatio_eq_toRatFunc_of_eq_mul_eval`).  (6) The sentence of the
statement on the unreduced polynomial, the passage between the two normalisations, is
`LinkPoly.minQDegree_coloredJonesRatio` and `LinkPoly.maxQDegree_coloredJonesRatio`. -/
theorem qDegree_coloredJonesRatio_of_adequate_proved (D : Diagram.PD) (o : D.Orientation)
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
        D.IsBAdequate)) := by
  obtain ⟨hA, hB, hK⟩ :=
    qDegree_coloredJonesRatio_of_isAdequate D o D.isPlanar cp cm vA vB hcp hcm hvA hvB
  refine ⟨hA, hB, fun h1 => ?_⟩
  obtain ⟨h0, rest⟩ := hK h1
  refine ⟨fun n hn => ⟨h0 n hn, exists_coloredJonesRatio_eq_toRatFunc D.isPlanar h1 o hn⟩,
    fun n hn => ?_, rest⟩
  have hne : coloredJones D o n ≠ 0 := (coloredJonesRatio_ne_zero_iff D o hn).1 (h0 n hn)
  rw [minQDegree_coloredJonesRatio D o hn hne, maxQDegree_coloredJonesRatio D o hn hne]
  constructor <;> ring

end LinkPoly
