import Canon.Skein.TQFT.ColouringBasisVector.VertexDiagram

namespace ColouringBasisVectorVertexSanity

open Spider Spider.CrossinglessMatching

/-- The count at the labels `5, 3, 4`: `(5 + 3 − 4)/2 = 2` arcs join the groups `a`
and `b`, `(5 + 4 − 3)/2 = 3` the groups `a` and `c`, `(3 + 4 − 5)/2 = 1` the groups `b` and `c`;
together they use `5`, `3`, `4` strands.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.
Catalogue: qt-con-colouring-basis-vector. -/
theorem vertexArcCounts_five_three_four :
    vertexArcCounts 5 3 4 = (2, 3, 1) ∧ 2 + 3 = 5 ∧ 2 + 1 = 3 ∧ 3 + 1 = 4 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [vertexArcCounts]

/-- The diagram at `5, 3, 4`, on the twelve points `0, …, 11` (group `a` is `0, …, 4`, group `b`
is `5, 6, 7`, group `c` is `8, …, 11`).
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.
Catalogue: qt-con-colouring-basis-vector. -/
def vertexFiveThreeFour : CrossinglessMatching ([5, 3, 4] : List ℕ).sum :=
  vertexMatching 5 3 4 (by norm_num) (by norm_num) (by norm_num) ⟨6, rfl⟩

/-- At `5, 3, 4` the diagram joins exactly two points of group `a` to group `b`, three points of
group `a` to group `c`, and one point of group `b` to group `c`, counted on the computed partners,
and these are the three arc counts of `vertexArcCounts`. A reading that gave the count
`(a + b − c)/2` to the pair `a, c` fails here.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.
Catalogue: qt-con-colouring-basis-vector. -/
theorem vertexFiveThreeFour_arcs :
    (Finset.univ.filter fun i : Fin 12 =>
        (i : ℕ) < 5 ∧ 5 ≤ vertexPartner 5 3 4 i ∧ vertexPartner 5 3 4 i < 8).card =
        (vertexArcCounts 5 3 4).1 ∧
      (Finset.univ.filter fun i : Fin 12 =>
        (i : ℕ) < 5 ∧ 8 ≤ vertexPartner 5 3 4 i).card = (vertexArcCounts 5 3 4).2.1 ∧
      (Finset.univ.filter fun i : Fin 12 =>
        5 ≤ (i : ℕ) ∧ (i : ℕ) < 8 ∧ 8 ≤ vertexPartner 5 3 4 i).card =
        (vertexArcCounts 5 3 4).2.2 ∧
      (Finset.univ.filter fun i : Fin 12 =>
        (i : ℕ) < 5 ∧ vertexPartner 5 3 4 i < 5 ∨
        5 ≤ (i : ℕ) ∧ (i : ℕ) < 8 ∧ 5 ≤ vertexPartner 5 3 4 i ∧ vertexPartner 5 3 4 i < 8 ∨
        8 ≤ (i : ℕ) ∧ 8 ≤ vertexPartner 5 3 4 i).card = 0 := by
  decide

/-- At `5, 3, 4` the computed partners: point `0` (first of group `a`) meets point `11` (last of
group `c`), point `4` (last of group `a`) meets point `5` (first of group `b`), point `7` (last of
group `b`) meets point `8` (first of group `c`); and the partner of the partner is the point.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.
Catalogue: qt-con-colouring-basis-vector. -/
theorem vertexFiveThreeFour_partner :
    (vertexFiveThreeFour.partner ⟨0, by decide⟩ : ℕ) = 11 ∧
      (vertexFiveThreeFour.partner ⟨4, by decide⟩ : ℕ) = 5 ∧
      (vertexFiveThreeFour.partner ⟨7, by decide⟩ : ℕ) = 8 ∧
      ∀ i : Fin 12, vertexPartner 5 3 4 (vertexPartner 5 3 4 i) = i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- At `5, 3, 4` the diagram is clasped: no arc turns back into its own group.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.
Catalogue: qt-con-colouring-basis-vector. -/
theorem vertexFiveThreeFour_isClasped : vertexFiveThreeFour.IsClasped [5, 3, 4] :=
  vertexMatching_isClasped _ _ _ _

/-- At `2, 2, 2` one arc joins each pair of groups (six points, `0, 1 | 2, 3 | 4, 5`): the
partners are `0 ↔ 5`, `1 ↔ 2`, `3 ↔ 4`.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.
Catalogue: qt-con-colouring-basis-vector. -/
theorem vertexPartner_two_two_two :
    (List.range 6).map (vertexPartner 2 2 2) = [5, 2, 1, 4, 3, 0] := by
  decide

/-- At `1, 1, 0` (two points, the vertex of valence two) the diagram is the single arc joining
the point of group `a` to the point of group `b`.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.
Catalogue: qt-con-colouring-basis-vector. -/
theorem vertexPartner_one_one_zero :
    vertexPartner 1 1 0 0 = 1 ∧ vertexPartner 1 1 0 1 = 0 := by
  decide

/-- Non-example: at `2, 0, 0`, where the triangle inequality `2 ≤ 0 + 0` fails, no crossingless
matching of the two points joins no two points of one group: the only arc joins the two points of
group `a` (a turn-back, which the projector `P_2` kills: the print's ⸤X = 0⸥).
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.
Catalogue: qt-con-colouring-basis-vector. -/
theorem not_isClasped_two_zero_zero (m : CrossinglessMatching ([2, 0, 0] : List ℕ).sum) :
    ¬ m.IsClasped [2, 0, 0] := by
  intro h
  have h0 := h ⟨0, by decide⟩
  apply h0
  have hp := (m.partner ⟨0, by decide⟩).2
  have hs : ([2, 0, 0] : List ℕ).sum = 2 := rfl
  refine ⟨0, by decide, ?_, ?_, ?_, ?_⟩ <;>
    simp only [List.take, List.sum_cons, List.sum_nil] <;> omega

/-- Non-example: at `1, 1, 1` the triangle inequalities hold but the sum `3` is odd (Fact 2.4
(b)): no crossingless matching of the three points without a turn-back exists (indeed none at
all on an odd number of points).
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.
Catalogue: qt-con-colouring-basis-vector. -/
theorem not_exists_isClasped_one_one_one :
    ¬ ∃ m : CrossinglessMatching ([1, 1, 1] : List ℕ).sum, m.IsClasped [1, 1, 1] := by
  rw [exists_isClasped_iff]
  rintro ⟨-, -, -, he⟩
  exact absurd he (by decide)

/-- An admissible triple of labels at a vertex (Fact 2.4 (a), (b), (c) at level `r`) carries the
standard vertex diagram, and the diagram has no turn-back.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.
Catalogue: qt-con-colouring-basis-vector. -/
theorem exists_isClasped_of_isAdmissibleColorTriple {r a b c : ℕ}
    (h : QuantumGroup.IsAdmissibleColorTriple r a b c) :
    ∃ m : CrossinglessMatching ([a, b, c] : List ℕ).sum, m.IsClasped [a, b, c] := by
  obtain ⟨-, -, -, hk, hi, hj, he, -⟩ := h
  exact ⟨vertexMatching a b c hk (by omega) hi he, vertexMatching_isClasped _ _ _ _⟩

end ColouringBasisVectorVertexSanity
