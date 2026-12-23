import Canon.Skein.TQFT.ColouringBasisVector.ClaspedUniqueness
import Mathlib.Data.Rat.Defs

namespace ClaspedVertexUniquenessSanity

open Spider Spider.CrossinglessMatching

/-- The rainbow matching `0 ↔ 3`, `1 ↔ 2` on four points joins no two points of one group for
the groups `{0, 1}`, `{2}`, `{3}`: one arc from the first group to the third, one from the first
to the second.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.

Catalogue: qt-con-colouring-basis-vector. -/
theorem rainbow_isClasped_two_one_one :
    (rainbow 2 : CrossinglessMatching ([2, 1, 1] : List ℕ).sum).IsClasped [2, 1, 1] := by
  unfold IsClasped SameClasp
  decide

/-- The uniqueness theorem at a closed instance: the rainbow matching on four points, clasped for
the groups `2, 1, 1`, IS the standard vertex diagram with `2, 1, 1` strands.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.

Catalogue: qt-con-colouring-basis-vector. -/
theorem rainbow_eq_vertexMatching_two_one_one :
    (rainbow 2 : CrossinglessMatching ([2, 1, 1] : List ℕ).sum) =
      vertexMatching 2 1 1 (by norm_num) (by norm_num) (by norm_num) ⟨2, rfl⟩ :=
  eq_vertexMatching_of_isClasped _ _ _ _ _ rainbow_isClasped_two_one_one

/-- The criterion at a second closed instance: the rainbow matching on six points
(`0 ↔ 5`, `1 ↔ 4`, `2 ↔ 3`) joins no two points of one group for the groups `{0, 1, 2}`,
`{3, 4}`, `{5}`, hence is the standard vertex diagram with `3, 2, 1` strands (arc counts `2, 1, 0`).
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.

Catalogue: qt-con-colouring-basis-vector. -/
theorem rainbow_eq_vertexMatching_three_two_one :
    (rainbow 3 : CrossinglessMatching ([3, 2, 1] : List ℕ).sum) =
      vertexMatching 3 2 1 (by norm_num) (by norm_num) (by norm_num) ⟨3, rfl⟩ :=
  (isClasped_iff_eq_vertexMatching (a := 3) (b := 2) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) ⟨3, rfl⟩
    (rainbow 3 : CrossinglessMatching ([3, 2, 1] : List ℕ).sum)).1
    (by unfold IsClasped SameClasp; decide)

/-- The two fan lemmas at the reversal `i ↦ 7 − i` of eight points (the rainbow): across the cut
at `4` the arc at `1` ends at `2 · 4 − 1 − 1 = 6`, and from the outside the arc at `2` ends at
`8 − 1 − 2 = 5`. The conclusion is arithmetic; this test checks only that the fan lemmas'
hypotheses hold at the reversal.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.

Catalogue: qt-con-colouring-basis-vector. -/
theorem fan_at_reversal_eight :
    (fun i : ℕ => 7 - i) 1 = 2 * 4 - 1 - 1 ∧ (fun i : ℕ => 7 - i) 2 = 8 - 1 - 2 := by
  have hlt : ∀ i < 8, (fun i : ℕ => 7 - i) i < 8 := fun i _ => show 7 - i < 8 by omega
  have hinv : ∀ i < 8, (fun i : ℕ => 7 - i) ((fun i : ℕ => 7 - i) i) = i := fun i hi => by
    simp only
    omega
  have hnc : ∀ i j, i < 8 → j < 8 → ¬ (i < j ∧ j < (fun i : ℕ => 7 - i) i ∧
      (fun i : ℕ => 7 - i) i < (fun i : ℕ => 7 - i) j) := fun i j _ _ => by
    simp only
    omega
  refine ⟨nat_fan_eq hlt hinv hnc 4 2 1 rfl (by decide) (by decide) ?_ ?_,
    nat_outer_fan_eq hlt hinv hnc 2 (by decide) (by decide) ?_ ?_⟩
  · intro k _ _
    omega
  · intro k _ _
    omega
  · intro k _
    omega
  · intro k _ _
    omega

/-- Non-example: for the groups `{0}`, `{1, 2}`, `{3}` the rainbow matching joins the two points
of the middle group (a turn-back), so it is not clasped, and it is not the standard vertex
diagram with `1, 2, 1` strands (which joins `0 ↔ 1` and `2 ↔ 3`). Uniqueness needs the
clasping hypothesis: two distinct crossingless matchings of these four points exist.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.

Catalogue: qt-con-colouring-basis-vector. -/
theorem rainbow_not_isClasped_one_two_one :
    ¬ (rainbow 2 : CrossinglessMatching ([1, 2, 1] : List ℕ).sum).IsClasped [1, 2, 1] ∧
      (rainbow 2 : CrossinglessMatching ([1, 2, 1] : List ℕ).sum) ≠
        vertexMatching 1 2 1 (by norm_num) (by norm_num) (by norm_num) ⟨2, rfl⟩ := by
  refine ⟨?_, ?_⟩
  · unfold IsClasped SameClasp
    decide
  · intro h
    have := congrArg (fun m : CrossinglessMatching ([1, 2, 1] : List ℕ).sum =>
      (m.partner ⟨0, by decide⟩ : ℕ)) h
    revert this
    decide

/-- The test vertex `5, 3, 4` (arc counts `2, 3, 1`): EVERY clasped matching of the
three groups `{0, …, 4}`, `{5, 6, 7}`, `{8, …, 11}` joins `0 ↔ 11` (the outermost of the three
arcs between the first and third groups), `3 ↔ 6` (the outer of the two arcs between the first
and second groups), `5 ↔ 4` (the inner of those two arcs) and `7 ↔ 8` (the one arc between the
second and third groups).
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.

Catalogue: qt-con-colouring-basis-vector. -/
theorem partner_of_isClasped_five_three_four
    (m : CrossinglessMatching ([5, 3, 4] : List ℕ).sum) (hm : m.IsClasped [5, 3, 4]) :
    (m.partner ⟨0, by decide⟩ : ℕ) = 11 ∧ (m.partner ⟨3, by decide⟩ : ℕ) = 6 ∧
      (m.partner ⟨5, by decide⟩ : ℕ) = 4 ∧ (m.partner ⟨7, by decide⟩ : ℕ) = 8 := by
  rw [eq_vertexMatching_of_isClasped (by norm_num) (by norm_num) (by norm_num) ⟨6, rfl⟩ m hm]
  decide

/-- At the bivalent vertex `1, 1, 0` (a missing edge read as label `0`) there is exactly one
clasped matching: the single arc joining the two groups.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.

Catalogue: qt-con-colouring-basis-vector. -/
theorem existsUnique_isClasped_one_one_zero :
    ∃! m : CrossinglessMatching ([1, 1, 0] : List ℕ).sum, m.IsClasped [1, 1, 0] :=
  (existsUnique_isClasped_iff 1 1 0).2 ⟨by norm_num, by norm_num, by norm_num, ⟨1, rfl⟩⟩

/-- At the vertex `1, 1, 1` (odd sum, condition (b) fails) there is no clasped matching, so there
is not exactly one; this is checked combinatorially, by `decide`.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7.

Catalogue: qt-con-colouring-basis-vector. -/
theorem not_existsUnique_isClasped_one_one_one :
    ¬ ∃! m : CrossinglessMatching ([1, 1, 1] : List ℕ).sum, m.IsClasped [1, 1, 1] := by
  rw [existsUnique_isClasped_iff]
  rintro ⟨-, -, -, h⟩
  revert h
  decide

/-- Kuperberg's clasped web space over `ℚ` for the groups `5, 3, 4` has rank one.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4 and Figure 6, pdf pp. 6–7; the space: Kuperberg, Spiders for rank 2 Lie
algebras, §2.2, unnumbered.

Catalogue: qt-con-colouring-basis-vector. -/
theorem finrank_claspedWebSpace_five_three_four :
    Module.finrank ℚ (claspedWebSpace ℚ [5, 3, 4]) = 1 :=
  finrank_claspedWebSpace_three ℚ (by norm_num) (by norm_num) (by norm_num) ⟨6, rfl⟩

end ClaspedVertexUniquenessSanity
