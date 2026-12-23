import Canon.Topology.Knot.Braid.Dehornoy

namespace BraidGroup

/-- The decision instance `BraidGroup.decidablePredIsSigmaPositiveWord` computes an explicit check
of three clauses on the list:
* the letter `(i, true)` occurs;
* the letter `(i, false)` does not occur;
* every letter has index at least `i`.

This is an equation of Booleans. It holds for every `n`, every index `i` and every word `w`,
including the empty word, and it is vacuous for `n = 0, 1`, where no `i` exists. It is a proved
equality, true of any decision instance, not a claim about reduction. Together the three checks
are equivalent to the source's clauses defining an `i`-positive word (see the `_eq_true_iff`
theorem below; `i` is the sources' `i + 1`).
See more: Clay–Rolfsen, Ordered groups and topology, §7.2, unnumbered (p. 85). -/
theorem decide_isSigmaPositiveWord_eq (n : ℕ) (i : Fin (n - 1))
    (w : List (Fin (n - 1) × Bool)) :
    decide (IsSigmaPositiveWord n i w) =
      (w.contains (i, true) && !w.contains (i, false) && w.all fun a => decide (i ≤ a.1)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [IsSigmaPositiveWord, Bool.and_eq_true, List.contains_iff_mem,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.eq_false_iff, ne_eq, List.all_eq_true,
    decide_eq_true_eq, and_assoc]

/-- The decision instance `BraidGroup.decidablePredIsSigmaPositiveWord` returns `true` on a word
`w` exactly when `w` is `i`-positive in the sense of the source, with each clause read letter by
letter:
* the letter `σ_i` occurs (here `(i, true)`, the sources' `σ_{i+1}`);
* no letter `σ_j^{±1}` with `j < i` occurs;
* every occurrence of `σ_i` has positive exponent.

These are the conditions of the source's definition of an `i`-positive word.
See more: Clay–Rolfsen, Ordered groups and topology, §7.2, unnumbered (p. 85). -/
theorem decide_isSigmaPositiveWord_eq_true_iff (n : ℕ) (i : Fin (n - 1))
    (w : List (Fin (n - 1) × Bool)) :
    decide (IsSigmaPositiveWord n i w) = true ↔
      (i, true) ∈ w ∧ (∀ j : Fin (n - 1), j < i → ∀ b : Bool, (j, b) ∉ w) ∧
        ∀ b : Bool, (i, b) ∈ w → b = true := by
  rw [decide_eq_true_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun j hj b hb => absurd (h3 _ hb) (not_le.2 hj),
    fun b hb => ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, fun h => (nomatch h3 _ h),
    fun a ha => not_lt.1 fun h => h2 a.1 h a.2 ha⟩⟩
  cases b
  · exact absurd hb h2
  · rfl

/-- The decision instance `BraidGroup.decidablePredIsSigmaNegativeWord` computes the explicit
check of the three clauses on the list: the letter `(i, false)` occurs, the letter `(i, true)` does
not, and every letter has index at least `i`. This is an equation of Booleans, for every `n`, every
index `i` and every word `w`, the empty word included; vacuous for `n = 0, 1`, where no `i` exists;
a proved equality, true of any decision instance, not a claim on reduction. Together the three
checks are equivalent to the printed clauses (the `_eq_true_iff` theorem below; `i` is the sources'
`i + 1`): the source's definition of a `σ_i`-positive word, read for negative.
See more: Clay–Rolfsen, Ordered groups and topology, §7.2, unnumbered (p. 85). -/
theorem decide_isSigmaNegativeWord_eq (n : ℕ) (i : Fin (n - 1))
    (w : List (Fin (n - 1) × Bool)) :
    decide (IsSigmaNegativeWord n i w) =
      (w.contains (i, false) && !w.contains (i, true) && w.all fun a => decide (i ≤ a.1)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [IsSigmaNegativeWord, Bool.and_eq_true, List.contains_iff_mem,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.eq_false_iff, ne_eq, List.all_eq_true,
    decide_eq_true_eq, and_assoc]

/-- The decision instance `BraidGroup.decidablePredIsSigmaNegativeWord` returns `true` on a word
`w` exactly when `w` is `i`-negative in the printed sense, each clause read letter by letter: the
letter `σ_i⁻¹` (here `(i, false)`, the sources' `σ_{i+1}⁻¹`) occurs; no letter `σ_j^{±1}` with
`j < i` occurs; and every occurrence of `σ_i` has negative exponent.
See more: Clay–Rolfsen, Ordered groups and topology, §7.2, unnumbered (p. 85). -/
theorem decide_isSigmaNegativeWord_eq_true_iff (n : ℕ) (i : Fin (n - 1))
    (w : List (Fin (n - 1) × Bool)) :
    decide (IsSigmaNegativeWord n i w) = true ↔
      (i, false) ∈ w ∧ (∀ j : Fin (n - 1), j < i → ∀ b : Bool, (j, b) ∉ w) ∧
        ∀ b : Bool, (i, b) ∈ w → b = false := by
  rw [decide_eq_true_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun j hj b hb => absurd (h3 _ hb) (not_le.2 hj),
    fun b hb => ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, fun h => (nomatch h3 _ h),
    fun a ha => not_lt.1 fun h => h2 a.1 h a.2 ha⟩⟩
  cases b
  · rfl
  · exact absurd hb h2

end BraidGroup
