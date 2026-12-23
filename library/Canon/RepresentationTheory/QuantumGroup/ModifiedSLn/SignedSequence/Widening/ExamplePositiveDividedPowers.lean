import Canon.RepresentationTheory.QuantumGroup.ModifiedSLn.SignedSequence

namespace QuantumGroup.DividedPowerSignedSequenceExamples

open QuantumGroup DividedPowerSignedSequence

variable {ι : Type*}

/-- The dpss `(+i^{(2)}, +j^{(1)})` is positive: both of its signs are `+`. This is the sequence
of the divided power monomial `E_i^{(2)} E_j` of the positive half.
Catalogue: qt-def-set-sseqd-of-all-divided-powers-signed-sequences. -/
theorem isPositive_pos_two_pos_one (i j : ι) :
    IsPositive ([(1, i, 2), (1, j, 1)] : DividedPowerSignedSequence ι) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

/-- The near miss: `(+i^{(2)}, -j^{(1)})`, the same dpss with the sign of its second term turned,
is not positive (the sequence of `E_i^{(2)} F_j`).
Catalogue: qt-def-set-sseqd-of-all-divided-powers-signed-sequences. -/
theorem not_isPositive_pos_two_neg_one (i j : ι) :
    ¬ IsPositive ([(1, i, 2), (-1, j, 1)] : DividedPowerSignedSequence ι) := by
  intro h
  have h1 := congrArg Units.val (h (-1, j, 1) (by simp))
  norm_num at h1

/-- The positive dpss `(+i^{(2)}, +j^{(1)})` lies in `Seqd(2i + j)`: it is positive and its weight
`2i + j` is the given element of `ℕ[I]`.
Catalogue: qt-def-seqd-positive-divided-power-sequences-of-weight. -/
theorem mem_seqd_pos_two_pos_one (i j : ι) :
    ([(1, i, 2), (1, j, 1)] : DividedPowerSignedSequence ι) ∈
      seqd (Finsupp.single i 2 + Finsupp.single j 1) := by
  refine ⟨isPositive_pos_two_pos_one i j, ?_⟩
  ext a
  classical
  simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The positive dpss `(+i^{(2)}, +j^{(1)})` is not a degenerate case: for `i ≠ j` its weight has
coefficient `2` at `i` and `1` at `j`, its length `‖i‖ = 2 + 1` is `3` while it has `2` terms, and
its expansion `(+i, +i, +j)` is a positive signed sequence.
Catalogue: qt-def-set-sseqd-of-all-divided-powers-signed-sequences. -/
theorem pos_two_pos_one_nondegenerate (i j : ι) (hij : i ≠ j) :
    weight ([(1, i, 2), (1, j, 1)] : DividedPowerSignedSequence ι) i = 2 ∧
      weight ([(1, i, 2), (1, j, 1)] : DividedPowerSignedSequence ι) j = 1 ∧
      length ([(1, i, 2), (1, j, 1)] : DividedPowerSignedSequence ι) = 3 ∧
      List.length ([(1, i, 2), (1, j, 1)] : DividedPowerSignedSequence ι) = 2 ∧
      expand ([(1, i, 2), (1, j, 1)] : DividedPowerSignedSequence ι) =
        [(1, i), (1, i), (1, j)] ∧
      (expand ([(1, i, 2), (1, j, 1)] : DividedPowerSignedSequence ι)).IsPositive := by
  have he : expand ([(1, i, 2), (1, j, 1)] : DividedPowerSignedSequence ι) =
      [(1, i), (1, i), (1, j)] := by
    simp [expand, List.replicate_succ]
  refine ⟨?_, ?_, rfl, rfl, he, ?_⟩
  · simp [weight, hij.symm]
  · simp [weight, hij]
  · rw [he]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl

end QuantumGroup.DividedPowerSignedSequenceExamples
