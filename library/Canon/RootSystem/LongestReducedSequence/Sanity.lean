/-
Tests for longest reduced sequences of a Cartan datum.
-/
import Canon.RootSystem.LongestReducedSequence
import Canon.Lemmas.RootSystem.LongestLength
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.LongestWordWeights
import Canon.Lemmas.RootSystem.AffineA1
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Tests for longest reduced sequences

For every Cartan datum on a finite index set: a reduced sequence has at most as many terms as
there are positive roots; the longest reduced sequences are the reduced sequences that no
reduced sequence exceeds in length (`QuantumGroup.CartanDatum.IsLongestWord`); they all spell
one element `w₀` of the Weyl group, every reduced sequence spelling `w₀` is one of them, `w₀` is
an involution that sends each simple root to the opposite of a simple root; the roots
`s_{i_1} ⋯ s_{i_{r-1}} (α_{i_r})` of a longest reduced sequence list the positive roots without
repetition; a longest reduced sequence exists exactly in finite type.

In types `A₁`, `A₂`, `B₂` and `G₂` the longest reduced sequences have `1`, `3`, `4` and `6`
terms, the numbers of positive roots; in type `A₂` there are exactly two of them.  A reduced
sequence that is too short, a sequence with the right number of terms that is not reduced, and
every sequence of the affine type `A₁⁽¹⁾` are not longest reduced sequences.
-/

namespace QuantumGroup

namespace CartanDatum

namespace LongestReducedSequenceSanity

open RankTwo

section General

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-! ### The bound and the link with the longest reduced words -/

/-- Property: every reduced sequence has at most `t = |Φ₊|` terms. -/
theorem length_le_encard_positiveRoots_of_isReducedWord {j : List I} (hj : C.IsReducedWord j) :
    (j.length : ℕ∞) ≤ C.positiveRoots.encard :=
  IsReducedWord.length_le_encard_positiveRoots C hj

/-- Link: a sequence is a longest reduced sequence if and only if it is a longest reduced word
in the sense of `CartanDatum.IsLongestWord`: reduced, and no reduced sequence has more terms. -/
theorem isLongestReducedSequence_iff_isLongestWord (i : List I) :
    C.IsLongestReducedSequence i ↔ C.IsLongestWord i :=
  C.isLongestWord_iff_length_eq_encard_positiveRoots.symm

/-- Property: no reduced sequence has more terms than a longest reduced sequence. -/
theorem length_le_of_isLongestReducedSequence {i j : List I} (hi : C.IsLongestReducedSequence i)
    (hj : C.IsReducedWord j) : j.length ≤ i.length :=
  ((isLongestReducedSequence_iff_isLongestWord C i).mp hi).2 j hj

/-- Property: two longest reduced sequences have the same number of terms. -/
theorem length_eq_of_isLongestReducedSequence {i j : List I} (hi : C.IsLongestReducedSequence i)
    (hj : C.IsLongestReducedSequence j) : i.length = j.length :=
  le_antisymm (length_le_of_isLongestReducedSequence C hj hi.1)
    (length_le_of_isLongestReducedSequence C hi hj.1)

/-- Property: the number of positive roots is finite as soon as a longest reduced sequence
exists. -/
theorem finite_positiveRoots_of_isLongestReducedSequence {i : List I}
    (hi : C.IsLongestReducedSequence i) : C.positiveRoots.Finite := by
  rw [← Set.encard_lt_top_iff, ← hi.2]
  exact ENat.natCast_lt_top _

/-! ### The longest element -/

/-- Property: all longest reduced sequences spell the same element `w₀` of the Weyl group. -/
theorem wordProd_eq_of_isLongestReducedSequence {i j : List I}
    (hi : C.IsLongestReducedSequence i) (hj : C.IsLongestReducedSequence j) :
    C.wordProd i = C.wordProd j :=
  IsLongestWord.wordProd_eq C ((isLongestReducedSequence_iff_isLongestWord C i).mp hi)
    ((isLongestReducedSequence_iff_isLongestWord C j).mp hj)

/-- Property: every reduced sequence that spells `w₀` is a longest reduced sequence. -/
theorem isLongestReducedSequence_of_wordProd_eq {i j : List I}
    (hi : C.IsLongestReducedSequence i) (hj : C.IsReducedWord j)
    (h : C.wordProd j = C.wordProd i) : C.IsLongestReducedSequence j := by
  refine ⟨hj, ?_⟩
  rw [← hi.2, le_antisymm (hj i h.symm) (hi.1 j h)]

/-- Property: `w₀` is the only element of the Weyl group spelled by a reduced sequence with
`t` terms: such a sequence spells the same element as every longest reduced sequence. -/
theorem wordProd_eq_of_isReducedWord_of_length_eq {i j : List I}
    (hi : C.IsLongestReducedSequence i) (hj : C.IsReducedWord j)
    (hlen : (j.length : ℕ∞) = C.positiveRoots.encard) : C.wordProd j = C.wordProd i :=
  wordProd_eq_of_isLongestReducedSequence C ⟨hj, hlen⟩ hi

/-- Property: `w₀` is an involution. -/
theorem wordProd_wordProd_of_isLongestReducedSequence {i : List I}
    (hi : C.IsLongestReducedSequence i) (μ : I →₀ ℤ) : C.wordProd i (C.wordProd i μ) = μ :=
  IsLongestWord.wordProd_wordProd C ((isLongestReducedSequence_iff_isLongestWord C i).mp hi) μ

/-- Property: `w₀` sends every simple root to the opposite of a simple root. -/
theorem exists_wordProd_single_eq_of_isLongestReducedSequence {i : List I}
    (hi : C.IsLongestReducedSequence i) (j : I) :
    ∃ k, C.wordProd i (Finsupp.single j 1) = -Finsupp.single k 1 :=
  IsLongestWord.exists_wordProd_single_eq C
    ((isLongestReducedSequence_iff_isLongestWord C i).mp hi) j

/-- Property: the reversed sequence of a longest reduced sequence is a longest reduced
sequence. -/
theorem isLongestReducedSequence_reverse {i : List I} (hi : C.IsLongestReducedSequence i) :
    C.IsLongestReducedSequence i.reverse :=
  (isLongestReducedSequence_iff_isLongestWord C _).mpr
    (IsLongestWord.reverse C ((isLongestReducedSequence_iff_isLongestWord C i).mp hi))

/-! ### The positive roots -/

/-- Property: the roots `γ_r = s_{i_1} ⋯ s_{i_{r-1}} (α_{i_r})` of a longest reduced sequence
are pairwise distinct and are exactly the positive roots. -/
theorem range_wordRoot_of_isLongestReducedSequence {i : List I}
    (hi : C.IsLongestReducedSequence i) :
    Function.Injective (C.wordRoot i) ∧
      Set.range (fun r : Fin i.length => (⇑(C.wordRoot i r) : I → ℤ)) = C.positiveRoots :=
  ⟨IsReducedWord.wordRoot_injective C hi.1, IsLongestWord.range_coe_wordRoot C
    ((isLongestReducedSequence_iff_isLongestWord C i).mp hi)⟩

/-! ### Existence -/

/-- Property: a longest reduced sequence exists exactly when the datum is of finite type, the
case of the semisimple Lie algebras. -/
theorem exists_isLongestReducedSequence_iff_isFiniteType :
    (∃ i : List I, C.IsLongestReducedSequence i) ↔ C.IsFiniteType := by
  rw [← C.exists_isLongestWord_iff]
  exact exists_congr fun i => isLongestReducedSequence_iff_isLongestWord C i

/-- Property: a datum that is not of finite type has infinitely many positive roots. -/
theorem infinite_positiveRoots_of_not_isFiniteType (hC : ¬ C.IsFiniteType) :
    C.positiveRoots.Infinite := by
  classical
  intro hfin
  -- the lengths of reduced sequences are bounded, so a reduced sequence of greatest length
  -- exists
  have hbound : ∀ j : List I, C.IsReducedWord j → j.length ≤ hfin.toFinset.card := by
    intro j hj
    have h := IsReducedWord.length_le_encard_positiveRoots C hj
    rw [hfin.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h
  obtain ⟨n, ⟨j, hj, rfl⟩, hmax⟩ :=
    (Set.finite_Iic hfin.toFinset.card).subset
      (fun n (hn : n ∈ {n | ∃ j : List I, C.IsReducedWord j ∧ j.length = n}) => by
        obtain ⟨j, hj, rfl⟩ := hn
        exact hbound j hj) |>.exists_maximal
      ⟨0, [], C.isReducedWord_nil, rfl⟩
  exact hC ((C.exists_isLongestWord_iff).mp
    ⟨j, hj, fun j' hj' => not_lt.mp fun hlt =>
      absurd (hmax ⟨j', hj', rfl⟩ hlt.le) (not_le.mpr hlt)⟩)

/-- Property: for the zero Lie algebra, with no simple roots, the empty sequence is the longest
reduced sequence. -/
theorem isLongestReducedSequence_nil_of_isEmpty [IsEmpty I] : C.IsLongestReducedSequence [] :=
  (isLongestReducedSequence_iff_isLongestWord C _).mpr (isLongestWord_nil_of_isEmpty C)

/-- Non-example: as soon as there is a simple root the empty sequence is not a longest reduced
sequence. -/
theorem not_isLongestReducedSequence_nil [Nonempty I] : ¬ C.IsLongestReducedSequence [] := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro h
  have := length_le_of_isLongestReducedSequence C h (C.isReducedWord_singleton i)
  simp at this

/-- Non-example: a sequence with two equal adjacent terms is not a longest reduced sequence,
whatever its number of terms. -/
theorem not_isLongestReducedSequence_of_adjacent (u : List I) (i : I) (w : List I) :
    ¬ C.IsLongestReducedSequence (u ++ i :: i :: w) :=
  fun h => C.not_isReducedWord_of_adjacent u i w h.1

end General

/-! ### Type `A₁` -/

/-- Example: for `𝔰𝔩₂` the sequence `(1)` is a longest reduced sequence. -/
theorem typeA1_isLongestReducedSequence : (typeA 1).IsLongestReducedSequence [0] :=
  (isLongestReducedSequence_iff_isLongestWord _ _).mpr isLongestWord_typeA_one

/-- Value: `𝔰𝔩₂` has one positive root. -/
theorem typeA1_encard_positiveRoots : (typeA 1).positiveRoots.encard = 1 :=
  typeA1_isLongestReducedSequence.2.symm

/-- Non-example: for `𝔰𝔩₂` the sequence `(1, 1)` is not a longest reduced sequence. -/
theorem typeA1_not_isLongestReducedSequence_repeat :
    ¬ (typeA 1).IsLongestReducedSequence [0, 0] :=
  not_isLongestReducedSequence_of_adjacent _ [] 0 []

/-! ### Type `A₂` -/

/-- Example: for `𝔰𝔩₃` the sequences `(1, 2, 1)` and `(2, 1, 2)` are longest reduced
sequences. -/
theorem typeA2_isLongestReducedSequence :
    (typeA 2).IsLongestReducedSequence [0, 1, 0] ∧
      (typeA 2).IsLongestReducedSequence [1, 0, 1] :=
  ⟨(isLongestReducedSequence_iff_isLongestWord _ _).mpr isLongestWord_typeA_two,
    (isLongestReducedSequence_iff_isLongestWord _ _).mpr isLongestWord_typeA_two'⟩

/-- Value: `𝔰𝔩₃` has three positive roots. -/
theorem typeA2_encard_positiveRoots : (typeA 2).positiveRoots.encard = 3 :=
  typeA2_isLongestReducedSequence.1.2.symm

/-- Value: the longest reduced sequences of `𝔰𝔩₃` are `(1, 2, 1)` and `(2, 1, 2)` and no
other. -/
theorem typeA2_isLongestReducedSequence_iff (i : List (Fin 2)) :
    (typeA 2).IsLongestReducedSequence i ↔ i = [0, 1, 0] ∨ i = [1, 0, 1] :=
  (isLongestReducedSequence_iff_isLongestWord _ _).trans (isLongestWord_typeA_two_iff i)

/-- Non-example: for `𝔰𝔩₃` the sequence `(1, 2)` is reduced but is not a longest reduced
sequence: it has two terms and there are three positive roots. -/
theorem typeA2_reduced_not_isLongestReducedSequence :
    (typeA 2).IsReducedWord [0, 1] ∧ ¬ (typeA 2).IsLongestReducedSequence [0, 1] :=
  ⟨isReducedWord_of_forall _ _ (by decide), fun h => by
    have := (typeA2_isLongestReducedSequence_iff _).mp h
    simp at this⟩

/-- Non-example: for `𝔰𝔩₃` the sequence `(1, 1, 2)` has three terms, as many as there are
positive roots, but is not a longest reduced sequence: it is not reduced. -/
theorem typeA2_not_isLongestReducedSequence_of_length_eq :
    (([0, 0, 1] : List (Fin 2)).length : ℕ∞) = (typeA 2).positiveRoots.encard ∧
      ¬ (typeA 2).IsLongestReducedSequence [0, 0, 1] :=
  ⟨typeA2_encard_positiveRoots.symm, not_isLongestReducedSequence_of_adjacent _ [] 0 [1]⟩

/-- Value: in type `A₂` the two longest reduced sequences spell the same element, which
exchanges `α_1` and `-α_2`. -/
theorem typeA2_wordProd_longest :
    (typeA 2).wordProd [0, 1, 0] = (typeA 2).wordProd [1, 0, 1] ∧
      (typeA 2).wordProd [0, 1, 0] (Finsupp.single 0 1) = -Finsupp.single 1 1 := by
  refine ⟨wordProd_eq_of_isLongestReducedSequence _ typeA2_isLongestReducedSequence.1
    typeA2_isLongestReducedSequence.2, ?_⟩
  have h := wordProd_single_zero (typeA 2) [0, 1, 0]
  have e : evalWord (typeA 2) [0, 1, 0] (1, 0) = (0, -1) := by decide
  rw [e] at h
  simpa using h

/-! ### Types `B₂` and `G₂` -/

/-- Example: in type `B₂` the sequence `(1, 2, 1, 2)` is a longest reduced sequence, and there
are four positive roots. -/
theorem typeB2_isLongestReducedSequence :
    typeB2.IsLongestReducedSequence [0, 1, 0, 1] ∧ typeB2.positiveRoots.encard = 4 :=
  have h := (isLongestReducedSequence_iff_isLongestWord _ _).mpr isLongestWord_typeB2
  ⟨h, h.2.symm⟩

/-- Non-example: in type `B₂` the sequence `(1, 2, 1)`, a longest reduced sequence of type
`A₂`, is not one. -/
theorem typeB2_not_isLongestReducedSequence : ¬ typeB2.IsLongestReducedSequence [0, 1, 0] := by
  intro h
  have := length_eq_of_isLongestReducedSequence _ h typeB2_isLongestReducedSequence.1
  simp at this

/-- Example: in type `G₂` the sequence `(1, 2, 1, 2, 1, 2)` is a longest reduced sequence, and
there are six positive roots. -/
theorem typeG2_isLongestReducedSequence :
    typeG2.IsLongestReducedSequence [0, 1, 0, 1, 0, 1] ∧ typeG2.positiveRoots.encard = 6 :=
  have h := (isLongestReducedSequence_iff_isLongestWord _ _).mpr
    (isLongestWord_of_forall typeG2 [0, 1, 0, 1, 0, 1]
      (isReducedWord_of_forall _ _ (by decide +kernel)) (by decide +kernel))
  ⟨h, h.2.symm⟩

/-! ### Outside finite type -/

/-- Non-example: the affine type `A₁⁽¹⁾`, which is not the datum of a semisimple Lie algebra,
has no longest reduced sequence. -/
theorem affineA1_not_isLongestReducedSequence (i : List (Fin 2)) :
    ¬ affineA1.IsLongestReducedSequence i :=
  fun h => not_exists_isLongestWord_affineA1
    ⟨i, (isLongestReducedSequence_iff_isLongestWord _ _).mp h⟩

end LongestReducedSequenceSanity

end CartanDatum

end QuantumGroup
