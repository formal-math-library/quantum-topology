/-
Tests for knot tables.
-/
import Canon.Topology.Knot.Invariant.Symmetry.KnotTable
import Canon.Knot.CrossingNumber.Sanity
import Canon.Lemmas.Knot.FiniteCrossing
import Canon.Lemmas.Knot.SymmetryRelated
import Canon.Topology.Knot.ConnectedSum.Sanity
import Canon.Topology.Knot.Invariant.Symmetry.Sanity

/-!
# Tests for knot tables

There is a knot table.  In every table the unknot is the only entry without crossings, no entry has
one or two crossings, and the trefoil is an entry with three crossings, in one of its two forms
only.  Two tables have rows of the same lengths, with the same knots up to mirror image and
reversal.
-/

namespace KnotTableSanity

open Set ParametrizedKnot

/-- There is a knot table: finitely many knots have a given crossing number. -/
theorem nonempty_knotTable : Nonempty KnotTable := by
  choose n k h₁ h₂ h₃ h₄ using KnotType.exists_row ⟨_, KnotType.isSymmetryRelated_equivalence⟩
    fun K => K.IsPrime ∨ K = .unknot
  exact ⟨⟨n, k, h₁, h₂, fun K c => h₃ c K, h₄⟩⟩

/-- The unknot `0_1` is the only entry without crossings. -/
theorem row_zero (T : KnotTable) : T.count 0 = 1 ∧ T.knot 0 1 = .unknot := by
  obtain ⟨n, hn, -⟩ := T.exists_knot .unknot 0 (.inr rfl) KnotType.iInf_encard_over_unknot
  have h : ∀ i ∈ Icc 1 (T.count 0), T.knot 0 i = .unknot := fun i hi =>
    KnotType.eq_unknot_of_le_two (Nat.zero_le 2) (T.crossingNumber_knot 0 i hi)
  have h1 : 1 ∈ Icc 1 (T.count 0) := ⟨le_rfl, hn.1.trans hn.2⟩
  have hl : T.count 0 ∈ Icc 1 (T.count 0) := ⟨h1.2, le_rfl⟩
  refine ⟨T.eq_of_related 0 _ hl _ h1 ?_, h 1 h1⟩
  rw [h _ hl, h _ h1]
  exact KnotType.isSymmetryRelated_equivalence.refl _

/-- No entry has one or two crossings. -/
theorem row_one_two (T : KnotTable) : T.count 1 = 0 ∧ T.count 2 = 0 := by
  have h : ∀ c ≤ 2, T.count c ≠ 0 → c = 0 := fun c hc h => by
    have h1 := T.crossingNumber_knot c 1 ⟨le_rfl, Nat.pos_of_ne_zero h⟩
    rw [KnotType.eq_unknot_of_le_two hc h1, KnotType.iInf_encard_over_unknot] at h1
    exact (Nat.cast_injective h1).symm
  exact ⟨by_contra fun h1 => by simpa using h 1 (by omega) h1,
    by_contra fun h2 => by simpa using h 2 le_rfl h2⟩

/-- The trefoil, or its mirror image, is an entry with three crossings. -/
theorem exists_trefoil (T : KnotTable) :
    ∃ n ∈ Icc 1 (T.count 3), (KnotType.mk trefoil).IsSymmetryRelated (T.knot 3 n) := by
  refine T.exists_knot _ 3 (.inl KnotType.Sanity.isPrime_mk_trefoil) ?_
  rw [KnotType.iInf_encard_over, ← Knot.toParametrizedKnot_leftTrefoil,
    Knot.Link.toParametrizedKnot_toLink, Knot.crossingNumber_leftTrefoil]

/-- The trefoil and its mirror image, which are different knots, are not both entries. -/
theorem not_both_trefoils (T : KnotTable) {n m : ℕ} (hn : n ∈ Icc 1 (T.count 3))
    (hm : m ∈ Icc 1 (T.count 3)) :
    ¬ (T.knot 3 n = .mk trefoil ∧ T.knot 3 m = .mk trefoil.mirror) := by
  rintro ⟨h, h'⟩
  have e := T.eq_of_related 3 n hn m hm (by rw [h, h']; exact ⟨trefoil, rfl, by simp⟩)
  rw [← e, h] at h'
  exact SymmetrySanity.mk_mirror_trefoil_ne h'.symm

/-- Two tables have the same knots in a row, up to mirror image and reversal. -/
theorem existsUnique_related (T T' : KnotTable) {c n : ℕ} (hn : n ∈ Icc 1 (T.count c)) :
    ∃! m, m ∈ Icc 1 (T'.count c) ∧ (T.knot c n).IsSymmetryRelated (T'.knot c m) := by
  obtain ⟨m, hm, h⟩ := T'.exists_knot _ c (T.isPrime_knot c n hn) (T.crossingNumber_knot c n hn)
  exact ⟨m, ⟨hm, h⟩, fun i hi => T'.eq_of_related c i hi.1 m hm
    (KnotType.isSymmetryRelated_equivalence.trans
      (KnotType.isSymmetryRelated_equivalence.symm hi.2) h)⟩

/-- Two tables have rows of the same lengths. -/
theorem count_eq (T T' : KnotTable) (c : ℕ) : T.count c = T'.count c := by
  have key : ∀ T T' : KnotTable, T.count c ≤ T'.count c := fun T T' => by
    have h : ∀ n ∈ Icc 1 (T.count c), ∃ m, m ∈ Icc 1 (T'.count c) ∧
        (T.knot c n).IsSymmetryRelated (T'.knot c m) := fun n hn =>
      (existsUnique_related T T' hn).exists
    choose! m hm using h
    have hle := Finset.card_le_card_of_injOn (s := Finset.Icc 1 (T.count c))
      (t := Finset.Icc 1 (T'.count c)) m (fun n hn => by simpa using (hm n (by simpa using hn)).1)
      fun a ha b hb e => T.eq_of_related c a (by simpa using ha) b (by simpa using hb) <|
        KnotType.isSymmetryRelated_equivalence.trans (hm a (by simpa using ha)).2 <|
          e ▸ KnotType.isSymmetryRelated_equivalence.symm (hm b (by simpa using hb)).2
    simpa using hle
  exact le_antisymm (key T T') (key T' T)

end KnotTableSanity
