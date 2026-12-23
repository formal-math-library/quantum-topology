/-
Tests for the ranged monomial subspaces of a quantized enveloping algebra.
-/
import Canon.QuantumGroup.RangedSpan
import Canon.QuantumGroup.PBW.Sanity
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.SmallRank

/-!
# Tests for `Uq.negRangedSpan` and `Uq.posRangedSpan`

* Members: the monomials with exponents in the range, so `1` and the powers of the root vectors
  of the range; for one position the subspace is the span of the powers of one root vector.
* The subspaces grow with the range, and are zero for an empty range.
* For a longest word, `q` not a root of unity: the full range gives the subalgebras `U⁻` and
  `U⁺`; a monomial lies in the subspace only if its exponents vanish outside the range, so the
  root vectors outside the range are not members.
* Type `A₂`, the longest word `[0, 1, 0]` (positions `0`, `1`, `2`): the subspace of the
  positions `0`, `1` contains the first root vector, a generator, and not the third one.
-/

namespace QuantumGroup.RangedSpanSanity

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-! ### Members -/

/-- The ordered monomials with exponents in the range lie in the ranged subspaces. -/
theorem pbwMonomial_mem (w : List I) {i j : Fin w.length} (h : i ≤ j) (n : Fin w.length → ℕ)
    (hn : ∀ r, n r ≠ 0 → i ≤ r ∧ r ≤ j) :
    Uq.negPBWMonomial k q C w n ∈ Uq.negRangedSpan k q C w j i ∧
      Uq.posPBWMonomial k q C w n ∈ Uq.posRangedSpan k q C w i j := by
  rw [Uq.negRangedSpan, Uq.posRangedSpan, if_pos h, if_pos h]
  exact ⟨Submodule.subset_span ⟨n, hn, rfl⟩, Submodule.subset_span ⟨n, hn, rfl⟩⟩

/-- For a range that is not empty, `1`, the monomial with all exponents `0`, lies in the ranged
subspaces. -/
theorem one_mem (w : List I) {i j : Fin w.length} (h : i ≤ j) :
    1 ∈ Uq.negRangedSpan k q C w j i ∧ 1 ∈ Uq.posRangedSpan k q C w i j := by
  have h0 := pbwMonomial_mem k q C w h (fun _ => 0) (fun r hr => absurd rfl hr)
  rw [(PBWSanity.uq_monomials_zero k q C w).1, (PBWSanity.uq_monomials_zero k q C w).2.1] at h0
  exact ⟨h0.1, h0.2⟩

/-- The powers of the root vectors of the range lie in the ranged subspaces. -/
theorem rootVector_pow_mem (w : List I) {i j r : Fin w.length} (hi : i ≤ r) (hj : r ≤ j)
    (n : ℕ) :
    Uq.negRootVector k q C w r ^ n ∈ Uq.negRangedSpan k q C w j i ∧
      Uq.posRootVector k q C w r ^ n ∈ Uq.posRangedSpan k q C w i j := by
  have h0 := pbwMonomial_mem k q C w (hi.trans hj) (Pi.single r n) (fun s hs => by
    by_cases hsr : s = r
    · rw [hsr]
      exact ⟨hi, hj⟩
    · exact (hs (by rw [Pi.single_eq_of_ne hsr])).elim)
  rw [(PBWSanity.uq_pbwMonomial_single k q C w r n).1,
    (PBWSanity.uq_pbwMonomial_single k q C w r n).2] at h0
  exact ⟨h0.1, h0.2⟩

/-- For one position `i` the ranged subspaces are the spans of the powers of the root vectors
`f_i` and `e_i`. -/
theorem rangedSpan_self (w : List I) (i : Fin w.length) :
    Uq.negRangedSpan k q C w i i =
        Submodule.span k (Set.range fun n : ℕ => Uq.negRootVector k q C w i ^ n) ∧
      Uq.posRangedSpan k q C w i i =
        Submodule.span k (Set.range fun n : ℕ => Uq.posRootVector k q C w i ^ n) := by
  have key : ∀ n : Fin w.length → ℕ, (∀ r, n r ≠ 0 → i ≤ r ∧ r ≤ i) → n = Pi.single i (n i) := by
    intro n hn
    funext r
    by_cases hr : r = i
    · rw [hr, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hr]
      by_contra h0
      exact hr (le_antisymm (hn r h0).2 (hn r h0).1)
  rw [Uq.negRangedSpan, Uq.posRangedSpan, if_pos le_rfl, if_pos le_rfl]
  constructor
  · refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨n, hn, rfl⟩
      rw [key n hn, (PBWSanity.uq_pbwMonomial_single k q C w i (n i)).2]
      exact Submodule.subset_span ⟨n i, rfl⟩
    · rintro _ ⟨n, rfl⟩
      have h := (rootVector_pow_mem k q C w (le_refl i) (le_refl i) n).1
      rwa [Uq.negRangedSpan, if_pos le_rfl] at h
  · refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨n, hn, rfl⟩
      rw [key n hn, (PBWSanity.uq_pbwMonomial_single k q C w i (n i)).1]
      exact Submodule.subset_span ⟨n i, rfl⟩
    · rintro _ ⟨n, rfl⟩
      have h := (rootVector_pow_mem k q C w (le_refl i) (le_refl i) n).2
      rwa [Uq.posRangedSpan, if_pos le_rfl] at h

/-! ### Empty ranges and growth -/

/-- For an empty range the ranged subspaces are zero. -/
theorem rangedSpan_of_lt (w : List I) {i j : Fin w.length} (h : j < i) :
    Uq.negRangedSpan k q C w j i = ⊥ ∧ Uq.posRangedSpan k q C w i j = ⊥ := by
  rw [Uq.negRangedSpan, Uq.posRangedSpan, if_neg (not_le.mpr h), if_neg (not_le.mpr h)]
  exact ⟨rfl, rfl⟩

/-- The ranged subspaces grow with the range. -/
theorem rangedSpan_mono (w : List I) {i i' j' j : Fin w.length} (h : i ≤ i') (h' : j' ≤ j) :
    Uq.negRangedSpan k q C w j' i' ≤ Uq.negRangedSpan k q C w j i ∧
      Uq.posRangedSpan k q C w i' j' ≤ Uq.posRangedSpan k q C w i j := by
  by_cases he : i' ≤ j'
  · rw [Uq.negRangedSpan, Uq.posRangedSpan, if_pos he, if_pos he]
    constructor
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, hn, rfl⟩
      exact (pbwMonomial_mem k q C w (h.trans (he.trans h')) n fun r hr =>
        ⟨h.trans (hn r hr).1, (hn r hr).2.trans h'⟩).1
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, hn, rfl⟩
      exact (pbwMonomial_mem k q C w (h.trans (he.trans h')) n fun r hr =>
        ⟨h.trans (hn r hr).1, (hn r hr).2.trans h'⟩).2
  · obtain ⟨h1, h2⟩ := rangedSpan_of_lt k q C w (not_le.mp he)
    rw [h1, h2]
    exact ⟨bot_le, bot_le⟩

/-! ### Longest words: the full range, and the monomials outside a range -/

/-- For a longest word `w = [i_1, …, i_t]` and `q` not a root of unity, the full range gives the
subalgebras generated by the `F`s and by the `E`s: `U⁻ = U⁻[t, 1]` and `U⁺ = U⁺[1, t]`. -/
theorem rangedSpan_full [Fintype I] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {w : List I} (hw : C.IsLongestWord w) (i j : Fin w.length) (hi : ∀ r, i ≤ r)
    (hj : ∀ r, r ≤ j) :
    Uq.negRangedSpan k q C w j i =
        Subalgebra.toSubmodule (Uq.negPart k q (RootDatum.rootLattice C)) ∧
      Uq.posRangedSpan k q C w i j =
        Subalgebra.toSubmodule (Uq.posPart k q (RootDatum.rootLattice C)) := by
  have huniv : {n : Fin w.length → ℕ | ∀ r, n r ≠ 0 → i ≤ r ∧ r ≤ j} = Set.univ :=
    Set.eq_univ_of_forall fun n r _ => ⟨hi r, hj r⟩
  rw [Uq.negRangedSpan, Uq.posRangedSpan, if_pos (hi j), if_pos (hi j), huniv, Set.image_univ,
    Set.image_univ]
  exact ⟨(PBWSanity.uq_pbwMonomial_linearIndependent_span k q C hC hq hw).2.2,
    (PBWSanity.uq_pbwMonomial_linearIndependent_span k q C hC hq hw).1.2⟩

/-- For a longest word and `q` not a root of unity, an ordered monomial lies in a ranged
subspace exactly when its exponents vanish outside the range. -/
theorem pbwMonomial_mem_iff [Fintype I] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {w : List I} (hw : C.IsLongestWord w) {i j : Fin w.length} (h : i ≤ j)
    (n : Fin w.length → ℕ) :
    (Uq.negPBWMonomial k q C w n ∈ Uq.negRangedSpan k q C w j i ↔
        ∀ r, n r ≠ 0 → i ≤ r ∧ r ≤ j) ∧
      (Uq.posPBWMonomial k q C w n ∈ Uq.posRangedSpan k q C w i j ↔
        ∀ r, n r ≠ 0 → i ≤ r ∧ r ≤ j) := by
  have hli := PBWSanity.uq_pbwMonomial_linearIndependent_span k q C hC hq hw
  have : Nontrivial k := inferInstance
  refine ⟨⟨fun hmem => ?_, fun hn => (pbwMonomial_mem k q C w h n hn).1⟩,
    ⟨fun hmem => ?_, fun hn => (pbwMonomial_mem k q C w h n hn).2⟩⟩
  · by_contra hn
    rw [Uq.negRangedSpan, if_pos h] at hmem
    exact hli.2.1.notMem_span_image
      (show n ∉ {n : Fin w.length → ℕ | ∀ r, n r ≠ 0 → i ≤ r ∧ r ≤ j} from hn) hmem
  · by_contra hn
    rw [Uq.posRangedSpan, if_pos h] at hmem
    exact hli.1.1.notMem_span_image
      (show n ∉ {n : Fin w.length → ℕ | ∀ r, n r ≠ 0 → i ≤ r ∧ r ≤ j} from hn) hmem

/-- For a longest word and `q` not a root of unity, the root vectors of the positions outside a
range do not lie in its ranged subspaces. -/
theorem rootVector_notMem [Fintype I] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {w : List I} (hw : C.IsLongestWord w) {i j r : Fin w.length} (h : i ≤ j)
    (hr : r < i ∨ j < r) :
    Uq.negRootVector k q C w r ∉ Uq.negRangedSpan k q C w j i ∧
      Uq.posRootVector k q C w r ∉ Uq.posRangedSpan k q C w i j := by
  have h1 := PBWSanity.uq_pbwMonomial_single k q C w r 1
  rw [pow_one, pow_one] at h1
  have hn : ¬ ∀ s, (Pi.single r 1 : Fin w.length → ℕ) s ≠ 0 → i ≤ s ∧ s ≤ j := fun hn => by
    have h2 := hn r (by rw [Pi.single_eq_same]; exact one_ne_zero)
    rcases hr with hr | hr
    · exact absurd h2.1 (not_le.mpr hr)
    · exact absurd h2.2 (not_le.mpr hr)
  constructor
  · rw [← h1.2]
    exact fun hmem => hn ((pbwMonomial_mem_iff k q C hC hq hw h _).1.mp hmem)
  · rw [← h1.1]
    exact fun hmem => hn ((pbwMonomial_mem_iff k q C hC hq hw h _).2.mp hmem)

/-! ### Type `A₂` -/

/-- In type `A₂`, for the longest word `[0, 1, 0]` and `q` not a root of unity, the subspace
`U⁻[1, 0]` of the first two positions contains the first root vector, the generator `F_0`, and
does not contain the third root vector; `U⁺[0, 1]` does not contain the third root vector. -/
theorem typeA_two_rangedSpan (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    Uq.F k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 0 ∈
        Uq.negRangedSpan k q (CartanDatum.typeA 2) [0, 1, 0] 1 0 ∧
      Uq.negRootVector k q (CartanDatum.typeA 2) [0, 1, 0] 2 ∉
        Uq.negRangedSpan k q (CartanDatum.typeA 2) [0, 1, 0] 1 0 ∧
      Uq.posRootVector k q (CartanDatum.typeA 2) [0, 1, 0] 2 ∉
        Uq.posRangedSpan k q (CartanDatum.typeA 2) [0, 1, 0] 0 1 := by
  have h1 := rootVector_notMem k q (CartanDatum.typeA 2)
    CartanDatum.typeA2_isFiniteType_and_isIndecomposable.1 hq CartanDatum.isLongestWord_typeA_two
    (i := 0) (j := 1) (r := 2) (by decide) (Or.inr (by decide))
  refine ⟨?_, h1.1, h1.2⟩
  have h2 := (rootVector_pow_mem k q (CartanDatum.typeA 2) [0, 1, 0] (i := 0) (j := 1) (r := 0)
    (by decide) (by decide) 1).1
  rw [pow_one] at h2
  have h3 : Uq.negRootVector k q (CartanDatum.typeA 2) [0, 1, 0] 0 =
      Uq.F k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 0 :=
    RootVectorSanity.rootVectorF_zero q (CartanDatum.typeA 2) _ _ _ _ 0 [1, 0]
  rwa [h3] at h2

end QuantumGroup.RangedSpanSanity
