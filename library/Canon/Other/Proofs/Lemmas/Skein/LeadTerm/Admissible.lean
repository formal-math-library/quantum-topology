import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Resolution
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# The weights that occur

A profile of numbers at the boundaries between consecutive sides, together with the numbers of
ends on the sides, is the weight of a non-crossing family of chords without returning chord
exactly when it satisfies, in each triangle, the parity and triangle conditions.
-/

namespace Canon.Skein.LeadTerm

open ChordCalculus (ends)

variable {P : Type*} [LinearOrder P] (side : P → ℕ)

/-- The conditions on the weights `w j` in front of the sides `j < n` for given ends: `w` begins
and ends at zero, and on each side some number `k` of at most `w j` ends close, while the other
ends open. -/
structure IsAdmissible (pts : Finset P) (n : ℕ) (w : ℕ → ℕ) : Prop where
  side_lt : ∀ p ∈ pts, side p < n
  zero : w 0 = 0
  top : ∀ j, n ≤ j → w j = 0
  step : ∀ j < n, ∃ k, k ≤ w j ∧ k ≤ {p ∈ pts | side p = j}.card ∧
    w (j + 1) + 2 * k = w j + {p ∈ pts | side p = j}.card

variable {side}

/-- The ends in front of the boundary after the side `j` are those in front of it and those on it. -/
private lemma card_filter_succ (s : Finset P) (j : ℕ) :
    {p ∈ s | side p < j + 1}.card = {p ∈ s | side p < j}.card + {p ∈ s | side p = j}.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · exact fun h => (Nat.lt_succ_iff_lt_or_eq.1 h.2).imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)
    · rintro (h | h) <;> exact ⟨h.1, by omega⟩
  · exact Finset.disjoint_filter.2 fun p _ h h' => h.ne h'

/-- Admissible weights are the weights of a non-crossing family without returning chords. -/
theorem exists_isNoncrossing_of_isAdmissible (hside : Monotone side) {pts : Finset P} {n : ℕ}
    {w : ℕ → ℕ} (hw : IsAdmissible side pts n w) :
    ∃ s, IsMatching pts s ∧ IsNoncrossing s ∧ (∀ c ∈ s, IsAcross side c) ∧
      ∀ j, cutCount side j s = w j := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℕ → ℕ, ∀ j < n, k j ≤ w j ∧ k j ≤ {p ∈ pts | side p = j}.card ∧
      w (j + 1) + 2 * k j = w j + {p ∈ pts | side p = j}.card :=
    ⟨fun j => if h : j < n then (hw.step j h).choose else 0, fun j h => by
      simpa [h] using (hw.step j h).choose_spec⟩
  have hT : ∀ j, ∃ T, T ⊆ {p ∈ pts | side p = j} ∧ (j < n → T.card = k j) := fun j =>
    if h : j < n then (Finset.exists_subset_card_eq (hk j h).2.1).imp fun T hT =>
        ⟨hT.1, fun _ => hT.2⟩
    else ⟨∅, Finset.empty_subset _, fun h' => absurd h' h⟩
  choose T hT hTc using hT
  set C : Finset P := {p ∈ pts | p ∈ T (side p)} with hC
  set O : Finset P := {p ∈ pts | p ∉ T (side p)} with hO
  have hCj : ∀ j < n, {p ∈ C | side p = j}.card = k j := fun j hj => by
    rw [← hTc j hj]
    congr 1
    ext p
    simp only [hC, Finset.mem_filter]
    constructor
    · rintro ⟨⟨-, h⟩, rfl⟩
      exact h
    · intro h
      obtain ⟨hp, rfl⟩ := Finset.mem_filter.1 (hT j h)
      exact ⟨⟨hp, h⟩, rfl⟩
  have hOj : ∀ j, {p ∈ C | side p = j}.card + {p ∈ O | side p = j}.card =
      {p ∈ pts | side p = j}.card := fun j => by
    rw [hC, hO, Finset.filter_comm, Finset.filter_comm (fun p => p ∉ T (side p))]
    exact Finset.card_filter_add_card_filter_not _
  have hbal : ∀ j ≤ n, w j + {p ∈ C | side p < j}.card = {p ∈ O | side p < j}.card := by
    intro j hj
    induction j with
    | zero => simp [hw.zero]
    | succ j ih =>
      have := ih (by omega)
      have := hk j (by omega)
      have := hCj j (by omega)
      have := hOj j
      rw [card_filter_succ, card_filter_succ]
      omega
  have hall : ∀ s, s ⊆ pts → {p ∈ s | side p < n} = s := fun s hs =>
    Finset.filter_eq_self.2 fun p hp => hw.side_lt p (hs hp)
  have hCs : C ⊆ pts := Finset.filter_subset _ _
  have hOs : O ⊆ pts := Finset.filter_subset _ _
  have hcard : C.card = O.card := by
    have := hbal n le_rfl
    rwa [hw.top n le_rfl, hall C hCs, hall O hOs, zero_add] at this
  set f := O.orderEmbOfFin rfl
  set g := C.orderEmbOfFin hcard
  have hfg : ∀ i, side (f i) < side (g i) := by
    intro i
    by_contra hle
    push Not at hle
    set j := side (g i) with hj
    have hgi : g i ∈ C := C.orderEmbOfFin_mem hcard i
    have hjn : j < n := hw.side_lt _ (hCs hgi)
    -- at least `i + 1` closing and at most `i` opening ends come before the boundary
    have h₁ : (i : ℕ) + 1 ≤ {p ∈ C | side p < j + 1}.card := by
      have : (Finset.Iic i).map g.toEmbedding ⊆ {p ∈ C | side p < j + 1} := by
        intro p hp
        obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hp
        exact Finset.mem_filter.2 ⟨C.orderEmbOfFin_mem hcard l,
          Nat.lt_succ_of_le (hside (g.monotone (Finset.mem_Iic.1 hl)))⟩
      simpa using Finset.card_le_card this
    have h₂ : {p ∈ O | side p < j}.card ≤ i := by
      have : {p ∈ O | side p < j} ⊆ (Finset.Iio i).map f.toEmbedding := by
        intro p hp
        obtain ⟨hpO, hpj⟩ := Finset.mem_filter.1 hp
        obtain ⟨l, rfl⟩ : p ∈ Set.range f := by
          rw [Finset.range_orderEmbOfFin]
          exact hpO
        refine Finset.mem_map.2 ⟨l, Finset.mem_Iio.2 (lt_of_not_ge fun h => ?_), rfl⟩
        have := hside (f.monotone h)
        omega
      simpa using Finset.card_le_card this
    have := hbal j hjn.le
    have := hk j hjn
    have := hCj j hjn
    rw [card_filter_succ] at h₁
    omega
  set s : List (P × P) := List.ofFn fun i => (f i, g i) with hs_def
  have hends : ∀ p, p ∈ ends s ↔ p ∈ pts := by
    intro p
    simp only [mem_chordEnds, hs_def, List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl | rfl⟩
      exacts [hOs (O.orderEmbOfFin_mem rfl i), hCs (C.orderEmbOfFin_mem hcard i)]
    · intro hp
      by_cases h : p ∈ T (side p)
      · obtain ⟨i, rfl⟩ : p ∈ Set.range g := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_filter.2 ⟨hp, h⟩
        exact ⟨_, ⟨i, rfl⟩, Or.inr rfl⟩
      · obtain ⟨i, rfl⟩ : p ∈ Set.range f := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_filter.2 ⟨hp, h⟩
        exact ⟨_, ⟨i, rfl⟩, Or.inl rfl⟩
  have hnodup : (ends s).Nodup := by
    have hdis : ∀ i l, f i ≠ g l := fun i l h =>
      (Finset.mem_filter.1 (O.orderEmbOfFin_mem rfl i)).2
        (h ▸ (Finset.mem_filter.1 (C.orderEmbOfFin_mem hcard l)).2)
    refine List.nodup_flatMap.2 ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
      simpa using hdis i i
    · refine List.pairwise_ofFn.2 fun i l hil => ?_
      simp [List.disjoint_left, hdis, (hdis l i).symm, hil.ne]
  have hs : IsMatching pts s := ⟨hnodup, hends, fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact lt_of_not_ge fun h => (hfg i).not_ge (hside h)⟩
  have hacr : ∀ c ∈ s, IsAcross side c := fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact (hfg i).ne
  obtain ⟨t, ht, htn, hta, htc⟩ := exists_isNoncrossing side hside hs hacr
  refine ⟨t, ht, htn, hta, fun j => ?_⟩
  rw [htc]
  have hcount : ∀ j, s.countP (fun c => side c.1 = j) = {p ∈ O | side p = j}.card := fun j => by
    have h : O = Finset.univ.map f.toEmbedding := by
      rw [Finset.map_orderEmbOfFin_univ]
    conv_rhs => rw [h, Finset.filter_map, Finset.card_map]
    rw [List.countP_eq_length_filter, hs_def, List.ofFn_eq_map, List.filter_map, List.length_map]
    rfl
  induction j with
  | zero =>
    rw [hw.zero]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      simp [chordCut]
  | succ j ih =>
    have h := countP_fst_add_cutCount hside hs hacr j
    rw [hcount, ih] at h
    by_cases hjn : j < n
    · have := hk j hjn
      have := hCj j hjn
      have := hOj j
      omega
    · have hO0 : {p ∈ O | side p = j}.card = 0 := Finset.card_eq_zero.2
        (Finset.filter_eq_empty_iff.2 fun p hp hpj => hjn (hpj ▸ hw.side_lt p (hOs hp)))
      rw [hO0, hw.top j (by omega)] at h
      rw [hw.top (j + 1) (by omega)]
      omega

/-- The weights of a family without returning chords are admissible. -/
theorem isAdmissible_cutCount (hside : Monotone side) {pts : Finset P} {n : ℕ}
    (hlt : ∀ p ∈ pts, side p < n) {s : List (P × P)} (hs : IsMatching pts s)
    (hacr : ∀ c ∈ s, IsAcross side c) :
    IsAdmissible side pts n fun j => cutCount side j s := by
  refine ⟨hlt, List.sum_eq_zero fun x hx => ?_, fun j hj => ?_, fun j _ => ?_⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    simp [chordCut]
  · refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    have h₁ := hlt _ ((hs.mem_iff _).1 (mem_chordEnds.2 ⟨c, hc, Or.inl rfl⟩))
    have h₂ := hlt _ ((hs.mem_iff _).1 (mem_chordEnds.2 ⟨c, hc, Or.inr rfl⟩))
    simp [chordCut, h₁.trans_le hj, h₂.trans_le hj]
  · have h₁ := cutCount_succ hside hs.lt hacr j
    have h₂ := countP_fst_add_cutCount hside hs hacr j
    refine ⟨s.countP (fun c => side c.2 = j), ?_, by omega, by omega⟩
    unfold cutCount
    clear h₁ h₂
    obtain ⟨-, -, hlt'⟩ := hs
    induction s with
    | nil => simp
    | cons c s ih =>
      have hc : side c.1 < side c.2 :=
        (hside (hlt' c (by simp)).le).lt_of_ne (hacr c (by simp))
      have := ih (fun d hd => hacr d (by simp [hd])) (fun d hd => hlt' d (by simp [hd]))
      simp only [List.countP_cons, List.map_cons, List.sum_cons, chordCut, decide_eq_true_eq]
        at this ⊢
      split_ifs <;> omega

end Canon.Skein.LeadTerm
