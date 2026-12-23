import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Basic
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Smoothing
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# The non-crossing family of chords with given weights

A non-crossing family of chords in a polygon, none returning to its own side, is determined by
its set of ends and by its weights at the boundaries between the sides: on each side the closing
ends come before the opening ones, their numbers are read from the weights, and a non-crossing
family is determined by its opening ends.
-/

namespace Canon.Skein.LeadTerm

variable {P : Type*} [LinearOrder P] (side : P → ℕ)

open ChordCalculus (ends)

/-- A family of chords with distinct ends, each written from its smaller to its larger end, that
uses exactly the ends in `pts`. -/
structure IsMatching (pts : Finset P) (s : List (P × P)) : Prop where
  nodup : (ends s).Nodup
  mem_iff : ∀ p, p ∈ ends s ↔ p ∈ pts
  lt : ∀ c ∈ s, c.1 < c.2

/-- No two chords of the family cross: no ends of two of them alternate. -/
def IsNoncrossing (s : List (P × P)) : Prop :=
  ∀ c ∈ s, ∀ d ∈ s, ¬(c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2)

variable {side}

omit [LinearOrder P] in
/-- A point is an end of a family exactly when it is an end of one of its chords. -/
lemma mem_chordEnds {s : List (P × P)} {p : P} :
    p ∈ ends s ↔ ∃ c ∈ s, p = c.1 ∨ p = c.2 := by
  simp [ends]

omit [LinearOrder P] in
/-- In a family with distinct ends two chords with a common end are equal. -/
lemma eq_of_common_end {s : List (P × P)} (h : (ends s).Nodup) {c d : P × P} (hc : c ∈ s)
    (hd : d ∈ s) {p : P} (hpc : p = c.1 ∨ p = c.2) (hpd : p = d.1 ∨ p = d.2) : c = d := by
  induction s with
  | nil => simp at hc
  | cons e s ih =>
    have h' : (e.1 ∉ ends s ∧ e.2 ∉ ends s) ∧ (ends s).Nodup := by
      simp only [ends, List.flatMap_cons, List.nodup_append, List.mem_cons] at h
      exact ⟨⟨fun hm => h.2.2 _ (Or.inl rfl) _ hm rfl,
        fun hm => h.2.2 _ (Or.inr (Or.inl rfl)) _ hm rfl⟩, h.2.1⟩
    have hnot : ∀ {x : P × P}, x ∈ s → ¬(p = x.1 ∨ p = x.2) ∨ ¬(p = e.1 ∨ p = e.2) := by
      intro x hx
      refine or_iff_not_imp_left.2 fun hx' he => ?_
      have hp : p ∈ ends s := mem_chordEnds.2 ⟨x, hx, not_not.1 hx'⟩
      exact he.elim (fun q => h'.1.1 (q ▸ hp)) fun q => h'.1.2 (q ▸ hp)
    rcases List.mem_cons.1 hc with rfl | hc' <;> rcases List.mem_cons.1 hd with rfl | hd'
    · rfl
    · exact (hnot hd').elim (absurd hpd) (absurd hpc)
    · exact (hnot hc').elim (absurd hpc) (absurd hpd)
    · exact ih h'.2 hc' hd'

/-- Opening ends and closing ends are different. -/
lemma IsMatching.fst_ne_snd {pts : Finset P} {s : List (P × P)} (hs : IsMatching pts s)
    {c d : P × P} (hc : c ∈ s) (hd : d ∈ s) : c.1 ≠ d.2 := by
  intro h
  obtain rfl := eq_of_common_end hs.nodup hc hd (Or.inl rfl) (Or.inr h)
  exact (hs.lt c hc).ne h

/-- The weights in front of consecutive sides differ by the chords that close and open on the
side between them. -/
lemma cutCount_succ (hside : Monotone side) {s : List (P × P)} (hlt : ∀ c ∈ s, c.1 < c.2)
    (hacr : ∀ c ∈ s, IsAcross side c) (j : ℕ) :
    cutCount side (j + 1) s + s.countP (fun c => side c.2 = j) =
      cutCount side j s + s.countP (fun c => side c.1 = j) := by
  induction s with
  | nil => simp [cutCount]
  | cons c s ih =>
    have hc : side c.1 < side c.2 :=
      (hside (hlt c (by simp)).le).lt_of_ne (hacr c (by simp))
    have := ih (fun d hd => hlt d (by simp [hd])) (fun d hd => hacr d (by simp [hd]))
    simp only [cutCount, List.map_cons, List.sum_cons, List.countP_cons, chordCut,
      decide_eq_true_eq] at this ⊢
    split_ifs <;> omega

/-- In a non-crossing family without returning chords the closing ends on a side come before the
opening ones. -/
lemma snd_lt_fst_of_side_eq (hside : Monotone side) {pts : Finset P} {s : List (P × P)}
    (hs : IsMatching pts s) (hnc : IsNoncrossing s) (hacr : ∀ c ∈ s, IsAcross side c)
    {c d : P × P} (hc : c ∈ s) (hd : d ∈ s) (h : side c.2 = side d.1) : c.2 < d.1 := by
  rcases lt_trichotomy c.2 d.1 with hlt | heq | hgt
  · exact hlt
  · exact absurd heq.symm (hs.fst_ne_snd hd hc)
  · have h₁ := hside (hs.lt c hc).le
    have h₂ := hside (hs.lt d hd).le
    have a₁ : side c.1 ≠ side c.2 := hacr c hc
    have a₂ : side d.1 ≠ side d.2 := hacr d hd
    have hcd : c.1 < d.1 := by
      by_contra hn
      have := hside (not_lt.1 hn)
      omega
    have hdc : c.2 < d.2 := by
      by_contra hn
      have := hside (not_lt.1 hn)
      omega
    exact absurd ⟨hcd, hgt, hdc⟩ (hnc c hc d hd)

/-- The number of chords that open on a side is read from the weights and the ends. -/
lemma countP_fst_add_cutCount (hside : Monotone side) {pts : Finset P} {s : List (P × P)}
    (hs : IsMatching pts s) (hacr : ∀ c ∈ s, IsAcross side c) (j : ℕ) :
    2 * s.countP (fun c => side c.1 = j) + cutCount side j s =
      cutCount side (j + 1) s + {p ∈ pts | side p = j}.card := by
  have hpts : {p ∈ pts | side p = j}.card = (ends s).countP (fun p => side p = j) := by
    have : {p ∈ pts | side p = j} = ((ends s).filter (fun p => side p = j)).toFinset := by
      ext p
      simp [hs.mem_iff]
    rw [this, List.toFinset_card_of_nodup (hs.nodup.filter _), List.countP_eq_length_filter]
  have hsplit : (ends s).countP (fun p => side p = j) =
      s.countP (fun c => side c.1 = j) + s.countP (fun c => side c.2 = j) := by
    clear hpts hs hacr
    induction s with
    | nil => simp [ends]
    | cons c s ih =>
      simp only [ends, List.flatMap_cons, List.countP_append, List.countP_cons,
        List.countP_nil] at ih ⊢
      omega
  have := cutCount_succ hside hs.lt hacr j
  omega

/-- Two non-crossing families without returning chords, with the same ends and the same weights,
have the same opening ends. -/
lemma fst_mem_of_cutCount_eq (hside : Monotone side) {pts : Finset P} {s t : List (P × P)}
    (hs : IsMatching pts s) (ht : IsMatching pts t) (hns : IsNoncrossing s)
    (hnt : IsNoncrossing t) (has : ∀ c ∈ s, IsAcross side c) (hat : ∀ c ∈ t, IsAcross side c)
    (hcut : ∀ j, cutCount side j s = cutCount side j t) {c : P × P} (hc : c ∈ s) :
    ∃ d ∈ t, d.1 = c.1 := by
  set j := side c.1
  have key : ∀ {u : List (P × P)}, IsMatching pts u →
      ((u.filter (fun c => side c.1 = j)).map Prod.fst).toFinset.card =
        u.countP (fun c => side c.1 = j) := by
    intro u hu
    rw [List.toFinset_card_of_nodup, List.length_map, List.countP_eq_length_filter]
    refine List.Nodup.map_on (fun x hx y hy h => ?_) ((List.Nodup.filter _) ?_)
    · exact eq_of_common_end hu.nodup (List.mem_filter.1 hx).1 (List.mem_filter.1 hy).1
        (Or.inl rfl) (Or.inl h)
    · have hn := hu.nodup
      clear hu
      induction u with
      | nil => simp
      | cons e u ih =>
        simp only [ends, List.flatMap_cons, List.nodup_append] at hn
        refine List.nodup_cons.2 ⟨fun he => ?_, ih hn.2.1⟩
        exact hn.2.2 e.1 (by simp) e.1 (List.mem_flatMap.2 ⟨e, he, by simp⟩) rfl
  set S := ((s.filter (fun c => side c.1 = j)).map Prod.fst).toFinset with hS
  set T := ((t.filter (fun c => side c.1 = j)).map Prod.fst).toFinset with hT
  have hcard : S.card = T.card := by
    rw [key hs, key ht]
    have h₁ := countP_fst_add_cutCount hside hs has j
    have h₂ := countP_fst_add_cutCount hside ht hat j
    have := hcut j
    have := hcut (j + 1)
    omega
  have hcS : c.1 ∈ S := by simpa [hS, j] using ⟨c.2, hc⟩
  by_cases hcT : c.1 ∈ T
  · simp only [hT, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hcT
    obtain ⟨d, ⟨hd, -⟩, h⟩ := hcT
    exact ⟨d, hd, h⟩
  obtain ⟨p, hpT, hpS⟩ : ∃ p ∈ T, p ∉ S := by
    by_contra h
    push Not at h
    exact hcT (Finset.eq_of_subset_of_card_le h hcard.le ▸ hcS)
  exfalso
  simp only [hT, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hpT hcT
  obtain ⟨d, ⟨hd, hdj⟩, rfl⟩ := hpT
  -- `d.1` opens in `t` and closes in `s`, while `c.1` opens in `s` and closes in `t`.
  obtain ⟨e, he, hde⟩ := mem_chordEnds.1 ((hs.mem_iff _).2 ((ht.mem_iff d.1).1
    (mem_chordEnds.2 ⟨d, hd, Or.inl rfl⟩)))
  obtain ⟨f, hf, hcf⟩ := mem_chordEnds.1 ((ht.mem_iff _).2 ((hs.mem_iff c.1).1
    (mem_chordEnds.2 ⟨c, hc, Or.inl rfl⟩)))
  have hde : d.1 = e.2 := hde.resolve_left fun h => hpS (by
    simp only [hS, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨e, ⟨he, h ▸ hdj⟩, h.symm⟩)
  have hcf : c.1 = f.2 := hcf.resolve_left fun h => hcT ⟨f, ⟨hf, h ▸ rfl⟩, h.symm⟩
  have h₁ := snd_lt_fst_of_side_eq hside hs hns has he hc (by rw [← hde, hdj])
  have h₂ := snd_lt_fst_of_side_eq hside ht hnt hat hf hd (by rw [← hcf, hdj])
  rw [← hde] at h₁
  rw [← hcf] at h₂
  exact lt_asymm h₁ h₂

/-- A non-crossing family is determined by its ends and its opening ends. -/
theorem mem_of_forall_fst {pts : Finset P} {s t : List (P × P)} (hs : IsMatching pts s)
    (ht : IsMatching pts t) (hns : IsNoncrossing s) (hnt : IsNoncrossing t)
    (hst : ∀ c ∈ s, ∃ d ∈ t, d.1 = c.1) (hts : ∀ d ∈ t, ∃ c ∈ s, c.1 = d.1) :
    ∀ c ∈ s, c ∈ t := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨c₀, hc₀, hc₀t⟩ := hne
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image
    (s.toFinset.filter (· ∉ t)) (fun c => c.2) ⟨c₀, by simp [hc₀, hc₀t]⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hq hmin
  -- the end `q.2` closes in both families, at different partners
  obtain ⟨d, hd, hqd⟩ := mem_chordEnds.1 ((ht.mem_iff _).2 ((hs.mem_iff q.2).1
    (mem_chordEnds.2 ⟨q, hq.1, Or.inr rfl⟩)))
  have hqd : q.2 = d.2 := hqd.resolve_left fun h => by
    obtain ⟨e, he, hed⟩ := hts d hd
    exact hs.fst_ne_snd he hq.1 (hed.trans h.symm)
  have hne : d.1 ≠ q.1 := fun h => hq.2 (Prod.ext h hqd.symm ▸ hd)
  -- the chord of `s` that opens where `d` opens
  obtain ⟨e, he, hed⟩ := hts d hd
  obtain ⟨f, hf, hfq⟩ := hst q hq.1
  have hd12 := ht.lt d hd
  have hq12 := hs.lt q hq.1
  have he12 := hs.lt e he
  have hf12 := ht.lt f hf
  rcases lt_or_gt_of_ne hne with h | h
  · -- `d.1 < q.1 < q.2`: the partner of `q.1` in `t` closes before `q.2`
    rcases lt_trichotomy f.2 q.2 with hf2 | hf2 | hf2
    · obtain ⟨g, hg, hgf⟩ := mem_chordEnds.1 ((hs.mem_iff _).2 ((ht.mem_iff f.2).1
        (mem_chordEnds.2 ⟨f, hf, Or.inr rfl⟩)))
      have hgf : f.2 = g.2 := hgf.resolve_left fun hg' => by
        obtain ⟨x, hx, hxg⟩ := hst g hg
        exact ht.fst_ne_snd hx hf (hxg.trans hg'.symm)
      by_cases hgt : g ∈ t
      · obtain rfl := eq_of_common_end ht.nodup hgt hf (Or.inr rfl) (Or.inr hgf.symm)
        exact absurd (eq_of_common_end hs.nodup hg hq.1 (Or.inl rfl) (Or.inl hfq))
          fun hgq => hq.2 (hgq ▸ hgt)
      · exact absurd (hmin g ⟨hg, hgt⟩) (not_le.2 (hgf ▸ hf2))
    · obtain rfl := eq_of_common_end ht.nodup hd hf (Or.inr rfl) (Or.inr (hf2 ▸ hqd).symm)
      exact hne hfq
    · exact hnt d hd f hf ⟨hfq ▸ h, hfq ▸ hqd ▸ hq12, hqd ▸ hf2⟩
  · -- `q.1 < d.1 < q.2`: the partner of `d.1` in `s` closes before `q.2`
    rcases lt_trichotomy e.2 q.2 with he2 | he2 | he2
    · by_cases het : e ∈ t
      · obtain rfl := eq_of_common_end ht.nodup hd het (Or.inl rfl) (Or.inl hed.symm)
        exact he2.ne hqd.symm
      · exact absurd (hmin e ⟨he, het⟩) (not_le.2 he2)
    · obtain rfl := eq_of_common_end hs.nodup he hq.1 (Or.inr rfl) (Or.inr he2)
      exact hne hed.symm
    · exact hns q hq.1 e he ⟨hed ▸ h, hed ▸ hqd ▸ hd12, he2⟩

/-- A non-crossing family without returning chords is determined by its ends and its weights. -/
theorem mem_iff_of_cutCount_eq (hside : Monotone side) {pts : Finset P} {s t : List (P × P)}
    (hs : IsMatching pts s) (ht : IsMatching pts t) (hns : IsNoncrossing s)
    (hnt : IsNoncrossing t) (has : ∀ c ∈ s, IsAcross side c) (hat : ∀ c ∈ t, IsAcross side c)
    (hcut : ∀ j, cutCount side j s = cutCount side j t) (c : P × P) : c ∈ s ↔ c ∈ t :=
  ⟨mem_of_forall_fst hs ht hns hnt
      (fun _ => fst_mem_of_cutCount_eq hside hs ht hns hnt has hat hcut)
      (fun _ => fst_mem_of_cutCount_eq hside ht hs hnt hns hat has fun j => (hcut j).symm) c,
    mem_of_forall_fst ht hs hnt hns
      (fun _ => fst_mem_of_cutCount_eq hside ht hs hnt hns hat has fun j => (hcut j).symm)
      (fun _ => fst_mem_of_cutCount_eq hside hs ht hns hnt has hat hcut) c⟩

end Canon.Skein.LeadTerm
