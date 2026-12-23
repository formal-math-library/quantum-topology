import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Profile
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Crossings

/-!
# Resolving the crossings of a family of straight chords

Smoothing a crossing of a family of straight chords lowers the number of crossings. Following
the kept smoothings, every family without returning chords leads to the non-crossing family with
the same ends and the same weights, which is the leading term of the family.
-/

namespace Canon.Skein.LeadTerm

variable {P : Type*} [LinearOrder P]

open ChordCalculus (ends Crosses Between crossCount)

/-- Turning the first chord round does not change the number of crossings. -/
lemma crossCount_cons_swap (x : P × P) (r : List (P × P)) :
    crossCount (x.swap :: r) = crossCount (x :: r) := by
  have h₁ : ChordCalculus.crossNum x.swap = ChordCalculus.crossNum x :=
    funext fun z => (ChordCalculus.crossNum_swap x z).1
  have h₂ : ∀ z, ChordCalculus.crossNum z x.swap = ChordCalculus.crossNum z x :=
    fun z => (ChordCalculus.crossNum_swap z x).2
  simp only [crossCount, List.map_cons, List.sum_cons, h₁, h₂]

variable (side : P → ℕ)

omit [LinearOrder P] in
/-- Permuted families have the same weights. -/
lemma cutCount_perm {s t : List (P × P)} (h : s.Perm t) (j : ℕ) :
    cutCount side j s = cutCount side j t :=
  (h.map _).sum_eq

omit [LinearOrder P] in
/-- The weights of two families add up. -/
lemma cutCount_append (s t : List (P × P)) (j : ℕ) :
    cutCount side j (s ++ t) = cutCount side j s + cutCount side j t := by
  simp [cutCount]

/-- The kept smoothing lowers the number of crossings. -/
lemma crossCount_keptSmoothing_lt {a b c d : P} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {r : List (P × P)} (hr : (ends ((a, c) :: (b, d) :: r)).Nodup) :
    crossCount (keptSmoothing side a b c d ++ r) < crossCount ((a, c) :: (b, d) :: r) := by
  have hx : Crosses (a, c) (b, d) := by
    simp only [Crosses, Between]
    grind
  unfold keptSmoothing
  split_ifs
  · exact ChordCalculus.crossCount_smooth_lt hx hr
  · refine lt_of_eq_of_lt ?_ (ChordCalculus.crossCount_smooth_lt' hx hr)
    rw [List.cons_append, List.cons_append, List.nil_append,
      ChordCalculus.crossCount_perm (List.Perm.swap (b, c) (a, d) r),
      ChordCalculus.crossCount_perm (List.Perm.swap (c, b) (a, d) r)]
    exact crossCount_cons_swap (c, b) _

/-- A family with a crossing can be reordered to begin with the two chords that cross. -/
lemma exists_crossing {s : List (P × P)} (h : ¬IsNoncrossing s) :
    ∃ a b c d r, a < b ∧ b < c ∧ c < d ∧ s.Perm ((a, c) :: (b, d) :: r) := by
  classical
  simp only [IsNoncrossing, not_forall, not_not] at h
  obtain ⟨c, hc, d, hd, h₁, h₂, h₃⟩ := h
  have hne : d ≠ c := fun hdc => h₁.ne (hdc ▸ rfl)
  refine ⟨c.1, d.1, c.2, d.2, (s.erase c).erase d, h₁, h₂, h₃, ?_⟩
  exact (List.perm_cons_erase hc).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne hne).2 hd)).cons c)

/-- The kept smoothing of a crossing uses the same ends as the crossing. -/
lemma IsMatching.smoothing {pts : Finset P} {s r : List (P × P)} {a b c d : P}
    (hs : IsMatching pts s) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hperm : s.Perm ((a, c) :: (b, d) :: r)) :
    IsMatching pts (keptSmoothing side a b c d ++ r) := by
  have hends : (ends s).Perm (ends (keptSmoothing side a b c d ++ r)) := by
    refine (hperm.flatMap_right _).trans ?_
    unfold keptSmoothing
    split_ifs <;> simp only [ends, List.flatMap_cons, List.cons_append, List.nil_append]
    · exact (List.Perm.swap b c _).cons a
    · refine List.Perm.cons a ?_
      exact ((List.Perm.swap b c _).trans ((List.Perm.swap d c _).cons b)).trans
        (List.Perm.swap d b _)
  refine ⟨hends.nodup_iff.1 hs.nodup, fun p => hends.mem_iff.symm.trans (hs.mem_iff p), ?_⟩
  intro e he
  rcases List.mem_append.1 he with he | he
  · unfold keptSmoothing at he
    split_ifs at he <;> simp at he <;> rcases he with rfl | rfl
    exacts [hab, hcd, hab.trans (hbc.trans hcd), hbc]
  · exact hs.lt e (hperm.mem_iff.2 (by simp [he]))

/-- Every family without returning chords has a non-crossing family without returning chords
with the same ends and the same weights. -/
theorem exists_isNoncrossing (hside : Monotone side) {pts : Finset P} {s : List (P × P)}
    (hs : IsMatching pts s) (hacr : ∀ c ∈ s, IsAcross side c) :
    ∃ t, IsMatching pts t ∧ IsNoncrossing t ∧ (∀ c ∈ t, IsAcross side c) ∧
      ∀ j, cutCount side j t = cutCount side j s := by
  induction hn : crossCount s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hnc : IsNoncrossing s
    · exact ⟨s, hs, hnc, hacr, fun _ => rfl⟩
    obtain ⟨a, b, c, d, r, hab, hbc, hcd, hperm⟩ := exists_crossing hnc
    have hlt := crossCount_keptSmoothing_lt side hab hbc hcd (r := r)
      ((hperm.flatMap_right _).nodup_iff.1 hs.nodup)
    rw [← ChordCalculus.crossCount_perm hperm, hn] at hlt
    obtain ⟨t, ht, htn, hta, htc⟩ := ih _ hlt (hs.smoothing side hab hbc hcd hperm) (by
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact isAcross_keptSmoothing hside hab hbc hcd (hacr _ (hperm.mem_iff.2 (by simp)))
          (hacr _ (hperm.mem_iff.2 (by simp))) e he
      · exact hacr e (hperm.mem_iff.2 (by simp [he]))) rfl
    refine ⟨t, ht, htn, hta, fun j => ?_⟩
    rw [htc, cutCount_append, cutCount_keptSmoothing hside hab hbc hcd, ← cutCount_append,
      cutCount_perm side hperm]
    rfl

end Canon.Skein.LeadTerm
