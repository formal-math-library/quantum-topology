import Canon.Skein.CharacterVariety.Representation

open MvPolynomial

noncomputable section

namespace Skein.Representation.FurtherChecks

open Skein

theorem eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ (l₁ l₂ : List α), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by
      have hb := (h b).2 (by simp)
      simp at hb
  | a :: _, [], _, _, h => by
      have ha := (h a).1 (by simp)
      simp at ha
  | a :: t, b :: s, h₁, h₂, h => by
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        rcases List.mem_cons.1 ((h a).1 (by simp)) with hab | has
        · exact hab
        · rcases List.mem_cons.1 ((h b).2 (by simp)) with hba | hbt
          · exact hba.symm
          · exact (lt_asymm (h₁.1 b hbt) (h₂.1 a has)).elim
      subst hab
      congr 1
      refine eq_of_pairwise_lt_of_mem_iff t s h₁.2 h₂.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · rcases List.mem_cons.1 ((h x).1 (by simp [hx])) with hxa | hxs
        · exact absurd hxa (h₁.1 x hx).ne'
        · exact hxs
      · rcases List.mem_cons.1 ((h x).2 (by simp [hx])) with hxa | hxt
        · exact absurd hxa (h₂.1 x hx).ne'
        · exact hxt

theorem sort_pairwise_lt {α : Type*} [LinearOrder α] (s : Finset α) :
    List.Pairwise (· < ·) s.sort := by
  first
  | exact Finset.sort_sorted_lt s
  | exact (Finset.sortedLT_sort s).pairwise
  | exact Finset.sortedLT_sort s
  | exact Finset.pairwise_sort_lt s
  | exact (Finset.sort_sortedLT s).pairwise
  | (have h1 : List.Pairwise (· ≤ ·) s.sort := by
       first
       | exact Finset.sort_sorted _ s
       | exact Finset.sort_sorted s _
       | exact Finset.sort_sorted s
       | exact Finset.pairwise_sort s _
       | exact Finset.pairwise_sort s
     have h2 : List.Pairwise (· ≠ ·) s.sort := by
       first
       | exact Finset.sort_nodup _ s
       | exact Finset.sort_nodup s _
       | exact Finset.sort_nodup s
     exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2)

theorem sort_eq_of_mem_iff {α : Type*} [LinearOrder α] (s : Finset α) (l : List α)
    (hl : l.Pairwise (· < ·)) (h : ∀ x, x ∈ s ↔ x ∈ l) : s.sort = l :=
  eq_of_pairwise_lt_of_mem_iff _ _ (sort_pairwise_lt s) hl fun x => by simpa using h x

theorem sourceIndex_bijOn (n : ℕ) :
    Set.BijOn (fun i : Fin n => (i : ℕ) + 1) Set.univ (Set.Icc 1 n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    have hi := i.isLt
    show 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ n
    constructor <;> omega
  · intro a _ b _ h
    have h' : (a : ℕ) + 1 = (b : ℕ) + 1 := h
    exact Fin.ext (by omega)
  · intro k hk
    rw [Set.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩, Set.mem_univ _, ?_⟩
    show k - 1 + 1 = k
    omega

theorem length_sort_eq_card {n : ℕ} (I : Finset (Fin n)) : I.sort.length = I.card := by
  first
  | simp
  | exact Finset.length_sort _

theorem sort_bijOn_nonempty (n : ℕ) :
    Set.BijOn (fun I : Finset (Fin n) => I.sort) {I : Finset (Fin n) | I.Nonempty}
      {l : List (Fin n) | l ≠ [] ∧ l.Pairwise (· < ·)} := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI
    have hI' : I.Nonempty := hI
    obtain ⟨x, hx⟩ := hI'
    show I.sort ≠ [] ∧ List.Pairwise (· < ·) I.sort
    refine ⟨fun h => ?_, sort_pairwise_lt I⟩
    have hx' : x ∈ I.sort := by simpa using hx
    rw [h] at hx'
    simp at hx'
  · intro I _ J _ h
    ext x
    have hx := congrArg (fun l : List (Fin n) => x ∈ l) h
    simpa using hx
  · intro l hl
    have hl' : l ≠ [] ∧ l.Pairwise (· < ·) := hl
    obtain ⟨hne, hpw⟩ := hl'
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨(a :: t).toFinset, ?_, ?_⟩
    · show (a :: t).toFinset.Nonempty
      exact ⟨a, by simp⟩
    · exact sort_eq_of_mem_iff (a :: t).toFinset (a :: t) hpw fun x => by simp

end Skein.Representation.FurtherChecks

end
