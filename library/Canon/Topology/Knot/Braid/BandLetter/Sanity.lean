import Canon.Topology.Knot.Braid.BandLetter
import Canon.Lemmas.Braid.BandInvariants

namespace BraidGroup

variable {n : ℕ}

/-- The pair `(1, 0)` is a band letter of `B_2`: the letter of the source's generator `a_21`. -/
theorem exists_bandLetter_two : ∃ a : BandLetter 2, a.1 = ((1 : Fin 2), (0 : Fin 2)) :=
  ⟨⟨(1, 0), by decide⟩, rfl⟩

/-- A band letter is a pair `(t, s)` with `t > s`: neither the pair `(0, 1)`, written in the
other order, nor the pair `(1, 1)` of a strand with itself is a band letter of `B_2`. -/
theorem not_exists_bandLetter_two :
    (¬ ∃ a : BandLetter 2, a.1 = ((0 : Fin 2), (1 : Fin 2))) ∧
      ¬ ∃ a : BandLetter 2, a.1 = ((1 : Fin 2), (1 : Fin 2)) := by
  constructor
  · rintro ⟨a, h⟩
    have h2 := a.2
    rw [h] at h2
    exact absurd h2 (by decide)
  · rintro ⟨a, h⟩
    have h2 := a.2
    rw [h] at h2
    exact absurd h2 (by decide)

/-- The band letters of `B_3` are the three pairs `(1, 0)`, `(2, 0)` and `(2, 1)`: the letters of
the source's generators `a_21`, `a_31` and `a_32`. -/
theorem bandLetter_three (a : BandLetter 3) :
    a.1 = ((1 : Fin 3), (0 : Fin 3)) ∨ a.1 = ((2 : Fin 3), (0 : Fin 3)) ∨
      a.1 = ((2 : Fin 3), (1 : Fin 3)) := by
  obtain ⟨⟨t, s⟩, h⟩ := a
  revert h
  revert t s
  decide

/-- There are `n (n - 1) / 2` band letters on `n` strands, one for each pair of strands: none
for `n ≤ 1`, one for `n = 2`, three for `n = 3`, six for `n = 4`. -/
theorem card_bandLetter (n : ℕ) : Fintype.card (BandLetter n) = n.choose 2 :=
  Braid.card_bandIndex n

/-- Below the source's range there is no band letter: the braid groups on no strand and on one
strand have no generator. -/
theorem isEmpty_bandLetter_zero_one : IsEmpty (BandLetter 0) ∧ IsEmpty (BandLetter 1) := by
  constructor
  · exact ⟨fun a => a.1.1.elim0⟩
  · refine ⟨fun a => ?_⟩
    have h := a.2
    rw [Subsingleton.elim a.1.2 a.1.1] at h
    exact lt_irrefl _ h

/-- For every two distinct strands there is exactly one band letter joining them. -/
theorem existsUnique_bandLetter_pair {i j : Fin n} (h : i ≠ j) :
    ∃! a : BandLetter n, ({a.1.1, a.1.2} : Set (Fin n)) = {i, j} := by
  rcases lt_or_gt_of_ne h with hij | hij
  · refine ⟨⟨(j, i), hij⟩, Set.pair_comm _ _, ?_⟩
    intro a ha
    have h2 := a.2
    rcases (Set.pair_eq_pair_iff.1 ha) with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · rw [h1, h3] at h2
      exact absurd h2 (lt_asymm hij)
    · exact Subtype.ext (Prod.ext h1 h3)
  · refine ⟨⟨(i, j), hij⟩, rfl, ?_⟩
    intro a ha
    have h2 := a.2
    rcases (Set.pair_eq_pair_iff.1 ha) with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact Subtype.ext (Prod.ext h1 h3)
    · rw [h1, h3] at h2
      exact absurd h2 (lt_asymm hij)

/-- The band letters correspond to the transpositions of the `n` strands: sending the letter
`(t, s)` to the transposition `(s t)`, the image in the symmetric group of the band generator
`a_{ts}`, is injective, and every transposition arises. -/
theorem swap_bandLetter_injective_and_range :
    Function.Injective (fun a : BandLetter n => Equiv.swap a.1.1 a.1.2) ∧
      Set.range (fun a : BandLetter n => Equiv.swap a.1.1 a.1.2) =
        {π : Equiv.Perm (Fin n) | π.IsSwap} := by
  constructor
  · rintro ⟨⟨t, s⟩, hst⟩ ⟨⟨t', s'⟩, hst'⟩ h
    have ht : s = Equiv.swap t' s' t := by
      rw [← show Equiv.swap t s = Equiv.swap t' s' from h, Equiv.swap_apply_left]
    rw [Equiv.swap_apply_def] at ht
    have hst₁ : s < t := hst
    have hst₂ : s' < t' := hst'
    by_cases h1 : t = t'
    · rw [if_pos h1] at ht
      exact Subtype.ext (Prod.ext h1 ht)
    · rw [if_neg h1] at ht
      by_cases h2 : t = s'
      · rw [if_pos h2] at ht
        rw [ht, h2] at hst₁
        exact absurd hst₁ (lt_asymm hst₂)
      · rw [if_neg h2] at ht
        exact absurd hst₁ (ht ▸ lt_irrefl _)
  · ext π
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.1.1, a.1.2, ne_of_gt a.2, rfl⟩
    · rintro ⟨i, j, hij, rfl⟩
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨⟨(j, i), h⟩, Equiv.swap_comm _ _⟩
      · exact ⟨⟨(i, j), h⟩, rfl⟩

/-- The band letters are the indices `Braid.BandIndex` of the band generators of the braid group
`Braid.BraidGroup n`, with the same underlying pairs. -/
theorem exists_equiv_bandIndex :
    ∃ e : BandLetter n ≃ Braid.BandIndex n, ∀ a : BandLetter n, (e a).1 = a.1 :=
  ⟨Equiv.refl _, fun _ => rfl⟩

end BraidGroup
