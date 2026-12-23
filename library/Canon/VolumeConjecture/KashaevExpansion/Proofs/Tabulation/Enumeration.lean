import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Moves

/-!
# The prime shadows with a small number of crossings

All least pairings are built from the left, and the senses of their crossings are kept when the
shadow is balanced, planar and prime.

* `VolumeConjecture.Expansion.SignedWord.mem_shadows`: the list of shadows is complete.
-/

namespace VolumeConjecture.Expansion.SignedWord

/-- The possible partners of the position `acc.length` among `m` positions, the list `acc` giving
those of the earlier positions. -/
def nextPartners (m : ℕ) (acc : List ℕ) : List ℕ :=
  let k := acc.length
  if acc.contains k then [acc.idxOf k]
  else (List.range m).filter fun j =>
    decide (k < j ∧ j % 2 ≠ k % 2 ∧ (j + 1) % m ≠ k ∧ (k + 1) % m ≠ j) && !acc.contains j

/-- The beginnings of length `k` of the pairings of `m` positions. -/
def pairingPrefixes (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (pairingPrefixes m k).flatMap fun acc =>
      (nextPartners m acc).map fun j => acc ++ [j]

/-- All lists of `n` truth values. -/
def boolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolLists n).flatMap fun l => [false :: l, true :: l]

/-- The least pairings of the positions of `n` crossings with the senses that give balanced,
planar and prime shadows. -/
def shadows (n : ℕ) : List (List ℕ × List Bool) :=
  ((pairingPrefixes (2 * n) (2 * n)).filter fun p => decide (IsLeastPairing p)).flatMap fun p =>
    ((boolLists n).filter fun t => decide (IsBalanced p t) && (decide (IsPlanarShadow p t) &&
      decide (IsPrimeShadow p t))).map fun t => (p, t)

/-- Every list of truth values is found. -/
theorem mem_boolLists (l : List Bool) : l ∈ boolLists l.length := by
  induction l with
  | nil => simp [boolLists]
  | cons b l ih =>
    rw [List.length_cons, boolLists, List.mem_flatMap]
    exact ⟨l, ih, by cases b <;> simp⟩

/-- Every beginning of a shadow pairing is found. -/
theorem IsShadowPairing.take_mem_pairingPrefixes {n : ℕ} {p : List ℕ} (h : IsShadowPairing n p)
    {k : ℕ} (hk : k ≤ 2 * n) : p.take k ∈ pairingPrefixes (2 * n) k := by
  obtain ⟨hlen, hp⟩ := h
  induction k with
  | zero => simp [pairingPrefixes]
  | succ k ih =>
    have hkp : k < p.length := hlen ▸ hk
    obtain ⟨hlt, hinv, hpar, hnext, hnext'⟩ := hp k hk
    have hval : p.getD k 0 = p[k] := by simp [List.getD_eq_getElem?_getD, hkp]
    rw [hval] at hlt hinv hpar hnext hnext'
    rw [pairingPrefixes, List.mem_flatMap]
    refine ⟨p.take k, ih (Nat.le_of_lt hk), ?_⟩
    rw [List.mem_map]
    refine ⟨p[k], ?_, by rw [List.take_succ_eq_append_getElem hkp]⟩
    have hl : (p.take k).length = k := by simp [hkp.le]
    have hmem : ∀ x, x ∈ p.take k ↔ ∃ i, i < k ∧ p.getD i 0 = x := fun x => by
      rw [List.mem_take_iff_getElem]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, by omega, by simp [List.getD_eq_getElem?_getD, (by omega : i < p.length)]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, by omega, by simp [List.getD_eq_getElem?_getD, (by omega : i < p.length)]⟩
    rw [nextPartners]
    simp only [hl]
    split_ifs with hc
    · rw [List.contains_iff_mem, hmem] at hc
      obtain ⟨i, hi, hik⟩ := hc
      obtain ⟨-, hi', -⟩ := hp i (by omega)
      rw [hik, hval] at hi'
      rw [List.mem_singleton]
      have hlt' : (p.take k).idxOf k < k := by
        refine (List.idxOf_lt_length_of_mem ((hmem k).2 ⟨i, hi, hik⟩)).trans_eq hl
      have he : p.getD ((p.take k).idxOf k) 0 = k := by
        have hb : (p.take k).idxOf k < (p.take k).length := hl.symm ▸ hlt'
        have := List.getElem_idxOf hb
        rw [List.getElem_take] at this
        simpa [List.getD_eq_getElem?_getD, (by omega : (p.take k).idxOf k < p.length)] using this
      obtain ⟨-, hj, -⟩ := hp ((p.take k).idxOf k) (by omega)
      rw [he, hval] at hj
      exact hj
    · rw [List.contains_iff_mem, hmem] at hc
      push Not at hc
      rw [List.mem_filter, List.mem_range]
      refine ⟨hlt, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      refine ⟨⟨?_, hpar, hnext, hnext'⟩, ?_⟩
      · rcases Nat.lt_trichotomy k p[k] with h | h | h
        · exact h
        · exact absurd (congrArg (· % 2) h.symm) hpar
        · exact absurd hinv (hc _ h)
      · rw [← Bool.not_eq_true, List.contains_iff_mem, hmem]
        rintro ⟨i, hi, hip⟩
        obtain ⟨-, hi', -⟩ := hp i (by omega)
        rw [hip, hinv] at hi'
        omega

/-- **The list of shadows is complete.** -/
theorem mem_shadows {n : ℕ} {p : List ℕ} {t : List Bool} (hp : IsShadowPairing n p)
    (hl : IsLeastPairing p) (ht : t.length = n) (hb : IsBalanced p t)
    (hplanar : IsPlanarShadow p t) (hprime : IsPrimeShadow p t) : (p, t) ∈ shadows n := by
  have hmem := hp.take_mem_pairingPrefixes (k := 2 * n) le_rfl
  rw [List.take_of_length_le hp.1.le] at hmem
  simp only [shadows, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨p, ⟨hmem, hl⟩, t, ⟨ht ▸ mem_boolLists t, hb, hplanar, hprime⟩, rfl⟩

end VolumeConjecture.Expansion.SignedWord
