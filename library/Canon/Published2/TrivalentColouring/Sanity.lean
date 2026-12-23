/-
Admissible colourings of short combs, and the comparison with the colourings at a level.
-/
import Canon.DAHA.GenusTwo.Macdonald
import Canon.Published2.TrivalentColouring
import Canon.WRT.Colouring

/-!
# Tests of the admissible colourings
-/

namespace Published2.TrivalentColouring.Sanity

variable {V E : Type*} (ends : V → Fin 3 → E) {n : ℕ}

/-- A colouring is admissible when the colours at each vertex form an admissible triple in the sense
of Arthamonov and Shakirov. -/
theorem mem_colourings_iff (σ : E → ℕ) :
    σ ∈ colourings ends ↔ ∀ v, GenusTwoDAHA.IsAdmissible fun i => (σ (ends v i) : ℤ) := by
  refine forall_congr' fun v => ?_
  simp only [GenusTwoDAHA.IsAdmissible, Int.natCast_nonneg, implies_true, true_and]
  refine and_congr (forall_congr' fun i => ?_) ?_
  · exact_mod_cast Iff.rfl
  · exact_mod_cast Iff.rfl

/-- For a finite graph the admissible colourings are the colourings at the even levels. -/
theorem mem_colourings_iff_exists_level [Fintype E] (σ : E → ℕ) :
    σ ∈ colourings ends ↔
      ∃ r, σ ∈ WRT.colourings (2 * r) ends (PEmpty.elim : PEmpty → E) PEmpty.elim := by
  have hr (r : ℕ) : WRT.colourLevel (2 * r) = r := by
    rw [WRT.colourLevel, if_neg (by simp), Nat.mul_div_cancel_left _ two_pos]
  constructor
  · intro h
    have hle (e : E) : σ e ≤ ∑ e, σ e :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    refine ⟨2 * ∑ e, σ e + 2, fun e => ⟨?_, fun h => absurd h (by simp)⟩, fun v => ?_,
      fun x => x.elim⟩
    · have := hle e
      rw [hr]
      omega
    · have h0 : σ (ends v 0) ≤ σ (ends v 1) + σ (ends v 2) := (h v).1 0
      have h1 : σ (ends v 1) ≤ σ (ends v 2) + σ (ends v 0) := (h v).1 1
      have h2 : σ (ends v 2) ≤ σ (ends v 0) + σ (ends v 1) := (h v).1 2
      have h3 := hle (ends v 0)
      have h4 := hle (ends v 1)
      have h5 := hle (ends v 2)
      rw [hr]
      exact ⟨by omega, by omega, by omega, h2, h0, h1, (h v).2, by omega⟩
  · rintro ⟨r, -, h, -⟩ v
    obtain ⟨-, -, -, h2, h0, h1, he, -⟩ := h v
    refine ⟨fun i => ?_, he⟩
    fin_cases i
    exacts [h0, h1, h2]

/-- The colour `1` on all edges is not admissible at any vertex, while the colour `2` is. -/
theorem one_notMem [Nonempty V] : (fun _ => 1) ∉ colourings ends ∧ (fun _ => 2) ∈ colourings ends :=
  ⟨fun h => absurd (h (Classical.arbitrary V)).2 (show ¬Even (1 + 1 + 1) by decide),
    fun _ => ⟨fun _ => show 2 ≤ 2 + 2 by decide, show Even (2 + 2 + 2) by decide⟩⟩

/-- Along the spine of a comb the next colour is the sum of the previous one and of the tooth minus
`2 j`, where `j` is at most each of them. -/
theorem mem_combColourings_iff (σ : Fin (n + 1) ⊕ Fin n → ℕ) :
    σ ∈ combColourings n ↔ ∀ i : Fin n, ∃ j, j ≤ σ (.inl i.castSucc) ∧ j ≤ σ (.inr i) ∧
      σ (.inl i.succ) + 2 * j = σ (.inl i.castSucc) + σ (.inr i) := by
  refine forall_congr' fun i => ?_
  simp only [Fin.forall_fin_succ, Nat.even_iff]
  simp
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, he⟩
    exact ⟨(σ (.inl i.castSucc) + σ (.inr i) - σ (.inl i.succ)) / 2, by omega, by omega, by omega⟩
  · rintro ⟨j, h0, h1, h2⟩
    exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩

/-- The teeth of a comb with three teeth and closed ends form an admissible triple, and every
admissible triple is possible. -/
theorem closedCombColourings_three (a b c : ℕ) :
    (∃ σ ∈ closedCombColourings 3, σ (.inr 0) = a ∧ σ (.inr 1) = b ∧ σ (.inr 2) = c) ↔
      GenusTwoDAHA.IsAdmissible ![(a : ℤ), b, c] := by
  have hadm : GenusTwoDAHA.IsAdmissible ![(a : ℤ), b, c] ↔
      ∃ j, j ≤ a ∧ j ≤ b ∧ c + 2 * j = a + b := by
    simp only [GenusTwoDAHA.IsAdmissible, Fin.forall_fin_succ, Int.even_iff]
    simp
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, he⟩
      exact ⟨(a + b - c) / 2, by omega, by omega, by omega⟩
    · rintro ⟨j, h0, h1, h2⟩
      exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  rw [hadm]
  constructor
  · rintro ⟨σ, ⟨h, h0, h3⟩, rfl, rfl, rfl⟩
    rw [mem_combColourings_iff] at h
    obtain ⟨i, hi, -, hi'⟩ := h 0
    obtain ⟨j, hj, hj', hj''⟩ := h 1
    obtain ⟨k, hk, hk', hk''⟩ := h 2
    change i ≤ σ (.inl 0) at hi
    change σ (.inl 1) + 2 * i = σ (.inl 0) + _ at hi'
    change j ≤ σ (.inl 1) at hj
    change σ (.inl 2) + 2 * j = σ (.inl 1) + _ at hj''
    change k ≤ σ (.inl 2) at hk
    change σ (.inl 3) + 2 * k = σ (.inl 2) + _ at hk''
    change σ (.inl 3) = 0 at h3
    exact ⟨j, by omega, by omega, by omega⟩
  · rintro ⟨j, h0, h1, h2⟩
    refine ⟨Sum.elim ![0, a, c, 0] ![a, b, c], ⟨?_, rfl, rfl⟩, rfl, rfl, rfl⟩
    rw [mem_combColourings_iff]
    intro i
    fin_cases i
    exacts [⟨0, by simp, by simp, by simp⟩, ⟨j, h0, h1, h2⟩, ⟨c, le_rfl, le_rfl, by simp; omega⟩]

end Published2.TrivalentColouring.Sanity
