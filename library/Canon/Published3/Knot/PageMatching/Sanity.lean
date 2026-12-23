import Canon.Combinatorics.NoncrossingPartition
import Canon.Published3.Knot.PageMatching
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Setoid.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Tests of the pages of a surface in an open book
-/

namespace Published3.NoncrossingMatching

variable {n : ℕ} {P Q : NoncrossingMatching n}

/-- There are nine ways to join some of four points by arcs without crossings: one with no arc, six
with one arc and two with two arcs. -/
theorem card_four : Nat.card (NoncrossingMatching 4) = 9 := by
  let e : NoncrossingMatching 4 ≃ {f : Fin 4 → Fin 4 // (∀ i, f (f i) = i) ∧
      ∀ i j, i < j → j < f i → f j < f i} :=
    ⟨fun P => ⟨P.partner, P.partner_partner, P.nested⟩, fun f => ⟨f.1, f.2.1, f.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

/-- The arcs of a page do not cross: the pairs of points that they join are the blocks of a
noncrossing partition, and any such partition comes from a page. -/
theorem exists_iff_isNoncrossing {f : Fin n → Fin n} (hf : ∀ i, f (f i) = i)
    {r : Setoid (Fin n)} (hr : ∀ i j, r i j ↔ j = i ∨ j = f i) :
    (∃ P : NoncrossingMatching n, P.partner = f) ↔ r.IsNoncrossing := by
  constructor
  · rintro ⟨P, rfl⟩ a b c d hab hbc hcd hac hbd
    rw [hr] at hac hbd
    obtain rfl := hac.resolve_left (hab.trans hbc).ne'
    obtain rfl := hbd.resolve_left (hbc.trans hcd).ne'
    exact absurd (P.nested a b hab hbc) hcd.not_gt
  · refine fun h => ⟨⟨f, hf, fun i j hij hj => ?_⟩, rfl⟩
    by_contra hlt
    rcases (not_lt.1 hlt).eq_or_lt with he | hlt
    · have := congrArg f he
      rw [hf, hf] at this
      exact hij.ne this
    · have := h i j (f i) (f j) hij hj hlt ((hr _ _).2 (.inr rfl)) ((hr _ _).2 (.inr rfl))
      rcases (hr _ _).1 this with h1 | h1
      · exact hij.ne' h1
      · exact hj.ne h1

/-- After a death two points fewer are joined. -/
theorem IsDeath.card (h : P.IsDeath Q) :
    Nat.card {i // P.partner i ≠ i} = Nat.card {i // Q.partner i ≠ i} + 2 := by
  obtain ⟨i, hi, h1, h2, h3⟩ := h
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [show Finset.univ.filter (fun k => P.partner k ≠ k) =
    insert i (insert (P.partner i) (Finset.univ.filter fun k => Q.partner k ≠ k)) by
      ext k
      by_cases hk : k = i
      · simp [hk, hi]
      by_cases hk' : k = P.partner i
      · simp [hk', P.partner_partner, hi.symm]
      simp [hk, hk', h3 k hk hk']]
  rw [Finset.card_insert_of_notMem (by simp [hi.symm, h1]),
    Finset.card_insert_of_notMem (by simp [h2])]

/-- A saddle can be read backwards. -/
theorem IsSaddle.symm (h : P.IsSaddle Q) : Q.IsSaddle P := by
  obtain ⟨i, j, hi, hj, hij, hij', h1, h2, h3⟩ := h
  refine ⟨i, P.partner i, h1 ▸ hij, h2 ▸ fun e => hij ?_, hi, h1 ▸ hij'.symm, rfl, ?_, ?_⟩
  · rw [← P.partner_partner j, e, P.partner_partner]
  · rw [h1, h2]
  · rw [h1, h2]
    exact fun k ki kp kj kpj => (h3 k ki kj kp kpj).symm

/-- A saddle changes the page. -/
theorem IsSaddle.ne (h : P.IsSaddle Q) : P ≠ Q := by
  rintro rfl
  obtain ⟨i, j, -, -, -, hj, hi, -⟩ := h
  exact hj hi.symm

/-- After a saddle the same points are joined. -/
theorem IsSaddle.partner_eq_iff (h : P.IsSaddle Q) (k : Fin n) :
    Q.partner k = k ↔ P.partner k = k := by
  have key : ∀ {P Q : NoncrossingMatching n}, P.IsSaddle Q → ∀ k, Q.partner k = k → P.partner k = k := by
    rintro P Q ⟨i, j, hi, hj, hij, hij', h1, h2, h3⟩ k hk
    have h4 : Q.partner j = i := by rw [← h1, Q.partner_partner]
    have h5 : Q.partner (P.partner j) = P.partner i := by rw [← h2, Q.partner_partner]
    have h6 : P.partner j ≠ P.partner i := fun e => hij (by
      rw [← P.partner_partner j, e, P.partner_partner])
    by_cases ki : k = i
    · exact absurd (h1.symm.trans (ki ▸ hk)) hij
    by_cases kj : k = j
    · exact absurd (h4.symm.trans (kj ▸ hk)) hij.symm
    by_cases kp : k = P.partner i
    · exact absurd (h2.symm.trans (kp ▸ hk)) h6
    by_cases kq : k = P.partner j
    · exact absurd (h5.symm.trans (kq ▸ hk)) h6.symm
    exact (h3 k ki kj kp kq).symm.trans hk
  exact ⟨key h k, key h.symm k⟩

/-- The order of the pages can be reversed. -/
theorem IsStep.symm (h : P.IsStep Q) : Q.IsStep P := by
  rcases h with rfl | h | h | h
  exacts [.inl rfl, .inr (.inr (.inl h)), .inr (.inl h), .inr (.inr (.inr h.symm))]

/-- Of four points in a row, the first two and the last two are joined, and after a saddle the outer
two and the inner two. -/
theorem exists_isSaddle : ∃ P Q : NoncrossingMatching 4, P.IsSaddle Q ∧ P.partner = ![1, 0, 3, 2] ∧
    Q.partner = ![3, 2, 1, 0] :=
  ⟨⟨![1, 0, 3, 2], by decide, by decide⟩, ⟨![3, 2, 1, 0], by decide, by decide⟩,
    ⟨0, 3, by decide⟩, rfl, rfl⟩

/-- Two arcs cannot go at once. -/
theorem not_isStep (hP : ∀ i, P.partner i ≠ i) (hQ : ∀ i, Q.partner i = i) (hn : 2 < n) :
    ¬P.IsStep Q := by
  rintro (rfl | ⟨i, -, -, -, h⟩ | ⟨i, h, -⟩ | ⟨i, j, -, -, h, -, h', -⟩)
  · exact hP ⟨0, by omega⟩ (hQ _)
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {i, P.partner i}) (t := Finset.univ)
      (Finset.card_le_two.trans_lt (by simpa using hn))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hP k ((h k hk.1 hk.2).symm.trans (hQ k))
  · exact h (hQ i)
  · exact h (h'.symm.trans (hQ i))

end Published3.NoncrossingMatching
