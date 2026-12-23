import Canon.Skein.TQFT.ColouringBasisVector.VertexDiagram
import Mathlib.LinearAlgebra.Dimension.Constructions


namespace Spider.CrossinglessMatching

section NatMatching

variable {n : ℕ} {f : ℕ → ℕ} (hlt : ∀ i < n, f i < n) (hinv : ∀ i < n, f (f i) = i)
  (hnc : ∀ i j, i < n → j < n → ¬ (i < j ∧ j < f i ∧ f i < f j))

include hlt hinv hnc

theorem nat_mem_arc (i j : ℕ) (hi : i < n) (hj : j < n) (h1 : i < j) (h2 : j < f i) :
    i < f j ∧ f j < f i := by
  have h3 := hnc i j hi hj
  have h4 := hinv i hi
  have h5 := hinv j hj
  have h6 := hlt j hj
  have h7 := hnc (f j) i h6 hi
  rw [h5] at h7
  constructor
  · by_contra h
    rcases Nat.lt_or_ge (f j) i with h' | h'
    · exact h7 ⟨h', h1, h2⟩
    · have e : f j = i := by omega
      rw [e] at h5
      omega
  · by_contra h
    rcases Nat.lt_or_ge (f i) (f j) with h' | h'
    · exact h3 ⟨h1, h2, h'⟩
    · have e : f j = f i := by omega
      have := congrArg f e
      rw [h5, h4] at this
      omega

theorem nat_fan_eq (s : ℕ) :
    ∀ d i, s - i = d + 1 → s ≤ f i → f i < n →
      (∀ k, i ≤ k → k < s → ¬ (i ≤ f k ∧ f k < s)) →
      (∀ k, s ≤ k → k ≤ f i → ¬ (s ≤ f k ∧ f k ≤ f i)) → f i = 2 * s - 1 - i := by
  intro d
  induction d with
  | zero =>
    intro i hd hs hn h1 h2
    by_contra hne
    have hsn : s < n := by omega
    have hcl := nat_mem_arc hlt hinv hnc i s (by omega) hsn (by omega) (by omega)
    have := h2 s le_rfl (by omega)
    omega
  | succ d ih =>
    intro i hd hs hn h1 h2
    have hi1 : i + 1 < n := by omega
    have hcl := nat_mem_arc hlt hinv hnc i (i + 1) (by omega) hi1 (by omega) (by omega)
    have hs1 : s ≤ f (i + 1) := by
      have := h1 (i + 1) (by omega) (by omega)
      omega
    have e1 : f (i + 1) = 2 * s - 1 - (i + 1) := ih (i + 1) (by omega) hs1 (hlt _ hi1)
      (fun k hk1 hk2 hk3 => h1 k (by omega) hk2 ⟨by omega, hk3.2⟩)
      (fun k hk1 hk2 hk3 => h2 k hk1 (by omega) ⟨hk3.1, by omega⟩)
    by_contra hne
    obtain ⟨q, hq⟩ : ∃ q, q = 2 * s - 1 - i := ⟨_, rfl⟩
    have hqn : q < n := by omega
    have hcl2 := nat_mem_arc hlt hinv hnc i q (by omega) hqn (by omega) (by omega)
    have h2q := h2 q (by omega) (by omega)
    have hfq := hinv q hqn
    have hnc2 := hnc (i + 1) (f q) hi1 (hlt q hqn)
    rw [hfq] at hnc2
    rcases Nat.lt_or_ge (i + 1) (f q) with h | h
    · exact hnc2 ⟨h, by omega, by omega⟩
    · have e : f q = i + 1 := by omega
      rw [e] at hfq
      omega

theorem nat_outer_fan_eq :
    ∀ i, i < f i → f i < n → (∀ k, k ≤ i → i < f k) →
      (∀ k, f i ≤ k → k < n → f k < f i) → f i = n - 1 - i := by
  intro i
  induction i with
  | zero =>
    intro h0 hn h1 h2
    by_contra hne
    have hq : n - 1 < n := by omega
    have h2q := h2 (n - 1) (by omega) hq
    have hfq := hinv (n - 1) hq
    have hnc1 := hnc 0 (f (n - 1)) (by omega) (hlt _ hq)
    rw [hfq] at hnc1
    rcases Nat.eq_zero_or_pos (f (n - 1)) with h | h
    · rw [h] at hfq
      omega
    · exact hnc1 ⟨h, h2q, by omega⟩
  | succ i ih =>
    intro h0 hn h1 h2
    have hi : i < n := by omega
    have hfi := h1 i (by omega)
    have hcl := nat_mem_arc hlt hinv hnc i (i + 1) hi (by omega) (by omega) hfi
    have e1 : f i = n - 1 - i := ih (by omega) (hlt i hi)
      (fun k hk => by have := h1 k (by omega); omega)
      (fun k hk1 hk2 => by have := h2 k (by omega) hk2; omega)
    by_contra hne
    obtain ⟨q, hq⟩ : ∃ q, q = n - 1 - (i + 1) := ⟨_, rfl⟩
    have hqn : q < n := by omega
    have h2q := h2 q (by omega) hqn
    have hfq := hinv q hqn
    have hncA := hnc (f q) i (hlt q hqn) hi
    have hncB := hnc (i + 1) (f q) (by omega) (hlt q hqn)
    rw [hfq] at hncA hncB
    rcases Nat.lt_trichotomy (f q) i with h | h | h
    · exact hncA ⟨h, by omega, by omega⟩
    · rw [h] at hfq
      omega
    · rcases Nat.lt_or_ge (i + 1) (f q) with h' | h'
      · exact hncB ⟨h', by omega, by omega⟩
      · have e : f q = i + 1 := by omega
        rw [e] at hfq
        omega

end NatMatching

theorem nat_eq_vertexPartner {a b c : ℕ} {f : ℕ → ℕ}
    (hlt : ∀ i < a + b + c, f i < a + b + c) (hinv : ∀ i < a + b + c, f (f i) = i)
    (hnc : ∀ i j, i < a + b + c → j < a + b + c → ¬ (i < j ∧ j < f i ∧ f i < f j))
    (hA : ∀ i < a, a ≤ f i) (hB : ∀ i, a ≤ i → i < a + b → f i < a ∨ a + b ≤ f i)
    (hC : ∀ i, a + b ≤ i → i < a + b + c → f i < a + b) :
    ∀ p < a + b + c, f p = vertexPartner a b c p := by
  classical
  have swap : ∀ i j, i < a + b + c → f i = j → f j = i := by
    intro i j hi h
    subst h
    exact hinv i hi
  have AC : ∀ i < a, a + b ≤ f i → f i = a + b + c - 1 - i := fun i hi h =>
    nat_outer_fan_eq hlt hinv hnc i (by have := hA i hi; omega) (hlt i (by omega))
      (fun k hk => by have := hA k (by omega); omega)
      (fun k hk1 hk2 => by have := hC k (by omega) hk2; omega)
  have AB : ∀ i < a, f i < a + b → f i = 2 * a - 1 - i := fun i hi h =>
    nat_fan_eq hlt hinv hnc a (a - i - 1) i (by omega) (hA i hi) (hlt i (by omega))
      (fun k hk1 hk2 hk3 => by have := hA k hk2; omega)
      (fun k hk1 hk2 hk3 => by have := hB k hk1 (by omega); omega)
  have BC : ∀ j, a ≤ j → j < a + b → a + b ≤ f j → f j = 2 * (a + b) - 1 - j :=
    fun j hj1 hj2 h => nat_fan_eq hlt hinv hnc (a + b) (a + b - j - 1) j (by omega) h
      (hlt j (by omega))
      (fun k hk1 hk2 hk3 => by have := hB k (by omega) hk2; omega)
      (fun k hk1 hk2 hk3 => by
        have := hlt j (by omega)
        have := hC k hk1 (by omega)
        omega)
  have Init : ∀ i j, i < j → j < a → a + b ≤ f j → a + b ≤ f i := by
    intro i j hij hja h
    by_contra h'
    have := hA i (by omega)
    exact hnc i j (by omega) (by omega) ⟨hij, by omega, by omega⟩
  obtain ⟨y, hya, hy⟩ : ∃ y ≤ a, ∀ i < a, (a + b ≤ f i ↔ i < y) := by
    have hex : ∃ y, y = a ∨ (y < a ∧ f y < a + b) := ⟨a, Or.inl rfl⟩
    refine ⟨Nat.find hex, ?_, ?_⟩
    · rcases Nat.find_spec hex with h | h <;> omega
    · intro i hi
      constructor
      · intro h
        by_contra h'
        rcases Nat.find_spec hex with h2 | h2
        · omega
        · rcases Nat.lt_or_ge (Nat.find hex) i with h3 | h3
          · have := Init _ _ h3 hi h
            omega
          · have e : Nat.find hex = i := by omega
            rw [e] at h2
            omega
      · intro h
        have := Nat.find_min hex h
        by_contra h'
        exact this (Or.inr ⟨hi, by omega⟩)
  have A1 : ∀ i < y, f i = a + b + c - 1 - i := fun i hi =>
    AC i (by omega) ((hy i (by omega)).2 hi)
  have A2 : ∀ i, y ≤ i → i < a → f i = 2 * a - 1 - i := by
    intro i h1 h2
    refine AB i h2 ?_
    by_contra h
    have := (hy i h2).1 (by omega)
    omega
  have B1 : ∀ j, a ≤ j → j < 2 * a - y → f j = 2 * a - 1 - j := by
    intro j h1 h2
    have e := A2 (2 * a - 1 - j) (by omega) (by omega)
    have e' : 2 * a - 1 - (2 * a - 1 - j) = j := by omega
    rw [e'] at e
    exact swap _ _ (by omega) e
  have B2 : ∀ j, 2 * a - y ≤ j → j < a + b → f j = 2 * (a + b) - 1 - j := by
    intro j h1 h2
    have hja : a ≤ j := by omega
    rcases hB j hja h2 with h | h
    · exfalso
      have e : f (f j) = j := hinv j (by omega)
      have hyf : y ≤ f j := by
        by_contra hc
        have := (hy (f j) h).2 (by omega)
        omega
      have := A2 (f j) hyf h
      omega
    · exact BC j hja h2 h
  have C1 : ∀ j, a + b + c - y ≤ j → j < a + b + c → f j = a + b + c - 1 - j := by
    intro j h1 h2
    have e := A1 (a + b + c - 1 - j) (by omega)
    have e' : a + b + c - 1 - (a + b + c - 1 - j) = j := by omega
    rw [e'] at e
    exact swap _ _ (by omega) e
  have C2 : ∀ j, a + b ≤ j → j < a + b + c - y → f j = 2 * (a + b) - 1 - j := by
    intro j h1 h2
    have hfj := hC j h1 (by omega)
    have e : f (f j) = j := hinv j (by omega)
    rcases Nat.lt_or_ge (f j) a with h | h
    · exfalso
      have hyf := (hy (f j) h).1 (by omega)
      have := A1 (f j) hyf
      omega
    · have := BC (f j) h hfj (by omega)
      omega
  have RB : 2 * a - y ≤ a + b := by
    rcases Nat.lt_or_ge y a with h | h
    · have e := A2 y le_rfl h
      have hl : f y < a + b := by
        by_contra hc
        have := (hy y h).1 (by omega)
        omega
      omega
    · omega
  have RC : a + b ≤ a + b + c - y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · omega
    · have e := A1 (y - 1) (by omega)
      have := (hy (y - 1) (by omega)).2 (by omega)
      omega
  have E1 : 2 * y + b ≤ a + c := by
    rcases Nat.lt_or_ge (2 * a - y) (a + b) with h | h
    · have e := B2 (2 * a - y) le_rfl h
      have hl := hlt (2 * a - y) (by omega)
      have e2 : f (f (2 * a - y)) = 2 * a - y := hinv _ (by omega)
      rcases Nat.lt_or_ge (f (2 * a - y)) (a + b + c - y) with h' | h'
      · omega
      · have := C1 _ h' hl
        omega
    · omega
  have E2 : a + c ≤ 2 * y + b := by
    rcases Nat.lt_or_ge (a + b) (a + b + c - y) with h | h
    · have hj : a + b + c - y - 1 < a + b + c := by omega
      have e := C2 (a + b + c - y - 1) (by omega) (by omega)
      have e2 := hinv _ hj
      rcases Nat.lt_or_ge (f (a + b + c - y - 1)) (2 * a - y) with h' | h'
      · rcases Nat.lt_or_ge (f (a + b + c - y - 1)) a with h'' | h''
        · have h3 := (hy _ h'').1 (by omega)
          have := A1 _ h3
          omega
        · have := B1 _ h'' h'
          omega
      · have hfj := hC _ (by omega) hj
        have := B2 _ h' hfj
        omega
    · omega
  intro p hp
  simp only [vertexPartner]
  rcases Nat.lt_or_ge p y with h1 | h1
  · have := A1 p h1
    split_ifs <;> omega
  rcases Nat.lt_or_ge p a with h2 | h2
  · have := A2 p h1 h2
    split_ifs <;> omega
  rcases Nat.lt_or_ge p (2 * a - y) with h3 | h3
  · have := B1 p h2 h3
    split_ifs <;> omega
  rcases Nat.lt_or_ge p (a + b) with h4 | h4
  · have := B2 p h3 h4
    split_ifs <;> omega
  rcases Nat.lt_or_ge p (a + b + c - y) with h5 | h5
  · have := C2 p h4 h5
    split_ifs <;> omega
  · have := C1 p h5 hp
    split_ifs <;> omega

theorem eq_vertexMatching_of_isClasped {a b c : ℕ} (hc : c ≤ a + b) (hb : b ≤ a + c)
    (ha : a ≤ b + c) (he : Even (a + b + c))
    (m : CrossinglessMatching ([a, b, c] : List ℕ).sum) (hm : m.IsClasped [a, b, c]) :
    m = vertexMatching a b c hc hb ha he := by
  classical
  have hs := sum_three a b c
  let f : ℕ → ℕ := fun k =>
    if h : k < ([a, b, c] : List ℕ).sum then (m.partner ⟨k, h⟩ : ℕ) else k
  have hfk : ∀ k (hk : k < ([a, b, c] : List ℕ).sum), f k = m.partner ⟨k, hk⟩ := by
    intro k hk
    simp only [f]
    rw [dif_pos hk]
  have hlt : ∀ i < a + b + c, f i < a + b + c := by
    intro i hi
    have hi' : i < ([a, b, c] : List ℕ).sum := by omega
    rw [hfk i hi']
    have := (m.partner ⟨i, hi'⟩).2
    omega
  have hinv : ∀ i < a + b + c, f (f i) = i := by
    intro i hi
    have hi' : i < ([a, b, c] : List ℕ).sum := by omega
    rw [hfk i hi', hfk _ (m.partner ⟨i, hi'⟩).2]
    simp only [Fin.eta]
    rw [m.involutive ⟨i, hi'⟩]
  have hnc : ∀ i j, i < a + b + c → j < a + b + c → ¬ (i < j ∧ j < f i ∧ f i < f j) := by
    intro i j hi hj h
    have hi' : i < ([a, b, c] : List ℕ).sum := by omega
    have hj' : j < ([a, b, c] : List ℕ).sum := by omega
    rw [hfk i hi', hfk j hj'] at h
    exact m.noncrossing ⟨i, hi'⟩ ⟨j, hj'⟩ (by simp only [Fin.lt_def]; exact h)
  have hnot : ∀ i (hi : i < ([a, b, c] : List ℕ).sum), ∀ l < 3,
      ¬ (([a, b, c].take l).sum ≤ i ∧ ([a, b, c].take l).sum ≤ f i ∧
        i < ([a, b, c].take (l + 1)).sum ∧ f i < ([a, b, c].take (l + 1)).sum) := by
    intro i hi l hl h
    rw [hfk i hi] at h
    exact hm ⟨i, hi⟩ ⟨l, hl, h⟩
  have hA : ∀ i < a, a ≤ f i := by
    intro i hi
    have n1 := hnot i (by omega) 0 (by norm_num)
    rw [show ([a, b, c].take 0).sum = 0 by simp,
      show ([a, b, c].take (0 + 1)).sum = a by simp] at n1
    omega
  have hB : ∀ i, a ≤ i → i < a + b → f i < a ∨ a + b ≤ f i := by
    intro i hi1 hi2
    have n1 := hnot i (by omega) 1 (by norm_num)
    rw [show ([a, b, c].take 1).sum = a by simp,
      show ([a, b, c].take (1 + 1)).sum = a + b by simp] at n1
    omega
  have hC : ∀ i, a + b ≤ i → i < a + b + c → f i < a + b := by
    intro i hi1 hi2
    have n1 := hnot i (by omega) 2 (by norm_num)
    rw [show ([a, b, c].take 2).sum = a + b by simp,
      show ([a, b, c].take (2 + 1)).sum = a + b + c by simp [add_assoc]] at n1
    have := hlt i hi2
    omega
  apply CrossinglessMatching.ext
  funext i
  apply Fin.ext
  rw [vertexMatching_partner_val, ← hfk i i.2]
  exact nat_eq_vertexPartner hlt hinv hnc hA hB hC i (by have := i.2; omega)

theorem isClasped_iff_eq_vertexMatching {a b c : ℕ} (hc : c ≤ a + b) (hb : b ≤ a + c)
    (ha : a ≤ b + c) (he : Even (a + b + c))
    (m : CrossinglessMatching ([a, b, c] : List ℕ).sum) :
    m.IsClasped [a, b, c] ↔ m = vertexMatching a b c hc hb ha he :=
  ⟨eq_vertexMatching_of_isClasped hc hb ha he m,
    fun h => h ▸ vertexMatching_isClasped hc hb ha he⟩

theorem existsUnique_isClasped_iff (a b c : ℕ) :
    (∃! m : CrossinglessMatching ([a, b, c] : List ℕ).sum, m.IsClasped [a, b, c]) ↔
      c ≤ a + b ∧ b ≤ a + c ∧ a ≤ b + c ∧ Even (a + b + c) := by
  constructor
  · rintro ⟨m, hm, -⟩
    exact (exists_isClasped_iff a b c).1 ⟨m, hm⟩
  · rintro ⟨hc, hb, ha, he⟩
    exact ⟨vertexMatching a b c hc hb ha he, vertexMatching_isClasped hc hb ha he,
      fun m hm => eq_vertexMatching_of_isClasped hc hb ha he m hm⟩

theorem finrank_claspedWebSpace_three (R : Type*) [CommRing R] [Nontrivial R] {a b c : ℕ}
    (hc : c ≤ a + b) (hb : b ≤ a + c) (ha : a ≤ b + c) (he : Even (a + b + c)) :
    Module.finrank R (claspedWebSpace R [a, b, c]) = 1 := by
  classical
  have hS : {m : CrossinglessMatching ([a, b, c] : List ℕ).sum | m.IsClasped [a, b, c]} =
      {vertexMatching a b c hc hb ha he} := by
    ext m
    exact isClasped_iff_eq_vertexMatching hc hb ha he m
  unfold claspedWebSpace
  rw [hS, (Finsupp.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self]
  exact Fintype.card_unique

end Spider.CrossinglessMatching
