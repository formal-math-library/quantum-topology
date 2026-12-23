import Canon.Published.Garside.NormalLanguage
import Canon.Garside.Basic.Sanity
import Canon.Lemmas.Braid.LeftGreedy

/-!
# Tests for the language of `Δ`-normal forms

The letters and the normal forms are computed for the integers with `Δ = 2`. The words of length
one and two in the language are listed for every group. In the braid group on `n ≥ 2` strands, with
the Artin generators and the half twist, there are finitely many letters, they generate the group,
and every braid is represented by exactly one word of the language.
-/

namespace Published.Garside.NormalLanguageSanity

open _root_.Garside Multiplicative

/-! ### Letters -/

section Letters

variable {G : Type*} [Group G] (S : Set G) (Δ : G)

/-- The simple elements are letters. -/
theorem simples_subset_letters : simples S Δ ⊆ letters S Δ :=
  fun _ => Or.inl

/-- The inverse of a letter is a letter, and conversely. -/
theorem inv_mem_letters_iff (a : G) : a⁻¹ ∈ letters S Δ ↔ a ∈ letters S Δ := by
  simp only [letters, Set.mem_ofPred_eq, inv_inv]
  exact or_comm

/-- For the integers with `Δ = 2` the letters are `-2`, `-1`, `0`, `1` and `2`. -/
theorem int_mem_letters_iff (k : ℤ) :
    ofAdd k ∈ letters {ofAdd (1 : ℤ)} (ofAdd 2) ↔ -2 ≤ k ∧ k ≤ 2 := by
  simp only [letters, Set.mem_ofPred_eq, BasicSanity.int_simples, ← ofAdd_neg,
    Set.mem_insert_iff, Set.mem_singleton_iff, ofAdd.injective.eq_iff]
  omega

end Letters

/-! ### Words -/

section Words

variable {G : Type*} [Group G] (S : Set G) (Δ : G)

/-- The word of `Δ ^ 2 * A * B`. -/
theorem normalWord_two (A B : G) : normalWord Δ 2 [A, B] = [Δ, Δ, A, B] := rfl

/-- The word of `Δ ^ (-2) * A * B`. -/
theorem normalWord_neg_two (A B : G) : normalWord Δ (-2) [A, B] = [Δ⁻¹, Δ⁻¹, A, B] := rfl

/-- For the integers with `Δ = 2`, the word of `3 Δ + 1` has three letters `2` and then one letter
`1`. -/
theorem int_normalWord_three :
    normalWord (ofAdd (2 : ℤ)) 3 [ofAdd 1] = [ofAdd 2, ofAdd 2, ofAdd 2, ofAdd 1] := by
  decide

/-- For the integers with `Δ = 2`, the word of `(-3) Δ + 1` has three letters `-2` and then one
letter `1`. -/
theorem int_normalWord_neg_three :
    normalWord (ofAdd (2 : ℤ)) (-3) [ofAdd 1] = [ofAdd (-2), ofAdd (-2), ofAdd (-2), ofAdd 1] := by
  decide

/-- The word of `Δ ^ 0 * A₁ * ⋯ * Aₖ` has the letters `A₁, …, Aₖ`. -/
theorem normalWord_zero (l : List G) : normalWord Δ 0 l = l := rfl

/-- The word of `Δ ^ u * A₁ * ⋯ * Aₖ` represents this element. -/
theorem prod_normalWord (u : ℤ) (l : List G) : (normalWord Δ u l).prod = Δ ^ u * l.prod := by
  cases u with
  | ofNat n => simp [normalWord]
  | negSucc n => simp [normalWord, zpow_negSucc]

/-- The word of `Δ ^ u * A₁ * ⋯ * Aₖ` has `|u| + k` letters. -/
theorem length_normalWord (u : ℤ) (l : List G) :
    (normalWord Δ u l).length = u.natAbs + l.length := by
  cases u with
  | ofNat n => simp [normalWord]
  | negSucc n => simp [normalWord]

end Words

/-! ### The language -/

section Language

variable {G : Type*} [Group G] (S : Set G) (Δ : G)

/-- A word belongs to the language exactly when it spells the left-canonical form of some element
of the group. -/
theorem mem_normalLanguage_iff (w : List G) :
    w ∈ normalLanguage S Δ ↔
      ∃ (W : G) (u : ℤ) (l : List G), IsLeftCanonicalForm S Δ W u l ∧ w = normalWord Δ u l := by
  constructor
  · rintro ⟨u, l, h, hw⟩
    exact ⟨_, u, l, h, hw⟩
  · rintro ⟨W, u, l, h, rfl⟩
    refine ⟨u, l, ?_, rfl⟩
    rwa [prod_normalWord, ← h.2.2]

/-- The words of length one are `Δ`, `Δ⁻¹` and the simple elements other than `1` and `Δ`. -/
theorem singleton_mem_normalLanguage_iff (a : G) :
    [a] ∈ normalLanguage S Δ ↔
      a = Δ ∨ a = Δ⁻¹ ∨ (a ∈ simples S Δ ∧ a ≠ 1 ∧ a ≠ Δ) := by
  rw [mem_normalLanguage_iff]
  constructor
  · rintro ⟨W, u, l, h, hw⟩
    have hlen := congrArg List.length hw
    rw [length_normalWord, List.length_singleton] at hlen
    obtain ⟨hu, hl⟩ | ⟨hu, hl⟩ : u.natAbs = 1 ∧ l.length = 0 ∨ u.natAbs = 0 ∧ l.length = 1 := by
      omega
    · obtain rfl := List.length_eq_zero_iff.1 hl
      obtain rfl | rfl := Int.natAbs_eq_iff.1 hu
      · exact Or.inl (List.singleton_inj.1 hw)
      · exact Or.inr (Or.inl (List.singleton_inj.1 hw))
    · obtain rfl := Int.natAbs_eq_zero.1 hu
      obtain rfl : l = [a] := hw.symm
      exact Or.inr (Or.inr (h.1 a (List.mem_singleton_self a)))
  · rintro (rfl | rfl | h)
    · exact ⟨a ^ (1 : ℤ), 1, [], by simp [IsLeftCanonicalForm], rfl⟩
    · exact ⟨Δ ^ (-1 : ℤ), -1, [], by simp [IsLeftCanonicalForm], rfl⟩
    · exact ⟨a, 0, [a], by simpa [IsLeftCanonicalForm] using h, rfl⟩

/-- The words of length two: a letter `Δ` may follow a letter `Δ`, a letter `Δ⁻¹` may follow a
letter `Δ⁻¹`, a simple element other than `1` and `Δ` may follow both, and it may follow another
one with which it forms a left-weighted pair. -/
theorem pair_mem_normalLanguage_iff (a b : G) :
    [a, b] ∈ normalLanguage S Δ ↔
      (a = Δ ∧ b = Δ) ∨ (a = Δ⁻¹ ∧ b = Δ⁻¹) ∨
        ((b ∈ simples S Δ ∧ b ≠ 1 ∧ b ≠ Δ) ∧
          (a = Δ ∨ a = Δ⁻¹ ∨ (a ∈ simples S Δ ∧ a ≠ 1 ∧ a ≠ Δ) ∧ IsLeftWeighted S Δ a b)) := by
  rw [mem_normalLanguage_iff]
  constructor
  · rintro ⟨W, u, l, h, hw⟩
    have hlen := congrArg List.length hw
    rw [length_normalWord, List.length_cons, List.length_singleton] at hlen
    obtain ⟨hu, hl⟩ | ⟨hu, hl⟩ | ⟨hu, hl⟩ : u.natAbs = 2 ∧ l.length = 0 ∨
        u.natAbs = 1 ∧ l.length = 1 ∨ u.natAbs = 0 ∧ l.length = 2 := by omega
    · obtain rfl := List.length_eq_zero_iff.1 hl
      obtain rfl | rfl := Int.natAbs_eq_iff.1 hu
      · exact Or.inl ⟨(List.cons.inj hw).1, List.singleton_inj.1 (List.cons.inj hw).2⟩
      · exact Or.inr (Or.inl ⟨(List.cons.inj hw).1, List.singleton_inj.1 (List.cons.inj hw).2⟩)
    · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hl
      have hc := h.1 c (List.mem_singleton_self c)
      obtain rfl | rfl := Int.natAbs_eq_iff.1 hu
      · obtain ⟨rfl, hb⟩ := List.cons.inj hw
        obtain rfl := List.singleton_inj.1 hb
        exact Or.inr (Or.inr ⟨hc, Or.inl rfl⟩)
      · obtain ⟨rfl, hb⟩ := List.cons.inj hw
        obtain rfl := List.singleton_inj.1 hb
        exact Or.inr (Or.inr ⟨hc, Or.inr (Or.inl rfl)⟩)
    · obtain rfl := Int.natAbs_eq_zero.1 hu
      obtain rfl : l = [a, b] := hw.symm
      exact Or.inr (Or.inr ⟨h.1 b (by simp), Or.inr (Or.inr ⟨h.1 a (by simp), by
        simpa using h.2.1⟩)⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hb, rfl | rfl | ⟨ha, hab⟩⟩)
    · exact ⟨b ^ (2 : ℤ), 2, [], by simp [IsLeftCanonicalForm], rfl⟩
    · exact ⟨Δ ^ (-2 : ℤ), -2, [], by simp [IsLeftCanonicalForm], rfl⟩
    · exact ⟨a ^ (1 : ℤ) * b, 1, [b], by simpa [IsLeftCanonicalForm] using hb, rfl⟩
    · exact ⟨Δ ^ (-1 : ℤ) * b, -1, [b], by simpa [IsLeftCanonicalForm] using hb, rfl⟩
    · exact ⟨a * b, 0, [a, b], by simp [IsLeftCanonicalForm, ha, hb, hab], rfl⟩

/-- When `Δ` is positive, the words of the language are written with letters. -/
theorem mem_letters_of_mem_normalLanguage (hΔ : Δ ∈ Submonoid.closure S) (w : List G)
    (hw : w ∈ normalLanguage S Δ) : ∀ a ∈ w, a ∈ letters S Δ := by
  obtain ⟨u, l, h, rfl⟩ := hw
  have hΔ' : Δ ∈ simples S Δ := (BasicSanity.delta_mem_simples_iff S Δ).2 hΔ
  intro a ha
  cases u with
  | ofNat n =>
    obtain ha | ha := List.mem_append.1 ha
    · rw [List.eq_of_mem_replicate ha]
      exact Or.inl hΔ'
    · exact Or.inl (h.1 a ha).1
  | negSucc n =>
    obtain ha | ha := List.mem_append.1 ha
    · rw [List.eq_of_mem_replicate ha]
      exact Or.inr (by rwa [inv_inv])
    · exact Or.inl (h.1 a ha).1

/-- For the integers with `Δ = 2` the language consists of the words `2 ⋯ 2`, `2 ⋯ 2 1`,
`-2 ⋯ -2` and `-2 ⋯ -2 1`, the empty word and the word `1` included: there is one for each
integer `k`. -/
theorem int_mem_normalLanguage_iff (w : List (Multiplicative ℤ)) :
    w ∈ normalLanguage {ofAdd (1 : ℤ)} (ofAdd 2) ↔
      ∃ k : ℤ, w = normalWord (ofAdd 2) (k / 2) (List.replicate (k % 2).toNat (ofAdd 1)) := by
  rw [mem_normalLanguage_iff]
  constructor
  · rintro ⟨W, u, l, h, rfl⟩
    obtain ⟨k, rfl⟩ := ofAdd.surjective W
    obtain ⟨rfl, rfl⟩ := (BasicSanity.int_isLeftCanonicalForm_iff k u l).1 h
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨ofAdd k, _, _, (BasicSanity.int_isLeftCanonicalForm_iff k _ _).2 ⟨rfl, rfl⟩, rfl⟩

end Language

/-! ### Braid groups -/

section Braids

open Braid Braid.BraidGroup

/-- The braid group has finitely many letters. -/
theorem braid_finite_letters (n : ℕ) :
    (letters (Set.range (σ : Fin (n - 1) → BraidGroup n)) (garside n)).Finite := by
  have h : (simples (Set.range (σ : Fin (n - 1) → BraidGroup n)) (garside n)).Finite :=
    Set.finite_of_ncard_pos (by
      rw [BasicSanity.classical_ncard_simples]
      exact n.factorial_pos)
  exact h.union (h.preimage inv_injective.injOn)

/-- The letters generate the braid group. -/
theorem braid_closure_letters (n : ℕ) :
    Subgroup.closure (letters (Set.range (σ : Fin (n - 1) → BraidGroup n)) (garside n)) = ⊤ := by
  rw [eq_top_iff, ← BraidGroup.closure_range_σ n]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, rfl⟩
  exact Or.inl (BasicSanity.classical_σ_mem_simples n i)

/-- The square of a generator of the braid group is no letter. -/
theorem braid_σ_mul_σ_notMem_letters (n : ℕ) (i : Fin (n - 1)) :
    σ i * σ i ∉ letters (Set.range σ) (garside n) := by
  rintro (h | h)
  · exact BasicSanity.classical_σ_mul_σ_notMem_simples n i h
  · have h1 := Braid.toAdd_exponentSum_nonneg h.1
    rw [toAdd_exponentSum_inv, toAdd_exponentSum_mul, toAdd_exponentSum_σ] at h1
    omega

/-- Every braid on `n ≥ 2` strands is represented by exactly one word of the language. -/
theorem braid_existsUnique_mem_normalLanguage (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    ∃! w : List (BraidGroup n), w ∈ normalLanguage (Set.range σ) (garside n) ∧ w.prod = W := by
  obtain ⟨⟨u, l⟩, h, huniq⟩ := BasicSanity.classical_existsUnique_isLeftCanonicalForm n hn W
  refine ⟨normalWord (garside n) u l,
    ⟨(mem_normalLanguage_iff _ _ _).2 ⟨W, u, l, h, rfl⟩, ?_⟩, ?_⟩
  · rw [prod_normalWord, ← h.2.2]
  · rintro _ ⟨⟨u', l', h', rfl⟩, hW⟩
    rw [hW] at h'
    have := huniq (u', l') h'
    rw [Prod.mk.injEq] at this
    rw [this.1, this.2]

/-- On at least three strands the word `σᵢ σᵢ` belongs to the language. -/
theorem braid_σ_σ_mem_normalLanguage (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1)) :
    [σ i, σ i] ∈ normalLanguage (Set.range σ) (garside n) :=
  (mem_normalLanguage_iff _ _ _).2
    ⟨_, 0, _, BasicSanity.classical_isLeftCanonicalForm_σ_mul_σ n hn i, rfl⟩

/-- On three strands `σ₀ * σ₁` is a simple element other than `1` and `Δ`. -/
theorem braid_three_σ_mul_σ_proper :
    (σ 0 : BraidGroup 3) * σ 1 ∈ simples (Set.range σ) (garside 3) ∧
      (σ 0 : BraidGroup 3) * σ 1 ≠ 1 ∧ (σ 0 : BraidGroup 3) * σ 1 ≠ garside 3 := by
  refine ⟨BasicSanity.classical_σ_mul_σ_mem_simples 3 0 1 (by decide), fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun x => toAdd (exponentSum 3 x)) h
    simp at this
  · have := congrArg (fun x => toAdd (exponentSum 3 x)) h
    simp [Braid.toAdd_exponentSum_garside] at this

/-- On three strands the word `σ₀ σ₁` does not belong to the language, since the element that it
represents is simple; the word with the one letter `σ₀ * σ₁` does. -/
theorem braid_three_σ_σ_notMem_normalLanguage :
    [(σ 0 : BraidGroup 3), σ 1] ∉ normalLanguage (Set.range σ) (garside 3) ∧
      [(σ 0 : BraidGroup 3) * σ 1] ∈ normalLanguage (Set.range σ) (garside 3) := by
  have h1 : [(σ 0 : BraidGroup 3) * σ 1] ∈ normalLanguage (Set.range σ) (garside 3) :=
    (singleton_mem_normalLanguage_iff _ _ _).2 (Or.inr (Or.inr braid_three_σ_mul_σ_proper))
  refine ⟨fun h => ?_, h1⟩
  have := (braid_existsUnique_mem_normalLanguage 3 (by norm_num) (σ 0 * σ 1)).unique
    ⟨h, by simp⟩ ⟨h1, by simp⟩
  simp at this

/-- On three strands the inverse of `σ₀` is represented by the word of the two letters `Δ⁻¹` and
`σ₀ * σ₁`. -/
theorem braid_three_σ_inv_mem_normalLanguage :
    [(garside 3)⁻¹, σ 0 * σ 1] ∈ normalLanguage (Set.range σ) (garside 3) ∧
      [(garside 3)⁻¹, σ 0 * σ 1].prod = (σ 0 : BraidGroup 3)⁻¹ :=
  ⟨(pair_mem_normalLanguage_iff _ _ _ _).2
    (Or.inr (Or.inr ⟨braid_three_σ_mul_σ_proper, Or.inr (Or.inl rfl)⟩)), by
    simp [Braid.garside_three_eq, mul_assoc]⟩

end Braids

end Published.Garside.NormalLanguageSanity
