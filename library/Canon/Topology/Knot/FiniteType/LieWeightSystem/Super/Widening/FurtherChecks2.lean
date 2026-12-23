import Canon.Topology.Knot.FiniteType.LieWeightSystem.Super


namespace LieSuperWeightFurtherChecks

open Finset

theorem superKoszulSign_swap_succ {m : ℕ} (i : Fin m) (h : (i : ℕ) + 1 < m)
    (p : Fin m → ZMod 2) :
    (Equiv.swap i ⟨(i : ℕ) + 1, h⟩).superKoszulSign p = -1 ↔
      p i = 1 ∧ p ⟨(i : ℕ) + 1, h⟩ = 1 := by
  set j : Fin m := ⟨(i : ℕ) + 1, h⟩ with hj
  have key : ∀ a b : Fin m, (a < b ∧ Equiv.swap i j b < Equiv.swap i j a) ↔ (a = i ∧ b = j) := by
    intro a b
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    rcases i with ⟨i, hi⟩
    simp only [hj, Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def]
    split_ifs <;> simp_all <;> omega
  have hfilter : (univ.filter fun ab : Fin m × Fin m =>
      ab.1 < ab.2 ∧ Equiv.swap i j ab.2 < Equiv.swap i j ab.1 ∧ p ab.1 = 1 ∧ p ab.2 = 1) =
      if p i = 1 ∧ p j = 1 then {(i, j)} else ∅ := by
    ext ⟨a, b⟩
    have := key a b
    split_ifs with hp
    · simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact this.mp ⟨h1, h2⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨(this.mpr ⟨rfl, rfl⟩).1, (this.mpr ⟨rfl, rfl⟩).2, hp⟩
    · simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨rfl, rfl⟩ := this.mp ⟨h1, h2⟩
      exact hp ⟨h3, h4⟩
  rw [Equiv.Perm.superKoszulSign, hfilter]
  split_ifs with hp
  · simp [hp]
  · simp only [card_empty, pow_zero, hp, iff_false]
    decide

theorem superKoszulSign_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (p : Fin m → ZMod 2) :
    (σ * τ).superKoszulSign p = σ.superKoszulSign (p ∘ τ.symm) * τ.superKoszulSign p := by
  have hprod : ∀ (π : Equiv.Perm (Fin m)) (q : Fin m → ZMod 2), π.superKoszulSign q =
      ∏ x ∈ univ.filter (fun ab : Fin m × Fin m => ab.1 < ab.2 ∧ q ab.1 = 1 ∧ q ab.2 = 1),
        (if π x.2 < π x.1 then -1 else 1 : ℤˣ) := by
    intro π q
    rw [Equiv.Perm.superKoszulSign, prod_ite, prod_const_one, mul_one, prod_const,
      filter_filter]
    congr 2
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and]
    tauto
  let srt : Equiv.Perm (Fin m) → Fin m × Fin m → Fin m × Fin m := fun π x =>
    if π x.1 < π x.2 then (π x.1, π x.2) else (π x.2, π x.1)
  have hmem : ∀ (π : Equiv.Perm (Fin m)) (q r : Fin m → ZMod 2), (∀ a, r (π a) = q a) →
      ∀ x ∈ univ.filter (fun ab : Fin m × Fin m => ab.1 < ab.2 ∧ q ab.1 = 1 ∧ q ab.2 = 1),
        srt π x ∈
          univ.filter (fun ab : Fin m × Fin m => ab.1 < ab.2 ∧ r ab.1 = 1 ∧ r ab.2 = 1) := by
    rintro π q r hr ⟨a, b⟩ hab
    simp only [mem_filter, mem_univ, true_and] at hab ⊢
    obtain ⟨hlt, ha, hb⟩ := hab
    have hne : π a ≠ π b := π.injective.ne hlt.ne
    simp only [srt]
    split_ifs with hc
    · exact ⟨hc, by rw [hr, ha], by rw [hr, hb]⟩
    · refine ⟨lt_of_le_of_ne (not_lt.mp hc) hne.symm, by rw [hr, hb], by rw [hr, ha]⟩
  have hinv : ∀ (π : Equiv.Perm (Fin m)) (x : Fin m × Fin m), x.1 < x.2 →
      srt π.symm (srt π x) = x := by
    rintro π ⟨a, b⟩ hlt
    have hne : π a ≠ π b := π.injective.ne hlt.ne
    simp only [srt]
    split_ifs with h1 h2 h2 <;>
      simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at h2 ⊢ <;>
      first
        | exact ⟨rfl, rfl⟩
        | exact absurd hlt h2
        | exact absurd (lt_trans h2 hlt) (lt_irrefl _)
  have hbij : ∏ y ∈ univ.filter (fun ab : Fin m × Fin m =>
        ab.1 < ab.2 ∧ (p ∘ τ.symm) ab.1 = 1 ∧ (p ∘ τ.symm) ab.2 = 1),
        (if σ y.2 < σ y.1 then -1 else 1 : ℤˣ) =
      ∏ x ∈ univ.filter (fun ab : Fin m × Fin m => ab.1 < ab.2 ∧ p ab.1 = 1 ∧ p ab.2 = 1),
        (if σ (srt τ x).2 < σ (srt τ x).1 then -1 else 1 : ℤˣ) := by
    symm
    refine prod_nbij' (srt τ) (srt τ.symm)
      (hmem τ p (p ∘ τ.symm) fun a => by simp)
      (hmem τ.symm (p ∘ τ.symm) p fun a => by simp) ?_ ?_ fun _ _ => rfl
    · intro x hx
      exact hinv τ x (mem_filter.mp hx).2.1
    · intro x hx
      have := hinv τ.symm x (mem_filter.mp hx).2.1
      rwa [Equiv.symm_symm] at this
  rw [hprod, hprod, hprod, hbij, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  rintro ⟨a, b⟩ hab
  obtain ⟨hlt, -, -⟩ := (mem_filter.mp hab).2
  have h1 : τ a ≠ τ b := τ.injective.ne hlt.ne
  have h2 : σ (τ a) ≠ σ (τ b) := σ.injective.ne h1
  by_cases hc : τ a < τ b
  · have hs : srt τ (a, b) = (τ a, τ b) := if_pos hc
    rw [hs]
    simp [Equiv.Perm.mul_apply, lt_asymm hc]
    exact if_congr Iff.rfl rfl rfl
  · have hs : srt τ (a, b) = (τ b, τ a) := if_neg hc
    have hc' : τ b < τ a := lt_of_le_of_ne (not_lt.mp hc) h1.symm
    rw [hs]
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · simp [Equiv.Perm.mul_apply, hc', h3, lt_asymm h3]
    · simp [Equiv.Perm.mul_apply, hc', h3, lt_asymm h3]

end LieSuperWeightFurtherChecks
