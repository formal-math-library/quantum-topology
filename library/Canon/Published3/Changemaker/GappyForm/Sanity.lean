import Canon.Lemmas.Links3.Changemaker.ChainVectors
import Canon.Published3.Changemaker.GappyForm
import Canon.Published3.Changemaker.ReportedNorms.Sanity
import Canon.Published3.Changemaker.VertexBasis

/-!
# Tests of the standard bases with a gappy vector

* In each form no vector is tight, and `v_g` is the only gappy vector.
* A changemaker of each form, the smallest one or one with `n = g + 1`.
* A gappy vector after vectors that are not built by expansions.
* The changemaker `(1, 1, 2, 2, 3, 7)` has a linear lattice, a gappy and no tight vector, but it is
  missing in the list of the source.
-/

namespace Published3.GappyFormSanity

open Finset Changemaker ReportedNormsSanity

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {g : Fin (n + 1)}

/-- The vector that an expansion adds is just right. -/
theorem isJustRight_of_isExpansionAt (h : IsChangemaker σ) {m : Fin (n + 1)}
    (hm : IsExpansionAt σ m) : IsJustRight σ m := by
  obtain ⟨k, hk, hv, -, -⟩ := hm
  have h0 : (0 : Fin (n + 1)) ≠ m := fun h => by simp [← h] at hk
  have h1 (b : Fin (n + 1)) : runVector k m b =
      (if b = m then -1 else 0) + if b ∈ Ico k m then 1 else 0 := by
    rw [runVector, Pi.add_apply, Pi.neg_apply, Finset.sum_apply]
    simp only [Pi.single_apply, sum_ite_eq]
    split_ifs <;> rfl
  have ht : ¬ IsTight σ m := fun ht => by
    have h2 := (congrFun hv 0).trans (h1 0)
    rw [standardVector, if_pos ht, if_neg h0] at h2
    simp [Finset.sum_apply, Pi.single_apply, h0] at h2
    split_ifs at h2 <;> omega
  have h2 : changeSet σ m = Ico k m := by
    ext b
    have h3 := (standardVector_apply h ht b).symm.trans ((congrFun hv b).trans (h1 b))
    obtain rfl | hb := eq_or_ne b m
    · have h4 : b ∉ changeSet σ b := fun h4 => by simpa using (changeSet_spec h ht).1 h4
      simp [h4]
    · rw [if_neg hb, if_neg hb, zero_add] at h3
      split_ifs at h3 with h4 h5 h5 <;> simp_all
  exact ⟨ht, by rw [h2, coe_Ico]; exact Set.ordConnected_Ico⟩

/-- All vectors except `v_g` are just right. -/
theorem isJustRight (h : IsChangemaker σ) (hg : IsGappyForm σ g) {i : Fin (n + 1)} (hi : i ≠ 0)
    (hig : i ≠ g) : IsJustRight σ i := by
  have h1 : i ∉ ({g} : Finset (Fin (n + 1))) := by simpa using hig
  cases hg with
  | expansions k hn _ he _ =>
    refine isJustRight_of_isExpansionAt h (he i (lt_of_le_of_ne ?_ hig) hi)
    rw [Fin.le_def, hn]
    omega
  | empty₁ s _ _ _ hl => exact (hl i hi h1).1
  | empty₃ s _ _ hl => exact (hl i hi h1).1
  | empty₄ j _ _ hl => exact (hl i hi h1).1
  | empty₅ j _ hl => exact (hl i hi h1).1
  | base₁ s _ _ hl => exact (hl i hi h1).1
  | base₂ _ hl => exact (hl i hi h1).1
  | base₃ s _ _ _ hl => exact (hl i hi h1).1
  | triangle s _ _ _ hl => exact (hl i hi h1).1

/-- The vector `v_g` is gappy. -/
theorem isGappy_self (h : IsChangemaker σ) (hg : IsGappyForm σ g) : IsGappy σ g := by
  cases hg <;> exact isGappy h ‹_›

/-- **In each form** no vector is tight, and `v_g` is the only gappy vector. -/
theorem isGappy_iff (h : IsChangemaker σ) (hg : IsGappyForm σ g) {i : Fin (n + 1)} (hi : i ≠ 0) :
    ¬ IsTight σ i ∧ (IsGappy σ i ↔ i = g) := by
  obtain rfl | hig := eq_or_ne i g
  · exact ⟨(isGappy_self h hg).1, iff_of_true (isGappy_self h hg) rfl⟩
  · have h1 := isJustRight h hg hi hig
    exact ⟨h1.1, iff_of_false (fun h2 => h2.2 h1.2) hig⟩

section Examples

theorem isGappyForm_expansions : IsGappyForm ![1, 1, 2, 2, 3] 4 :=
  .expansions 1 rfl ⟨by decide, by decide, by decide +kernel⟩ (by decide +kernel)
    (by decide +kernel)

theorem isGappyForm_empty₁ : IsGappyForm ![1, 1, 2, 2, 5, 8] 5 :=
  .empty₁ 2 le_rfl (by decide) ⟨by decide, by decide, by decide +kernel⟩
    (isReportedBy_of ![0, 0, 0, 2, 1, 0] (by decide +kernel))

theorem isGappyForm_empty₃ : IsGappyForm ![1, 1, 2, 3, 5, 7] 5 :=
  .empty₃ 2 le_rfl ⟨by decide, by decide, by decide +kernel⟩
    (isReportedBy_of ![0, 0, 0, 1, 2, 0] (by decide +kernel))

theorem isGappyForm_empty₄ : IsGappyForm ![1, 1, 2, 3, 5, 9] 5 :=
  .empty₄ 3 (by decide) ⟨by decide, by decide, by decide +kernel⟩
    (isReportedBy_of ![0, 0, 0, 1, 2, 0] (by decide +kernel))

theorem isGappyForm_empty₅ : IsGappyForm ![1, 1, 2, 3, 4, 7] 4 :=
  .empty₅ 3 ⟨by decide, by decide, by decide +kernel⟩
    (isReportedBy_of ![0, 0, 0, 1, 0, 3] (by decide +kernel))

theorem isGappyForm_base₁ : IsGappyForm ![1, 1, 2, 3, 6, 8] 5 :=
  .base₁ 2 le_rfl ⟨by decide, by decide, by decide +kernel⟩
    (isReportedBy_of ![0, 0, 0, 1, 1, 0] (by decide +kernel))

theorem isGappyForm_base₂ : IsGappyForm ![1, 1, 2, 4, 5, 9] 4 :=
  .base₂ ⟨by decide, by decide, by decide +kernel⟩
    (isReportedBy_of ![0, 0, 0, 0, 0, 3] (by decide +kernel))

theorem isGappyForm_base₃ : IsGappyForm ![1, 1, 2, 2, 4, 7] 5 :=
  .base₃ 2 le_rfl (by decide) ⟨by decide, by decide, by decide +kernel⟩
    (isReportedBy_of ![0, 0, 0, 2, 2, 0] (by decide +kernel))

theorem isGappyForm_triangle : IsGappyForm ![1, 1, 2, 2, 3, 8] 4 :=
  .triangle 2 le_rfl rfl ⟨by decide, by decide, by decide +kernel⟩
    (isReportedBy_of ![0, 0, 0, 2, 0, 1] (by decide +kernel))

/-- The numbers `(1, 1, 2, 4, 4, 6)` are a changemaker. -/
theorem isChangemaker_base : IsChangemaker ![1, 1, 2, 4, 4, 6] where
  zero_eq := rfl
  monotone := by decide
  exists_sum_eq k h0 h1 := by
    have h2 : k ≤ 18 := h1
    have h3 : ∀ k : Fin 19, ∃ A : Finset (Fin 6), ∑ i ∈ A, ![1, 1, 2, 4, 4, 6] i = (k : ℤ) := by
      decide +kernel
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact h3 ⟨m, by omega⟩

/-- The vectors before the gappy vector `v₅ = -e₅ + e₄ + e₂` of this changemaker are not built by
expansions, and it has none of the forms. -/
theorem not_isGappyForm_base : ¬ IsGappyForm ![1, 1, 2, 4, 4, 6] 5 := fun hg => by
  have hu {k j : ℕ} (h : IsGappyWith ![1, 1, 2, 4, 4, 6] 5 k j) : k = 2 ∧ j = 4 :=
    isGappyWith_unique isChangemaker_base h ⟨by decide, by decide, by decide +kernel⟩
  cases hg with
  | expansions k _ _ he => exact absurd (he 3 (by decide) (by decide)) (by decide +kernel)
  | empty₁ s hs hg h =>
    have h2 : s + 2 < 5 := hg
    have h3 := hu h
    omega
  | empty₃ s hs h hl =>
    obtain ⟨rfl, -⟩ := hu h
    exact absurd (hl 3 (by decide) (by decide)).2 (by decide +kernel)
  | empty₄ j hg h =>
    have h3 := hu h
    omega
  | empty₅ j h hl =>
    have h3 := hu h
    omega
  | base₁ s hs h hl =>
    obtain ⟨rfl, -⟩ := hu h
    exact absurd (hl 3 (by decide) (by decide)).2 (by decide +kernel)
  | base₂ h hl =>
    have h3 := hu h
    omega
  | base₃ s hs hg h =>
    have h2 : s + 2 < 5 := hg
    have h3 := hu h
    omega
  | triangle s hs hg h hl =>
    obtain rfl : s = 3 := by
      have h2 : 5 = s + 2 := hg
      omega
    exact absurd (hl 2 (by decide) (by decide)).2 (by decide +kernel)

/-- The numbers `(1, 1, 2, 2, 3, 5)` are a changemaker. -/
theorem isChangemaker_short : IsChangemaker ![1, 1, 2, 2, 3, 5] where
  zero_eq := rfl
  monotone := by decide
  exists_sum_eq k h0 h1 := by
    have h2 : k ≤ 14 := h1
    have h3 : ∀ k : Fin 15, ∃ A : Finset (Fin 6), ∑ i ∈ A, ![1, 1, 2, 2, 3, 5] i = (k : ℤ) := by
      decide +kernel
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact h3 ⟨m, by omega⟩

/-- The vector `v_{s+2}` with the norm `3` is not the gappy vector `v₄ = -e₄ + e₃ + e₁` itself. -/
theorem not_isGappyForm_short : ¬ IsGappyForm ![1, 1, 2, 2, 3, 5] 4 := fun hg => by
  have hu {k j : ℕ} (h : IsGappyWith ![1, 1, 2, 2, 3, 5] 4 k j) : k = 1 ∧ j = 3 :=
    isGappyWith_unique isChangemaker_short h ⟨by decide, by decide, by decide +kernel⟩
  cases hg with
  | expansions k hn => exact absurd hn (by decide)
  | empty₁ s hs hg =>
    have h2 : s + 2 < 4 := hg
    omega
  | empty₃ s hs h =>
    have h2 := hu h
    omega
  | empty₄ j hg h =>
    have h2 : j + 1 < 4 := hg
    have h3 := hu h
    omega
  | empty₅ j h hl =>
    obtain ⟨-, rfl⟩ := hu h
    exact absurd (hl 3 (by decide) (by decide)).2 (by decide +kernel)
  | base₁ s hs h =>
    have h2 := hu h
    omega
  | base₂ h hl => exact absurd (hl 3 (by decide) (by decide)).2 (by decide +kernel)
  | base₃ s hs hg =>
    have h2 : s + 2 < 4 := hg
    omega
  | triangle s hs hg h hl =>
    obtain rfl : s = 2 := by
      have h2 : 4 = s + 2 := hg
      omega
    exact absurd (hl 5 (by decide) (by decide)).2 (by decide +kernel)

/-- The numbers `(1, 1, 2, 2, 3, 7)` are a changemaker. -/
theorem isChangemaker_missing : IsChangemaker ![1, 1, 2, 2, 3, 7] where
  zero_eq := rfl
  monotone := by decide
  exists_sum_eq k h0 h1 := by
    have h2 : k ≤ 16 := h1
    have h3 : ∀ k : Fin 17, ∃ A : Finset (Fin 6), ∑ i ∈ A, ![1, 1, 2, 2, 3, 7] i = (k : ℤ) := by
      decide +kernel
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact h3 ⟨m, by omega⟩

/-- Its lattice is linear, with the vertex basis `-v₁, -(v₃ + v₄), v₃, v₂, v₅`. -/
theorem isVertexBasis_missing :
    IsVertexBasis (LinearMap.ker ((dotProductBilin ℤ ℤ).flip ![1, 1, 2, 2, 3, 7]))
      [![-1, 1, 0, 0, 0, 0], ![0, -1, -1, 0, 1, 0], ![0, 0, 1, -1, 0, 0], ![1, 1, -1, 0, 0, 0],
        ![0, 0, 1, 1, 1, -1]] := by
  refine ⟨le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    change v ⬝ᵥ ![1, 1, 2, 2, 3, 7] = 0
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
  · have h : v 0 + v 1 + 2 * v 2 + 2 * v 3 + 3 * v 4 + 7 * v 5 = 0 := by
      have h1 : v ⬝ᵥ ![1, 1, 2, 2, 3, 7] = 0 := hv
      simp [dotProduct, Fin.sum_univ_succ] at h1
      linarith
    have h2 : v = (-v 0 - v 2 - v 3 - v 4 - 3 * v 5) • ![-1, 1, 0, 0, 0, 0] +
        ((v 4 + v 5) • ![0, -1, -1, 0, 1, 0] + ((-v 3 - v 5) • ![0, 0, 1, -1, 0, 0] +
          ((-v 2 - v 3 - v 4 - 3 * v 5) • ![1, 1, -1, 0, 0, 0] +
            -v 5 • ![0, 0, 1, 1, 1, -1]))) := by
      ext i
      fin_cases i <;> simp <;> linarith
    rw [h2]
    refine Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_
      (Submodule.add_mem _ ?_ ?_))) <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
  · ext i j
    rw [linearLattice_apply]
    fin_cases i <;> fin_cases j <;> rfl

/-- It has a gappy and no tight vector. -/
theorem isGappyWith_missing : IsGappyWith ![1, 1, 2, 2, 3, 7] 4 1 3 :=
  ⟨by decide, by decide, by decide +kernel⟩

/-- **It is missing** in the list of the source. -/
theorem not_isGappyForm_missing (g : Fin 6) : ¬ IsGappyForm ![1, 1, 2, 2, 3, 7] g := fun hg => by
  have h1 : (4 : Fin 6) = g := ((isGappy_iff isChangemaker_missing hg (by decide)).2).1
    (isGappy isChangemaker_missing isGappyWith_missing)
  subst h1
  have hu {k j : ℕ} (h : IsGappyWith ![1, 1, 2, 2, 3, 7] 4 k j) : k = 1 ∧ j = 3 :=
    isGappyWith_unique isChangemaker_missing h isGappyWith_missing
  cases hg with
  | expansions k hn => exact absurd hn (by decide)
  | empty₁ s hs hg =>
    have h2 : s + 2 < 4 := hg
    omega
  | empty₃ s hs h =>
    have h2 := hu h
    omega
  | empty₄ j hg h =>
    have h2 : j + 1 < 4 := hg
    have h3 := hu h
    omega
  | empty₅ j h hl =>
    obtain ⟨-, rfl⟩ := hu h
    exact absurd (hl 3 (by decide) (by decide)).2 (by decide +kernel)
  | base₁ s hs h =>
    have h2 := hu h
    omega
  | base₂ h hl => exact absurd (hl 3 (by decide) (by decide)).2 (by decide +kernel)
  | base₃ s hs hg =>
    have h2 : s + 2 < 4 := hg
    omega
  | triangle s hs hg h hl =>
    obtain rfl : s = 2 := by
      have h2 : 4 = s + 2 := hg
      omega
    exact absurd (hl 5 (by decide) (by decide)).2 (by decide +kernel)

end Examples

end Published3.GappyFormSanity
