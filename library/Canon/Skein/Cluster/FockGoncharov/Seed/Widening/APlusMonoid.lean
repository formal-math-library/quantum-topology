import Canon.Skein.Cluster.FockGoncharov.Seed


namespace ClusterEnsemble.Seed.WideningAPlusMonoid

theorem exists_seed_b2 :
    ∃ s : Seed (Fin 2), s.frozen = ∅ ∧ s.ε = !![(0 : ℚ), 2; -1, 0] ∧ s.d = ![1, 2] := by
  refine ⟨{ frozen := ∅
            ε := !![(0 : ℚ), 2; -1, 0]
            ε_int := fun i j _ => ⟨!![(0 : ℤ), 2; -1, 0] i j, ?_⟩
            d := ![1, 2]
            d_pos := by decide
            gcd_d := fun _ => by decide
            skew := ?_ }, rfl, rfl, rfl⟩
  · fin_cases i <;> fin_cases j <;> simp
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num

theorem b2_entry_cast (k i : Fin 2) :
    !![(0 : ℚ), 2; -1, 0] k i = ((!![(0 : ℤ), 2; -1, 0] k i : ℤ) : ℚ) := by
  fin_cases k <;> fin_cases i <;> simp

theorem exchangeExponent_of_b2 (s : Seed (Fin 2)) (hε : s.ε = !![(0 : ℚ), 2; -1, 0])
    (k i : Fin 2) (hk : k ∉ s.frozen) :
    s.exchangeExponent k (Seed.integral_row hk) i = !![(0 : ℤ), 2; -1, 0] k i := by
  have h := s.exchangeExponent_cast k (Seed.integral_row hk) i
  rw [hε, b2_entry_cast] at h
  exact_mod_cast h

theorem aPlus_aMinus_zero_nat (s : Seed (Fin 2)) (hε : s.ε = !![(0 : ℚ), 2; -1, 0])
    (h0 : (0 : Fin 2) ∉ s.frozen) :
    s.aPlus 0 (Seed.integral_row h0) ![(2 : ℕ), 3] = 9 ∧ s.aMinus 0 (Seed.integral_row h0) ![(2 : ℕ), 3] = 1 := by
  have t1 : (-2 : ℤ).toNat = 0 := rfl
  have t2 : (2 : ℤ).toNat = 2 := rfl
  simp only [Seed.aPlus, Seed.aMinus, Fin.prod_univ_two, exchangeExponent_of_b2 s hε _ _ h0]
  norm_num [t1, t2]

theorem aPlus_aMinus_one_nat (s : Seed (Fin 2)) (hε : s.ε = !![(0 : ℚ), 2; -1, 0])
    (h1 : (1 : Fin 2) ∉ s.frozen) :
    s.aPlus 1 (Seed.integral_row h1) ![(2 : ℕ), 3] = 1 ∧ s.aMinus 1 (Seed.integral_row h1) ![(2 : ℕ), 3] = 2 := by
  have t1 : (-1 : ℤ).toNat = 0 := rfl
  have t2 : (1 : ℤ).toNat = 1 := rfl
  simp only [Seed.aPlus, Seed.aMinus, Fin.prod_univ_two, exchangeExponent_of_b2 s hε _ _ h1]
  norm_num [t1, t2]

theorem not_isUnit_nat : ¬ IsUnit (![(2 : ℕ), 3] 0) ∧ ¬ IsUnit (![(2 : ℕ), 3] 1) := by
  simp

theorem not_exists_ratio_nat (s : Seed (Fin 2)) (hε : s.ε = !![(0 : ℚ), 2; -1, 0])
    (h1 : (1 : Fin 2) ∉ s.frozen) :
    ¬ ∃ x : ℕ, x * s.aMinus 1 (Seed.integral_row h1) ![(2 : ℕ), 3] = s.aPlus 1 (Seed.integral_row h1) ![(2 : ℕ), 3] := by
  rintro ⟨x, hx⟩
  obtain ⟨hp, hm⟩ := aPlus_aMinus_one_nat s hε h1
  rw [hp, hm] at hx
  omega

theorem widening_witness :
    ∃ s : Seed (Fin 2), ∃ h0 : (0 : Fin 2) ∉ s.frozen, ∃ h1 : (1 : Fin 2) ∉ s.frozen,
      s.aPlus 0 (Seed.integral_row h0) ![(2 : ℕ), 3] = 9 ∧ s.aMinus 0 (Seed.integral_row h0) ![(2 : ℕ), 3] = 1 ∧
      s.aPlus 1 (Seed.integral_row h1) ![(2 : ℕ), 3] = 1 ∧ s.aMinus 1 (Seed.integral_row h1) ![(2 : ℕ), 3] = 2 ∧
      (∀ i, ¬ IsUnit (![(2 : ℕ), 3] i)) ∧
      ¬ ∃ x : ℕ, x * s.aMinus 1 (Seed.integral_row h1) ![(2 : ℕ), 3] = s.aPlus 1 (Seed.integral_row h1) ![(2 : ℕ), 3] := by
  obtain ⟨s, hf, hε, -⟩ := exists_seed_b2
  have h0 : (0 : Fin 2) ∉ s.frozen := by simp [hf]
  have h1 : (1 : Fin 2) ∉ s.frozen := by simp [hf]
  obtain ⟨p0, m0⟩ := aPlus_aMinus_zero_nat s hε h0
  obtain ⟨p1, m1⟩ := aPlus_aMinus_one_nat s hε h1
  refine ⟨s, h0, h1, p0, m0, p1, m1, ?_, not_exists_ratio_nat s hε h1⟩
  intro i
  fin_cases i
  · exact not_isUnit_nat.1
  · exact not_isUnit_nat.2

theorem aPlus_div_aMinus {I : Type*} [Fintype I] (s : Seed I) (k : I) (hk : k ∉ s.frozen)
    {G : Type*} [CommGroup G] (A : I → G) :
    s.aPlus k (Seed.integral_row hk) A / s.aMinus k (Seed.integral_row hk) A = ∏ j, A j ^ s.exchangeExponent k (Seed.integral_row hk) j := by
  rw [Seed.aPlus, Seed.aMinus, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_sub, Int.toNat_sub_toNat_neg]

end ClusterEnsemble.Seed.WideningAPlusMonoid
