import Canon.Skein.Cluster.FockGoncharov.Seed


namespace ClusterEnsemble.FeedPrintedSeed

theorem feed_iff_printed_seed {I : Type*} [Finite I] (ε : Matrix I I ℤ) (q : I → ℚ) :
    (∃ f : ClusterAlgebra.Feed I, f.ε = ε ∧ ∀ i, (f.d i : ℚ) = q i) ↔
      (∀ i, ∃ n : ℤ, q i = n) ∧ (∀ i, 0 < q i) ∧ ∀ i j, q i * ε i j = -(q j * ε j i) := by
  constructor
  · rintro ⟨f, rfl, hq⟩
    refine ⟨fun i => ⟨f.d i, (hq i).symm⟩, fun i => ?_, fun i j => ?_⟩
    · rw [← hq i]
      exact_mod_cast f.d_pos i
    · rw [← hq i, ← hq j]
      have h' : ((f.ε i j * f.d i : ℤ) : ℚ) = ((-(f.ε j i * f.d j) : ℤ) : ℚ) := by
        exact_mod_cast f.skew i j
      push_cast at h'
      linear_combination h'
  · rintro ⟨hint, hpos, hskew⟩
    choose n hn using hint
    refine ⟨{ ε := ε, d := n, d_pos := fun i => ?_, skew := fun a b => ?_ }, rfl,
      fun i => (hn i).symm⟩
    · have h := hpos i
      rw [hn i] at h
      exact_mod_cast h
    · have h := hskew a b
      rw [hn a, hn b] at h
      have h' : ((ε a b * n a : ℤ) : ℚ) = ((-(ε b a * n b) : ℤ) : ℚ) := by
        push_cast
        linear_combination h
      exact_mod_cast h'

theorem feed_not_seed_d_two_two :
    (∃ f : ClusterAlgebra.Feed (Fin 2), f.ε = 0 ∧ f.d = ![2, 2]) ∧
      ¬ ∃ s : Seed (Fin 2), s.d = ![2, 2] := by
  refine ⟨⟨{ ε := 0
             d := ![2, 2]
             d_pos := fun i => by fin_cases i <;> decide
             skew := fun a b => by simp }, rfl, rfl⟩, ?_⟩
  rintro ⟨s, hs⟩
  have h2 : (2 : ℤ) ∣ Finset.univ.gcd s.d :=
    Finset.dvd_gcd_iff.2 fun i _ => by rw [hs]; fin_cases i <;> simp
  rw [s.gcd_d ⟨0⟩] at h2
  omega

theorem printed_seed_half_not_feed :
    ((∀ i, 0 < (![1 / 2, 1] : Fin 2 → ℚ) i) ∧
      ∀ i j, (![1 / 2, 1] : Fin 2 → ℚ) i * (0 : Matrix (Fin 2) (Fin 2) ℤ) i j =
        -((![1 / 2, 1] : Fin 2 → ℚ) j * (0 : Matrix (Fin 2) (Fin 2) ℤ) j i)) ∧
      ¬ ∃ f : ClusterAlgebra.Feed (Fin 2),
        f.ε = 0 ∧ ∀ i, (f.d i : ℚ) = (![1 / 2, 1] : Fin 2 → ℚ) i := by
  refine ⟨⟨fun i => by fin_cases i <;> norm_num, fun i j => by simp⟩, ?_⟩
  rintro ⟨f, -, hd⟩
  have h0 := hd 0
  simp only [Matrix.cons_val_zero] at h0
  have h2 : ((2 * f.d 0 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    rw [h0]
    norm_num
  have h3 : 2 * f.d 0 = 1 := by exact_mod_cast h2
  omega

end ClusterEnsemble.FeedPrintedSeed

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
