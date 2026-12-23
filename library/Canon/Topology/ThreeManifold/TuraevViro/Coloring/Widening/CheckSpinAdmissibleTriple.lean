import Canon.Topology.ThreeManifold.TuraevViro.Coloring


namespace TuraevViro

open QuantumGroup

theorem isAdmissibleColorTriple_iff_spin (r a b c : ℕ) :
    IsAdmissibleColorTriple r a b c ↔
      ((a : ℚ) / 2 ∈ spinColors r ∧ (b : ℚ) / 2 ∈ spinColors r ∧
          (c : ℚ) / 2 ∈ spinColors r) ∧
        ((a : ℚ) / 2 + (b : ℚ) / 2 ≥ (c : ℚ) / 2 ∧ (b : ℚ) / 2 + (c : ℚ) / 2 ≥ (a : ℚ) / 2 ∧
          (c : ℚ) / 2 + (a : ℚ) / 2 ≥ (b : ℚ) / 2) ∧
        (∃ n : ℤ, (a : ℚ) / 2 + (b : ℚ) / 2 + (c : ℚ) / 2 = n) ∧
        (a : ℚ) / 2 + (b : ℚ) / 2 + (c : ℚ) / 2 ≤ (r : ℚ) - 2 := by
  have hmem : ∀ x : ℕ, (x : ℚ) / 2 ∈ spinColors r ↔ x ∈ levelColors r := by
    intro x
    simp only [spinColors, levelColors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨n, hn, h⟩
      have hq : (n : ℚ) = x := by linarith
      have hnx : n = x := by exact_mod_cast hq
      exact hnx ▸ hn
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hlev : ∀ x : ℕ, x ∈ levelColors r → 2 ≤ r := by
    intro x hx
    simp only [levelColors, Finset.mem_range] at hx
    omega
  rw [hmem a, hmem b, hmem c]
  unfold IsAdmissibleColorTriple
  constructor
  · rintro ⟨ha, hb, hc, h1, h2, h3, ⟨m, hm⟩, h4⟩
    have hr := hlev a ha
    refine ⟨⟨ha, hb, hc⟩, ⟨?_, ?_, ?_⟩, ⟨(m : ℤ), ?_⟩, ?_⟩
    · have h : (c : ℚ) ≤ a + b := by exact_mod_cast h1
      linarith
    · have h : (a : ℚ) ≤ b + c := by exact_mod_cast h2
      linarith
    · have h : (b : ℚ) ≤ c + a := by exact_mod_cast h3
      linarith
    · have h : ((a + b + c : ℕ) : ℚ) = ((m + m : ℕ) : ℚ) := by rw [hm]
      push_cast at h ⊢
      linarith
    · have h : ((a + b + c : ℕ) : ℚ) ≤ ((2 * (r - 2) : ℕ) : ℚ) := by exact_mod_cast h4
      rw [Nat.cast_mul, Nat.cast_sub hr] at h
      push_cast at h
      linarith
  · rintro ⟨⟨ha, hb, hc⟩, ⟨h1, h2, h3⟩, ⟨n, hn⟩, h4⟩
    have hr := hlev a ha
    refine ⟨ha, hb, hc, ?_, ?_, ?_, ?_, ?_⟩
    · have h : (c : ℚ) ≤ a + b := by linarith
      exact_mod_cast h
    · have h : (a : ℚ) ≤ b + c := by linarith
      exact_mod_cast h
    · have h : (b : ℚ) ≤ c + a := by linarith
      exact_mod_cast h
    · have h : ((a + b + c : ℕ) : ℚ) = ((n + n : ℤ) : ℚ) := by
        push_cast
        linarith
      have hz : ((a + b + c : ℕ) : ℤ) = n + n := by exact_mod_cast h
      exact (Int.even_coe_nat (a + b + c)).1 ⟨n, hz⟩
    · have h : ((a + b + c : ℕ) : ℚ) ≤ ((2 * (r - 2) : ℕ) : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_sub hr]
        push_cast
        linarith
      exact_mod_cast h

theorem isAdmissibleColorTriple_iff_spin_of_three_le (r a b c : ℕ) :
    3 ≤ r → (IsAdmissibleColorTriple r a b c ↔
      ((a : ℚ) / 2 ∈ spinColors r ∧ (b : ℚ) / 2 ∈ spinColors r ∧
          (c : ℚ) / 2 ∈ spinColors r) ∧
        ((a : ℚ) / 2 + (b : ℚ) / 2 ≥ (c : ℚ) / 2 ∧ (b : ℚ) / 2 + (c : ℚ) / 2 ≥ (a : ℚ) / 2 ∧
          (c : ℚ) / 2 + (a : ℚ) / 2 ≥ (b : ℚ) / 2) ∧
        (∃ n : ℤ, (a : ℚ) / 2 + (b : ℚ) / 2 + (c : ℚ) / 2 = n) ∧
        (a : ℚ) / 2 + (b : ℚ) / 2 + (c : ℚ) / 2 ≤ (r : ℚ) - 2) :=
  fun _ => isAdmissibleColorTriple_iff_spin r a b c

end TuraevViro

namespace TetrahedralGluing

open QuantumGroup TuraevViro

universe u

theorem isAdmissibleColoring_iff_spin {τ : Type u} (g : TetrahedralGluing τ) (r : ℕ)
    (c : g.Edge → ℕ) :
    g.IsAdmissibleColoring r c ↔
      ∀ (t : τ) (a : Fin 4) (i j k : ℚ),
        i = (g.tetrahedronColoring c t (faceEdge a 0 1) : ℚ) / 2 →
        j = (g.tetrahedronColoring c t (faceEdge a 1 2) : ℚ) / 2 →
        k = (g.tetrahedronColoring c t (faceEdge a 0 2) : ℚ) / 2 →
          (i ∈ spinColors r ∧ j ∈ spinColors r ∧ k ∈ spinColors r) ∧
            (i + j ≥ k ∧ j + k ≥ i ∧ k + i ≥ j) ∧ (∃ n : ℤ, i + j + k = n) ∧
            i + j + k ≤ (r : ℚ) - 2 := by
  unfold IsAdmissibleColoring IsAdmissibleTetrahedronColoring
  constructor
  · rintro h t a i j k rfl rfl rfl
    exact (isAdmissibleColorTriple_iff_spin r _ _ _).1 (h t a)
  · intro h t a
    exact (isAdmissibleColorTriple_iff_spin r _ _ _).2 (h t a _ _ _ rfl rfl rfl)

end TetrahedralGluing
