import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic

namespace QuantumGroup

/-- Membership in the spin colours of level `r` against the printed set: `x ∈ spinColors r`
holds exactly when `x = n/2` for a natural `n` and `x ≤ (r - 2)/2`, the non-negative
half-integers at most `(r - 2)/2`. It holds for every `r`; the source assumes `r ⩾ 3`.
See more: chen-yang-volume-conjectures-rt-tv, §2.2, unnumbered (before Proposition 2.2).
Catalogue: qt-not-set-of-admissible-colors. -/
theorem mem_spinColors_iff_exists_half (r : ℕ) (x : ℚ) :
    x ∈ spinColors r ↔ ∃ n : ℕ, x = (n : ℚ) / 2 ∧ x ≤ ((r : ℚ) - 2) / 2 := by
  simp only [spinColors, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨n, rfl, ?_⟩
    have h2 : (n : ℚ) + 2 ≤ r := by exact_mod_cast (by omega : n + 2 ≤ r)
    linarith
  · rintro ⟨n, rfl, hle⟩
    refine ⟨n, ?_, rfl⟩
    have h : (n : ℚ) + 2 ≤ r := by linarith
    have h' : n + 2 ≤ r := by exact_mod_cast h
    omega

end QuantumGroup
