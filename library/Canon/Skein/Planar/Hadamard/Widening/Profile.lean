import Canon.Skein.Planar.Hadamard

namespace ProfileWidening

open Matrix

/-- The witness: the profile matrix of the `2 × 2` complex identity, which is not a generalized
Hadamard matrix (an entry `0` is not of modulus `1/√2`), has the entry
`Prof(1)^{0,0}_{0,0} = 1`, and `1 ≠ 1/2`; that `1/2` is the value there for a generalized Hadamard
matrix of
size `2` is not proved in this file. Not degenerate: the entry is computed from the definition.
See more: jones-planar-algebras-i, Definition 2.11.13.
Catalogue: qt-def-profile-matrix-of-a-generalized-hadamard-matrix. -/
theorem profile_one_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℂ).profile (0, 0) (0, 0) = 1 ∧
      (1 : ℂ) ≠ (Fintype.card (Fin 2) : ℂ)⁻¹ ∧
      ¬(1 : Matrix (Fin 2) (Fin 2) ℂ).IsGeneralizedHadamard := by
  refine ⟨by simp [profile, one_apply], by norm_num, ?_⟩
  rintro ⟨-, h⟩
  have h01 := h 0 1
  rw [one_apply_ne (by decide), norm_zero, Fintype.card_fin] at h01
  have hpos : (0 : ℝ) < (√((2 : ℕ) : ℝ))⁻¹ := by positivity
  linarith

/-- An instance inside the printed case, at `Q = 1`: the `1 × 1` identity is generalized Hadamard
and its
profile entry is `1 = 1/Q`.
See more: jones-planar-algebras-i, Definition 2.11.13.
Catalogue: qt-def-profile-matrix-of-a-generalized-hadamard-matrix. -/
theorem profile_one_fin_one :
    (1 : Matrix (Fin 1) (Fin 1) ℂ).IsGeneralizedHadamard ∧
      (1 : Matrix (Fin 1) (Fin 1) ℂ).profile (0, 0) (0, 0) = (Fintype.card (Fin 1) : ℂ)⁻¹ := by
  refine ⟨⟨one_mem _, fun a b => ?_⟩, by simp [profile]⟩
  rw [Subsingleton.elim a b]
  simp

end ProfileWidening
