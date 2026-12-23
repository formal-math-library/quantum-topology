import Canon.Skein.Planar.Hadamard
import Mathlib.LinearAlgebra.Matrix.Notation

namespace HadamardEquivalentWidening

open Matrix

/-- The `2 × 2` complex identity and the swap matrix `[[0, 1], [1, 0]]` are Hadamard equivalent
(by the column permutation `0 ↔ 1`, all gauges `1`), and neither is a generalized Hadamard
matrix, though the source defines the relation on (generalized) Hadamard matrices (p. 63).
With an entry `0` neither is a classical Hadamard matrix (entries `±1`) either: this is plain
from the entries and is not part of the statement.
Not degenerate: the permutation moves every column.
See more: Jones, Planar algebras I, p. 63, unnumbered.
Catalogue: qt-def-hadamard-equivalence. -/
theorem hadamardEquivalent_one_swap :
    HadamardEquivalent (1 : Matrix (Fin 2) (Fin 2) ℂ) !![0, 1; 1, 0] ∧
      ¬(1 : Matrix (Fin 2) (Fin 2) ℂ).IsGeneralizedHadamard ∧
      ¬(!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).IsGeneralizedHadamard := by
  have hpos : (0 : ℝ) < (√((2 : ℕ) : ℝ))⁻¹ := by positivity
  refine ⟨⟨1, Equiv.swap 0 1, fun _ => 1, fun _ => 1, by simp, by simp, fun a b => ?_⟩,
    ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [one_apply]
  · rintro ⟨-, h⟩
    have h01 := h 0 1
    rw [one_apply_ne (by decide), norm_zero, Fintype.card_fin] at h01
    linarith
  · rintro ⟨-, h⟩
    have h00 := h 0 0
    simp only [of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one, norm_zero,
      Fintype.card_fin] at h00
    linarith

/-- The printed case given back at `Q = 1`: `[1] ~ [-1]` by the row gauge `-1`, and both are
generalized Hadamard matrices (unitary, entry of modulus `1 = 1/√1`).
See more: jones-planar-algebras-i, p. 63, unnumbered.
Catalogue: qt-def-hadamard-equivalence. -/
theorem hadamardEquivalent_one_neg_one :
    HadamardEquivalent (1 : Matrix (Fin 1) (Fin 1) ℂ) (-1) ∧
      (1 : Matrix (Fin 1) (Fin 1) ℂ).IsGeneralizedHadamard ∧
      (-1 : Matrix (Fin 1) (Fin 1) ℂ).IsGeneralizedHadamard := by
  refine ⟨⟨1, 1, fun _ => -1, fun _ => 1, by simp, by simp, fun a b => ?_⟩,
    ⟨one_mem _, fun a b => ?_⟩, ⟨?_, fun a b => ?_⟩⟩
  · rw [Subsingleton.elim a b]; simp
  · rw [Subsingleton.elim a b]; simp
  · rw [mem_unitaryGroup_iff]; simp
  · rw [Subsingleton.elim a b]; simp

end HadamardEquivalentWidening
