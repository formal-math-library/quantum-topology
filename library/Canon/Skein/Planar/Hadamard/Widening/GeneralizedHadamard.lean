import Canon.Skein.Planar.Hadamard

namespace GeneralizedHadamardWidening

open Matrix

/-- The witness: the `0 × 0` complex matrix is generalized Hadamard, although its size `Q = 0`
is excluded by the print, which asks `Q` spins and the value `1/√Q` (so `Q ≥ 1`). Degenerate:
the unitarity holds of the empty matrix and the entry condition is empty; no non-degenerate
witness is to be had, since a finite index type with `Q ≥ 1` elements is the print's case.
See more: jones-planar-algebras-i, p. 62, unnumbered (eq. 2.11.11).
Catalogue: qt-def-generalized-hadamard-matrix. -/
theorem isGeneralizedHadamard_zero_size :
    (0 : Matrix (Fin 0) (Fin 0) ℂ).IsGeneralizedHadamard ∧ ¬0 < Fintype.card (Fin 0) :=
  ⟨⟨by rw [mem_unitaryGroup_iff]; ext i; exact Fin.elim0 i, fun a => Fin.elim0 a⟩,
    by simp⟩

/-- The printed case given back at `Q = 1`: the `1 × 1` identity is generalized Hadamard, its
entry of modulus `1 = 1/√1`, and here `Q = 1` is positive.
See more: jones-planar-algebras-i, p. 62, unnumbered (eq. 2.11.11).
Catalogue: qt-def-generalized-hadamard-matrix. -/
theorem isGeneralizedHadamard_one_fin_one :
    (1 : Matrix (Fin 1) (Fin 1) ℂ).IsGeneralizedHadamard ∧ 0 < Fintype.card (Fin 1) := by
  refine ⟨⟨one_mem _, fun a b => ?_⟩, by simp⟩
  rw [Subsingleton.elim a b, one_apply_eq]
  simp

end GeneralizedHadamardWidening
