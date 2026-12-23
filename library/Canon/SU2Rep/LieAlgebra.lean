import Mathlib

/-!
# The Lie algebra `su(2)`

The real vector space of traceless skew-Hermitian `2 × 2` complex matrices, on which `SU(2)` acts
by conjugation (the adjoint action). It is the coefficient space of the twisted cohomology groups
in `Canon.SU2Rep.Cohomology`.
-/

namespace SU2Rep

open Matrix

/-- The Lie algebra `su(2)` of the group `SU(2)`: the real subspace of `2 × 2` complex matrices
`X` that are skew-Hermitian (`Xᴴ = -X`) and have trace zero.

See more: kirillov-jr-lie-groups-lie-algebras p.18
Convention: su(2) is given as a real subspace of the space of 2 × 2 complex matrices, the conjugate transpose being the source's x*; its Lie bracket is the commutator X Y - Y X of matrices, under which it is closed.
-/
def su2 : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {X | Xᴴ = -X ∧ X.trace = 0}
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_add, hX, hY, neg_add]
    · rw [trace_add, hX', hY', add_zero]
  zero_mem' := by simp
  smul_mem' := by
    rintro c X ⟨hX, hX'⟩
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_smul, hX]; simp
    · rw [trace_smul, hX', smul_zero]

end SU2Rep
