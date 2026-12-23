import Canon.RepresentationTheory.QuantumGroup.TypeBSymmetriser
import Canon.RepresentationTheory.QuantumGroup.SawinCondition
import Mathlib.Algebra.Lie.Classical

namespace TypeBSymmetriserSanity

open CartanMatrix

/-- At `B_3` the symmetrised Cartan matrix `(d_i a_ij)` is the Gram matrix of the simple roots
for the form with `(α, α) = 2` on the short root: `4` on long roots, `2` on the short one.
See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.1 and Table 1, pdf p. 36.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem gram_typeB_three :
    Matrix.of (fun i j => (typeBSymmetriser 3 i : ℤ) * C 3 i j) =
      !![4, -2, 0; -2, 4, -2; 0, -2, 2] := by
  decide

/-- Any symmetriser of the `B_3` Cartan matrix with `d = 1` at the short node is
`typeBSymmetriser 3`: the normalisation fixes it.
See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.1 and Table 1, pdf p. 36.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem eq_typeBSymmetriser_three (s : (C 3).Symmetriser) (h : s 2 = 1) :
    (s : Fin 3 → ℕ) = typeBSymmetriser 3 := by
  have h01 := s.symm 0 1
  have h12 := s.symm 1 2
  simp only [C, Matrix.of_apply] at h01 h12
  norm_num at h01 h12
  have e2 : s.toFun 2 = 1 := h
  funext i
  fin_cases i <;> simp [typeBSymmetriser_apply] <;> omega

/-- `typeBSymmetriser n` is normalised in Sawin's sense for every rank `n ≥ 1`: positive,
symmetrising, and with some `d_j = 1` (the short root has `(α, α) = 2`).
See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.1 and Table 1, pdf p. 36.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem isNormalised_typeBSymmetriser (n : ℕ) (hn : 1 ≤ n) :
    QuantumGroup.IsNormalisedSymmetriser (C n) (typeBSymmetriser n) := by
  refine ⟨(typeBSymmetriser n).pos, (typeBSymmetriser n).symm, fun _ => ⟨⟨n - 1, by omega⟩, ?_⟩⟩
  rw [typeBSymmetriser_apply]
  simp only [ite_eq_left_iff]
  omega

/-- A mis-reading fails: against Mathlib's untransposed `CartanMatrix.B 2` (the `-2` in the long
node's row) the vector `d = (2, 1)` does not symmetrise.
See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.1 and Table 1, pdf p. 36.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem not_symm_B_two :
    ¬ ∀ i j : Fin 2, (typeBSymmetriser 2 i : ℤ) * B 2 i j = typeBSymmetriser 2 j * B 2 j i := by
  decide

/-- A mis-reading fails: the exchanged normalisation `d = (1, 2)` (long roots of squared length
`2`, short ones `1`) is no symmetriser of `C 2`.
See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.1 and Table 1, pdf p. 36.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem not_symmetriser_one_two (s : (C 2).Symmetriser) : (s : Fin 2 → ℕ) ≠ ![1, 2] := by
  intro hs
  have h01 := s.symm 0 1
  have e0 : s.toFun 0 = 1 := congrFun hs 0
  have e1 : s.toFun 1 = 2 := congrFun hs 1
  simp only [C, Matrix.of_apply] at h01
  norm_num at h01
  omega

/-- At `B_1` (`N = 3`, `so_3 ≅ sl_2`) the symmetriser is `d = (1)` and the Cartan matrix is that
of `A_1`: the colour at `N = 3` meets the `sl_2` datum.
See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.1 and Table 1, pdf p. 36.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem typeB_one : (typeBSymmetriser 1 : Fin 1 → ℕ) = (fun _ => 1) ∧ C 1 = A 1 := by
  refine ⟨?_, C_one⟩
  funext i
  fin_cases i
  rfl

/-- At `B_2` (`N = 5`) the symmetriser is `d = (2, 1)` and `d_0 a_01 = d_1 a_10 = -2`: the value
of `(α_1, α_2)` when the short root has squared length `2`.
See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.1 and Table 1, pdf p. 36.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem typeB_two_pairing :
    (typeBSymmetriser 2 0 : ℤ) * C 2 0 1 = -2 ∧ (typeBSymmetriser 2 1 : ℤ) * C 2 1 0 = -2 := by
  decide

section SoFive

open Matrix

/-- The index of the vector module of `so_5 = typeB (Fin 2) ℚ`: `Unit ⊕ Fin 2 ⊕ Fin 2`.

See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.1, p. 36 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
abbrev Ix := Unit ⊕ Fin 2 ⊕ Fin 2

/-- The coroots of `so_5`: `h_0 = diag(0; 1, -1; -1, 1)` for `α_0 = ε_0 - ε_1`, and
`h_1 = diag(0; 0, 2; 0, -2)` for the short root `α_1 = ε_1` (`α^∨ = 2α/(α, α)`).

See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.1, p. 36 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def so5H : Fin 2 → Matrix Ix Ix ℚ :=
  ![diagonal (Sum.elim (fun _ => 0) (Sum.elim ![1, -1] ![-1, 1])),
    diagonal (Sum.elim (fun _ => 0) (Sum.elim ![0, 2] ![0, -2]))]

/-- The long simple root vector of `so_5` in Mathlib's `JB` basis: `e_0 = E_{0,1} - E_{1',0'}`
for `ε_0 - ε_1`.

See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.1, p. 36 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def so5E0 : Matrix Ix Ix ℚ :=
  of fun a b =>
    if a = .inr (.inl 0) ∧ b = .inr (.inl 1) then 1
    else if a = .inr (.inr 1) ∧ b = .inr (.inr 0) then -1 else 0

/-- The short simple root vector of `so_5` in Mathlib's `JB` basis: `e_1 = 2 E_{1,u} - E_{u,1'}`
for `ε_1` (`u` the `Unit` index).

See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.1, p. 36 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def so5E1 : Matrix Ix Ix ℚ :=
  of fun a b =>
    if a = .inr (.inl 1) ∧ b = .inl () then 2
    else if a = .inl () ∧ b = .inr (.inr 1) then -1 else 0

/-- The simple root vectors `e_0`, `e_1` of `so_5`.

See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.1, p. 36 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def so5E : Fin 2 → Matrix Ix Ix ℚ := ![so5E0, so5E1]

/-- The short root vector `e_1` lies in Mathlib's `typeB (Fin 2) ℚ` (it is skew-adjoint for `JB`).

See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.1, p. 36 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem so5E_one_mem : so5E 1 ∈ LieAlgebra.Orthogonal.typeB (Fin 2) ℚ := by
  rw [LieAlgebra.Orthogonal.typeB, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  ext a b
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp [so5E, so5E1, LieAlgebra.Orthogonal.JB, LieAlgebra.Orthogonal.JD, mul_apply,
      Fintype.sum_sum_type, fromBlocks] <;> fin_cases a <;> fin_cases b <;>
    simp [one_apply]

/-- The coroots `h_i` and the long root vector `e_0` lie in Mathlib's `typeB (Fin 2) ℚ`.

See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.1, p. 36 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem so5H_mem_and_so5E_zero_mem :
    (∀ i, so5H i ∈ LieAlgebra.Orthogonal.typeB (Fin 2) ℚ) ∧
      so5E 0 ∈ LieAlgebra.Orthogonal.typeB (Fin 2) ℚ := by
  simp only [LieAlgebra.Orthogonal.typeB, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> ext a b <;>
      rcases a with a | a | a <;> rcases b with b | b | b <;>
      simp [so5H, LieAlgebra.Orthogonal.JB, LieAlgebra.Orthogonal.JD, mul_apply,
        Fintype.sum_sum_type, fromBlocks] <;> fin_cases a <;> fin_cases b <;>
      simp [one_apply]
  · ext a b
    rcases a with a | a | a <;> rcases b with b | b | b <;>
      simp [so5E, so5E0, LieAlgebra.Orthogonal.JB, LieAlgebra.Orthogonal.JD, mul_apply,
        Fintype.sum_sum_type, fromBlocks] <;> fin_cases a <;> fin_cases b <;>
      simp [one_apply]

/-- In `so_5` the brackets `⁅h_i, e_j⁆ = a_ij • e_j` hold with `a = CartanMatrix.C 2`, the matrix
that `typeBSymmetriser 2` symmetrises: the convention of `LieAlgebra.ChevalleyGenerators`.
See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.1, p. 36 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem so5_lie_h_e (i j : Fin 2) : ⁅so5H i, so5E j⁆ = ((C 2 i j : ℤ) : ℚ) • so5E j := by
  rw [Ring.lie_def]
  fin_cases i <;> fin_cases j <;> ext a b <;>
    rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp [so5H, so5E, so5E0, so5E1, C, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
    fin_cases a <;> fin_cases b <;> norm_num

/-- A mis-reading fails in `so_5`: with Mathlib's untransposed `CartanMatrix.B 2` the bracket
`⁅h_1, e_0⁆` is not `(B 2 1 0) • e_0`.
See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.1, p. 36 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem so5_not_B : ⁅so5H 1, so5E 0⁆ ≠ ((B 2 1 0 : ℤ) : ℚ) • so5E 0 := by
  rw [so5_lie_h_e]
  intro h
  have := congrFun (congrFun h (.inr (.inl 0))) (.inr (.inl 1))
  simp [so5E, so5E0, C, B] at this

end SoFive

end TypeBSymmetriserSanity
