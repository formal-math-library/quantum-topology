/-
Tests for the Cartan datum of gl_N.
-/
import Canon.QuantumGroup.GlCartan
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

/-!
# Tests for the Cartan datum of `gl_N`

Every entry and symmetriser for all `N`, the entries as dot products of the simple roots of `gl_N`,
the matrices of `gl_2`, `gl_3` and `gl_4`, the empty datum of `gl_1`, and two data of rank two that
differ from that of `gl_3`.
-/

namespace QuantumGroup.GlCartanSanity

/-- The Cartan datum has `2` on the diagonal, `-1` between neighbours, `0` otherwise, and every
symmetriser `1`. -/
theorem cartan_entry (N : ℕ) (i j : Fin (N - 1)) :
    (glCartan N).d i = 1 ∧ (glCartan N).cartan i j =
      if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := by
  refine ⟨rfl, ?_⟩
  simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]

/-- The Cartan matrix is that of the simple roots of `gl_N`: for the simple root
`α_i = ε_i - ε_(i+1)` between the coordinates `i` and `i + 1` of `ℤ ^ N`, the entry at `i`, `j` is
the dot product of `α_i` and `α_j`. -/
theorem cartan_eq_dotProduct (N : ℕ) (i j : Fin (N - 1)) :
    (glCartan N).cartan i j =
      (Pi.single ⟨i, by omega⟩ 1 - Pi.single ⟨i + 1, by omega⟩ 1 : Fin N → ℤ) ⬝ᵥ
        (Pi.single ⟨j, by omega⟩ 1 - Pi.single ⟨j + 1, by omega⟩ 1) := by
  have h : (glCartan N).cartan i j =
      if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := rfl
  rw [h, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  simp only [single_dotProduct, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- For `gl_3` the Cartan matrix has rows `2, -1` and `-1, 2`. -/
theorem cartan_three :
    (glCartan 3).cartan 0 0 = 2 ∧ (glCartan 3).cartan 0 1 = -1 ∧
      (glCartan 3).cartan 1 0 = -1 ∧ (glCartan 3).cartan 1 1 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- For `gl_4` the outer nodes are not joined and the inner one is joined to both. -/
theorem cartan_four :
    (glCartan 4).cartan 0 2 = 0 ∧ (glCartan 4).cartan 0 1 = -1 ∧
      (glCartan 4).cartan 1 2 = -1 ∧ (glCartan 4).cartan 2 1 = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Every symmetriser of `gl_3` is `1`. -/
theorem symmetrisers_three : (glCartan 3).d 0 = 1 ∧ (glCartan 3).d 1 = 1 := ⟨rfl, rfl⟩

/-- `gl_1` has no simple root and `gl_2` has one, of square length `2`. -/
theorem small_ranks : IsEmpty (Fin (1 - 1)) ∧ (glCartan 2).cartan 0 0 = 2 :=
  ⟨inferInstanceAs (IsEmpty (Fin 0)), by decide⟩

/-- The datum of `gl_3` is neither of type `B₂` nor affine of type `A₁`. -/
theorem not_other_rank_two :
    (glCartan 3).cartan 0 1 ≠ CartanDatum.typeB2.cartan 0 1 ∧
      (glCartan 3).cartan 1 0 ≠ CartanDatum.affineA1.cartan 1 0 := by
  constructor <;> decide

end QuantumGroup.GlCartanSanity
