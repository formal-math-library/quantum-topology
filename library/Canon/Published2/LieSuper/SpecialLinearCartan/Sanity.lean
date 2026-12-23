/-
Tests for the Cartan matrix of a special linear Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.SuperCenter
import Canon.Published2.LieSuper.SpecialLinear
import Canon.Published2.LieSuper.SpecialLinearCartan
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# Tests for the Cartan matrix of a special linear Lie superalgebra

The coroots as diagonal matrices, of supertrace zero; the Cartan matrix holds the eigenvalues of the
coroots on the root vectors; it is that of type `A` for a space without odd vectors; the two Cartan
matrices of `sl(2|1)`.
-/

namespace Published2.LieSuper.SpecialLinearCartanSanity

open Matrix

variable {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I] {n : ℕ} (ε : I → ZMod 2)
  (σ : Fin (n + 1) ≃ I)

omit [Fintype I] in
/-- A matrix unit has as its degree the sum of the degrees of its indices. -/
theorem single_mem (a b : I) : single a b (1 : K) ∈ parityPart (R := K) ε (ε a + ε b) := by
  intro a' b' h
  rw [single_apply, if_neg]
  rintro ⟨rfl, rfl⟩
  exact h rfl

/-- Value. The coroot `h i` is `E (σ i) (σ i) - E (σ (i + 1)) (σ (i + 1))` if the two basis vectors
have the same degree, and the sum of the two matrix units if not. -/
theorem slCoroot_eq (i : Fin n) : slCoroot ε σ i = single (σ i.castSucc) (σ i.castSucc) (1 : K) +
    single (σ i.succ) (σ i.succ) (if ε (σ i.castSucc) = ε (σ i.succ) then -1 else 1) := by
  rw [slCoroot, _root_.LieSuper.superCommutator_of_mem (single_mem ε _ _) (single_mem ε _ _)]
  have h : ∀ a b : ZMod 2, (a + b).val * (b + a).val = if a = b then 0 else 1 := by decide
  rw [h, single_mul_single_same, single_mul_single_same, mul_one, smul_single]
  ext a b
  split_ifs <;> simp [single_apply] <;> split_ifs <;> simp

/-- Property. The coroots are in `sl(V)`: they have supertrace zero. -/
theorem slCoroot_mem (i : Fin n) : slCoroot ε σ i ∈ specialLinear K ε :=
  LieSuperalgebraB.supertrace_superCommutator ε _ _

/-- Value. The entries of the Cartan matrix: 2 on the diagonal and -1 next to it, except that the
row of two neighbours of different degrees has 0 on the diagonal and 1 after it. -/
theorem slCartanMatrix_apply (i j : Fin n) : slCartanMatrix K ε σ i j =
    if i = j then (if ε (σ i.castSucc) = ε (σ i.succ) then 2 else 0)
    else if (i : ℕ) + 1 = j then (if ε (σ i.castSucc) = ε (σ i.succ) then -1 else 1)
    else if (j : ℕ) + 1 = i then -1 else 0 := by
  have h : ∀ k l : Fin (n + 1), (σ k = σ l) = ((k : ℕ) = l) := fun k l => by
    simp [Fin.ext_iff]
  simp only [slCartanMatrix, of_apply, slCoroot_eq, Matrix.add_apply, single_apply, h, and_self,
    Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

/-- Property. The entries of the Cartan matrix are the eigenvalues of the coroots `h i` on the root
vectors `e j`. -/
theorem superCommutator_slCoroot (i j : Fin n) :
    _root_.LieSuper.superCommutator (parityPart (R := K) ε) (slCoroot ε σ i)
      (single (σ j.castSucc) (σ j.succ) 1) =
        slCartanMatrix K ε σ i j • single (σ j.castSucc) (σ j.succ) 1 := by
  have hd : ∃ d : I → K, slCoroot ε σ i = diagonal d := by
    refine ⟨fun a => slCoroot ε σ i a a, ?_⟩
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · simp
    · rw [diagonal_apply_ne _ hab, slCoroot_eq, Matrix.add_apply, single_apply_of_ne,
        single_apply_of_ne, add_zero]
      all_goals
        rintro ⟨rfl, rfl⟩
        exact hab rfl
  obtain ⟨d, hd⟩ := hd
  have h0 : diagonal d ∈ parityPart (R := K) ε 0 := fun a b hab => by
    rw [diagonal_apply_ne]
    rintro rfl
    exact hab (CharTwo.add_self_eq_zero _)
  have hc : slCartanMatrix K ε σ i j = d (σ j.castSucc) - d (σ j.succ) := by
    simp [slCartanMatrix, hd]
  rw [hc, hd, _root_.LieSuper.superCommutator_of_mem h0 (single_mem ε _ _), ZMod.val_zero, zero_mul,
    pow_zero, one_smul]
  ext a b
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, single_apply]
  split_ifs with h
  · rw [← h.1, ← h.2, smul_eq_mul]
    ring
  · simp

/-- Property. For a space without odd vectors the Cartan matrix is that of type `A`. -/
theorem slCartanMatrix_even (n : ℕ) :
    slCartanMatrix ℤ (fun _ => 0) (Equiv.refl (Fin (n + 1))) = CartanMatrix.A n := by
  ext i j
  rw [slCartanMatrix_apply, CartanMatrix.A, of_apply]
  simp only [if_true]
  split_ifs <;> first | rfl | omega

/-- Example. The Cartan matrix of `sl(2|1)`, with the odd basis vector last. -/
theorem slCartanMatrix_last :
    slCartanMatrix ℤ ![0, 0, 1] (Equiv.refl (Fin 3)) = !![2, -1; -1, 0] := by
  ext i j
  rw [slCartanMatrix_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- Example. The Cartan matrix of `sl(2|1)` with the odd basis vector between the even ones is a
different one. -/
theorem slCartanMatrix_middle :
    slCartanMatrix ℤ ![0, 1, 0] (Equiv.refl (Fin 3)) = !![0, 1; -1, 0] := by
  ext i j
  rw [slCartanMatrix_apply]
  fin_cases i <;> fin_cases j <;> rfl

end Published2.LieSuper.SpecialLinearCartanSanity
