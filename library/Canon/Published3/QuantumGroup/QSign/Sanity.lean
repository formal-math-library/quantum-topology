/-
Tests for the quantum sign.
-/
import Canon.Lemmas.QuantumMatrix.Det
import Canon.Published3.QuantumGroup.QSign

/-!
# Tests for the quantum sign
-/

namespace Published3.QSignSanity

open QuantumGroup

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The identity has the quantum sign one. -/
theorem qSign_id (q : R) : qSign q (id : Fin n → Fin n) = 1 := by
  rw [qSign, if_pos Function.injective_id, inversions_id, pow_zero]

/-- For `q = 1` the quantum sign of a permutation is its sign. -/
theorem qSign_one (σ : Equiv.Perm (Fin n)) : qSign (1 : R) σ = ((σ.sign : ℤ) : R) := by
  rw [qSign, if_pos σ.injective, sign_eq_neg_one_pow_card]
  simp [inversions]

/-- The quantum signs of the sequences of length two. -/
theorem qSign_two (q : R) : qSign q ![(0 : Fin 2), 0] = 0 ∧ qSign q ![(0 : Fin 2), 1] = 1 ∧
    qSign q ![(1 : Fin 2), 0] = -q ∧ qSign q ![(1 : Fin 2), 1] = 0 := by
  refine ⟨if_neg (by decide), (if_pos (by decide)).trans ?_, (if_pos (by decide)).trans ?_,
    if_neg (by decide)⟩
  · rw [show inversions ![(0 : Fin 2), 1] = 0 by decide, pow_zero]
  · rw [show inversions ![(1 : Fin 2), 0] = 1 by decide, pow_one]

/-- The quantum sign of a cyclic permutation and of the reversal of three indices. -/
theorem qSign_three (q : R) :
    qSign q ![(1 : Fin 3), 2, 0] = q ^ 2 ∧ qSign q ![(2 : Fin 3), 1, 0] = -q ^ 3 := by
  refine ⟨(if_pos (by decide)).trans ?_, (if_pos (by decide)).trans ?_⟩
  · rw [show inversions ![(1 : Fin 3), 2, 0] = 2 by decide, neg_sq]
  · rw [show inversions ![(2 : Fin 3), 1, 0] = 3 by decide, Odd.neg_pow (by decide)]

/-- The linear form whose values are the quantum signs is invariant: a quantum matrix multiplies it
by its quantum determinant. -/
theorem sum_qSign_smul_prod {B : Type*} [Ring B] [Algebra R B] {q : Rˣ} {X : Fin n → Fin n → B}
    (hX : IsQMatrix q X) (C : Fin n → Fin n) :
    ∑ f : Fin n → Fin n, qSign ((q⁻¹ : Rˣ) : R) f • (List.ofFn fun a => X (f a) (C a)).prod =
      qSign ((q⁻¹ : Rˣ) : R) C • qdet q X := by
  have h := hX.sum_perm_prod_col C
  rw [qSign, ite_smul, zero_smul, ← h]
  refine (sum_perm_eq_sum_fun _ fun f hf => ?_).symm.trans
    (Finset.sum_congr rfl fun σ _ => ?_)
  · rw [qSign, if_neg hf, zero_smul]
  · rw [qSign, if_pos σ.injective]

end Published3.QSignSanity
