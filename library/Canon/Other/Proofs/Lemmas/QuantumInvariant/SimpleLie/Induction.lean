import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# The induction on the components

A number depends on what stands in the slots of a tensor: a colour, or nothing, which means the
twist form. If putting the colours of a slot with their coefficients in the place of nothing
multiplies the number by the divisor of the slot, while the slots before carry colours, then the
number without colours times all the divisors is the combination of the numbers of the colourings.

## Main results

* `Canon.prod_mul_eq_sum_of_step`: the induction.
-/

namespace Canon

open Finset Function

/-- The induction of Habiro and Lê's Proposition 8.28 over the slots. -/
theorem prod_mul_eq_sum_of_step {K ι : Type*} [CommRing K] {n : ℕ} (s : Fin n → Finset ι)
    (u : Fin n → K) (coef : Fin n → ι → K) (W : (Fin n → Option ι) → K)
    (step : ∀ (i : Fin n) (a : Fin n → Option ι), (∀ j < i, ∃ l ∈ s j, a j = some l) →
      (∀ j, i ≤ j → a j = none) →
        u i * W a = ∑ l ∈ s i, coef i l * W (update a i (some l))) :
    (∏ i, u i) * W (fun _ ↦ none) =
      ∑ g ∈ Fintype.piFinset s, (∏ i, coef i (g i)) * W (some ∘ g) := by
  classical
  induction n with
  | zero =>
    rw [sum_eq_single_of_mem (fun i : Fin 0 ↦ i.elim0)
      (Fintype.mem_piFinset.2 fun i ↦ i.elim0)
      fun g _ hg ↦ absurd (funext fun i ↦ i.elim0) hg]
    simp [Subsingleton.elim (some ∘ fun i : Fin 0 ↦ i.elim0) (fun _ : Fin 0 ↦ (none : Option ι))]
  | succ n ih =>
    have ih' : ∀ l ∈ s 0, (∏ i : Fin n, u i.succ) * W (Fin.cons (some l) fun _ ↦ none) =
        ∑ g ∈ Fintype.piFinset fun i : Fin n ↦ s i.succ,
          (∏ i, coef i.succ (g i)) * W (Fin.cons (some l) (some ∘ g)) := fun l hl ↦ by
      refine ih _ _ _ (fun a ↦ W (Fin.cons (some l) a)) fun i a ha ha' ↦ ?_
      refine (step i.succ (Fin.cons (some l) a) (fun j hj ↦ ?_) fun j hj ↦ ?_).trans ?_
      · cases j using Fin.cases with
        | zero => exact ⟨l, hl, rfl⟩
        | succ j => simpa using ha j (Fin.succ_lt_succ_iff.1 hj)
      · cases j using Fin.cases with
        | zero => exact absurd hj (by simp)
        | succ j => simpa using ha' j (Fin.succ_le_succ_iff.1 hj)
      · simp [Fin.cons_update]
    have h0 := step 0 (fun _ ↦ none) (fun j hj ↦ absurd hj (by simp)) fun _ _ ↦ rfl
    have hupd : ∀ l, update (fun _ : Fin (n + 1) ↦ (none : Option ι)) 0 (some l) =
        Fin.cons (some l) fun _ ↦ none := fun l ↦ by
      funext j; cases j using Fin.cases <;> simp
    rw [Fin.prod_univ_succ, mul_comm (u 0), mul_assoc, h0, mul_sum]
    simp only [hupd]
    rw [show Fintype.piFinset s = (s 0 ×ˢ Fintype.piFinset fun i : Fin n ↦ s i.succ).map
        (Fin.consEquiv fun _ ↦ ι).toEmbedding by
      ext g
      simp [Fintype.mem_piFinset, Fin.forall_fin_succ, Fin.consEquiv, Fin.tail], sum_map,
      sum_product]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [mul_left_comm, ih' l hl, mul_sum]
    refine sum_congr rfl fun g _ ↦ ?_
    simp only [Equiv.coe_toEmbedding, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, mul_assoc]
    congr 3
    funext j; cases j using Fin.cases <;> simp

end Canon
