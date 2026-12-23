/-
The signature of a framed pure braid, by strands and by components.
-/
import Canon.Lemmas.Braid.StrandReverse
import Canon.Lemmas.Inertia.Reindex
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Readings
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.PageClasses

/-!
# The linking matrix by strands

The strands of a pure braid are the components of its closure, and a word read backwards has the
same crossings.  So the linking matrix of the strands of a monodromy has the signature of the
linking matrix of its closure.

## Main results

* `FurtherProofs.PlanarBook.crossingAux_reverse`: the crossings of a word read backwards.
* `FurtherProofs.PlanarBook.signature_strandMatrix`: the two signatures agree.
-/

open Braid ReshetikhinTuraev

namespace FurtherProofs.PlanarBook

variable {n : ℕ}

/-- The crossings of a word followed by another one. -/
theorem crossingAux_append (v w : List (Fin (n - 1) × Bool)) (p : Equiv.Perm (Fin n))
    (a b : Fin n) : crossingAux (v ++ w) p a b =
      crossingAux v p a b + crossingAux w (p * (strandPerm v)⁻¹) a b := by
  induction v generalizing p with
  | nil => simp [crossingAux]
  | cons l v ih =>
    rw [List.cons_append, crossingAux, crossingAux, ih, add_assoc, strandPerm_cons, mul_inv_rev,
      mul_assoc]
    rfl

/-- A word read backwards from where it ends has the crossings of the word. -/
theorem crossingAux_reverse (w : List (Fin (n - 1) × Bool)) (p : Equiv.Perm (Fin n))
    (a b : Fin n) : crossingAux w.reverse (p * (strandPerm w)⁻¹) a b = crossingAux w p a b := by
  induction w generalizing p with
  | nil => simp [crossingAux]
  | cons l w ih =>
    have h : (BraidGroup.adjSwap n l.1)⁻¹ = BraidGroup.adjSwap n l.1 := Equiv.swap_inv _ _
    rw [List.reverse_cons, crossingAux_append, strandPerm_cons, mul_inv_rev, ← mul_assoc, ih,
      strandPerm_reverse, inv_inv, inv_mul_cancel_right, h, crossingAux, crossingAux, crossingAux,
      add_zero, add_comm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, BraidGroup.adjSwap,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact congrArg (· + _) (if_congr or_comm rfl rfl)

variable (b : Monodromy n)

/-- The strands of a monodromy are the components of its closure. -/
noncomputable def componentEquiv : Fin (n + 1) ≃ Component b.closure :=
  Equiv.ofBijective (Component.mk b.closure) ⟨fun i j h => by
    have h' := Quotient.exact (s := Equiv.Perm.SameCycle.setoid (strandPerm b.closure)) h
    change (strandPerm b.word.reverse).SameCycle i j at h'
    rwa [strandPerm_reverse, b.strandPerm_word, inv_one, Equiv.Perm.sameCycle_one] at h',
    Quotient.mk_surjective⟩

/-- The linking matrix of the closure, at two strands. -/
theorem matrix_componentEquiv (i j : Fin (n + 1)) :
    b.matrix (componentEquiv b i) (componentEquiv b j) =
      BookValue.strandMatrix b.word b.framing i j := by
  have hinj : ∀ i j, Component.mk b.closure i = Component.mk b.closure j ↔ i = j :=
    fun i j => (componentEquiv b).injective.eq_iff
  refine if_congr (hinj i j) (congrArg b.framing ((hinj _ _).1 (Quotient.out_eq _)))
    (congrArg (· / 2) ?_)
  have h := crossingAux_reverse b.word 1 i j
  rw [b.strandPerm_word, inv_one, one_mul] at h
  refine ((Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun c _ =>
    if_neg fun hc => ha ((hinj a i).1 hc.1)) (by simp)).trans ((Finset.sum_eq_single j
      (fun c _ hc => if_neg fun h => hc ((hinj c j).1 h.2)) (by simp)).trans
        (if_pos ⟨rfl, rfl⟩))).trans h

/-- **The signature of a monodromy** is that of the linking matrix of its strands. -/
theorem signature_strandMatrix :
    ((BookValue.strandMatrix b.word b.framing).map (Int.cast : ℤ → ℝ)).signature = b.signature := by
  rw [Monodromy.signature, Matrix.signature, Matrix.signature,
    Matrix.posInertia_map_intCast_eq_of_equiv (componentEquiv b) _ b.matrix
      fun i j => (matrix_componentEquiv b i j).symm,
    Matrix.negInertia_map_intCast_eq_of_equiv (componentEquiv b) _ b.matrix
      fun i j => (matrix_componentEquiv b i j).symm]

end FurtherProofs.PlanarBook
