import Canon.Other.Proofs.Lemmas.Braid.Artin.Action
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Doubling
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.MatrixTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.LatticeBraiding
import Mathlib.RingTheory.MatrixAlgebra

/-!
# The beads of a letter in a matrix representation

In a matrix representation two legs on two strands act on the two places by the Kronecker square.
So the beads of a letter, followed by the exchange of the two positions, are the matrix of the
flipped square on these positions, or its inverse at a negative letter.

## Main definitions

* `Canon.BraidBeads.pairMatrix`: the Kronecker square of a representation.

## Main results

* `Canon.BraidBeads.positionPerm_mul_beadMatrix_letterBeads`
* `Canon.BraidBeads.letterMatrix_false_mul_true`
-/

noncomputable section

open scoped TensorProduct Kronecker
open Function Matrix

namespace Canon.BraidBeads

open BraidGroup

variable {k H S : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Fintype S] [DecidableEq S]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : H →ₐ[k] Matrix S S k)

/-- The Kronecker square of a representation on the square of the algebra. -/
def pairMatrix : H ⊗[k] H →ₐ[k] Matrix (S × S) (S × S) k :=
  (Matrix.kroneckerAlgEquiv S S k).toAlgHom.comp (Algebra.TensorProduct.map ρ ρ)

@[simp]
theorem pairMatrix_tmul (u v : H) (a b : S × S) :
    pairMatrix ρ (u ⊗ₜ[k] v) a b = ρ u a.1 b.1 * ρ v a.2 b.2 := by
  simp [pairMatrix, Matrix.kroneckerMap_apply]

/-- Two legs act on their two strands by the Kronecker square and trivially on the others. -/
theorem beadMatrix_legs {p q : ι} (h : p ≠ q) (z : H ⊗[k] H) (x a : ι → S) :
    beadMatrix ρ ι (legs k p q z) x a =
      if ∀ r, r ≠ p → r ≠ q → x r = a r then pairMatrix ρ z (x p, x q) (a p, a q) else 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz =>
    simp only [map_add, Matrix.add_apply, hy, hz]
    split_ifs <;> simp
  | tmul u v =>
    rw [legs_tmul, pairMatrix_tmul]
    simp only [single, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
      PiTensorProduct.tprod_mul_tprod, beadMatrix_tprod, piKronecker_tprod, Pi.mul_apply]
    split_ifs with hr
    · rw [Finset.prod_eq_mul p q h]
      · simp [h, h.symm]
      · intro r _ hne
        simp [hne.1, hne.2, hr r hne.1 hne.2]
      · simp
      · simp
    · simp only [not_forall] at hr
      obtain ⟨r, hp, hq, hne⟩ := hr
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      simp [hp, hq, hne]

variable {n : ℕ}

/-- Two legs on neighbouring positions, followed by the exchange of the positions, are the flipped
square on these positions. -/
theorem positionPerm_mul_beadMatrix_legs (i : Fin (n - 1)) (z : H ⊗[k] H) :
    positionPerm k S (Equiv.swap (left i) (right i)) *
        beadMatrix ρ (Fin n) (legs k (left i) (right i) z) =
      FormalQuantumGroup.positionMatrix ((pairMatrix ρ z).submatrix Prod.swap _root_.id) i := by
  refine Matrix.ext fun x a => ?_
  rw [positionPerm_mul_apply, beadMatrix_legs ρ (left_ne_right i),
    FormalQuantumGroup.positionMatrix, Matrix.of_apply, Equiv.symm_swap]
  have e : (∀ r, r ≠ left i → r ≠ right i → (x ∘ Equiv.swap (left i) (right i)) r = a r) ↔
      ∀ r, r ≠ left i → r ≠ right i → x r = a r :=
    forall_congr' fun r => forall₂_congr fun hl hr => by
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hl hr]
  simp only [e]
  simp [Matrix.submatrix_apply]

variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v)

/-- The matrix of a positive letter. -/
theorem positionPerm_mul_beadMatrix_letterBeads (i : Fin (n - 1)) :
    positionPerm k S (Equiv.swap (left i) (right i)) *
        beadMatrix ρ (Fin n) (letterBeads hv true (left i) (right i)) =
      FormalQuantumGroup.positionMatrix ((pairMatrix ρ R).submatrix Prod.swap _root_.id) i := by
  rw [← positionPerm_mul_beadMatrix_legs]
  rfl

/-- The matrices of the two letters at one place are inverse to each other. -/
theorem letterMatrix_false_mul_true (i : Fin (n - 1)) :
    positionPerm k S (Equiv.swap (left i) (right i)) *
          beadMatrix ρ (Fin n) (letterBeads hv false (left i) (right i)) *
        (positionPerm k S (Equiv.swap (left i) (right i)) *
          beadMatrix ρ (Fin n) (letterBeads hv true (left i) (right i))) = 1 := by
  set u := hv.isUniversalRMatrix.isUnit.unit
  set π := Equiv.swap (left i) (right i) with hπ
  have e : letterBeads hv false (left i) (right i) =
      rename π (legs k (left i) (right i) ((u⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H)) := by
    rw [rename_legs, hπ, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rfl
  have e' : letterBeads hv true (left i) (right i) =
      legs k (left i) (right i) (u : H ⊗[k] H) := rfl
  rw [e, e', positionPerm_mul_beadMatrix_rename, mul_assoc, ← mul_assoc (positionPerm k S π),
    positionPerm_mul_positionPerm, show π * π = 1 from Equiv.swap_mul_self _ _, positionPerm_one,
    one_mul, ← map_mul, ← legs_mul (left_ne_right i), Units.inv_mul, legs_one, map_one]

end Canon.BraidBeads

end
