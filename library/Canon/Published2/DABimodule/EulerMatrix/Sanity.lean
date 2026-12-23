/-
Tests for the matrix of graded Euler characteristics of a type DA bimodule.
-/
import Canon.Published2.DABimodule.EulerMatrix
import Canon.Published2.DABimodule.Identity
import Canon.Published2.BorderedKnot.Transfer
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the decategorification of a type DA bimodule

* Its entries are signed sums over the generators.
* The tensor product of bimodules becomes the product of matrices, and the identity bimodule the
  identity matrix.
* The matrix of a crossing is the transfer matrix of the Kauffman state sum.
-/

namespace Published2.DABimodule.EulerMatrixSanity

open _root_.BorderedKnot AddMonoidAlgebra

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}

open Classical in
/-- The entries are signed sums over the generators. -/
theorem eulerMatrix_apply (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (x y) :
    eulerMatrix X x y = ∑ g : X.Gen with X.left g = x ∧ X.right g = y,
      single (X.alexander g) ((X.maslov g).negOnePow : ℤ) := by
  have h1 : ∀ (d : ℤ) (s : ℚ), Module.finrank (ZMod 2) ({g : X.Gen //
      X.left g = x ∧ X.right g = y ∧ X.maslov g = d ∧ X.alexander g = s} → ZMod 2) =
      (Finset.univ.filter fun g : X.Gen =>
        (X.left g = x ∧ X.right g = y) ∧ (X.maslov g, X.alexander g) = (d, s)).card := fun d s => by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
    simp only [Prod.mk.injEq, and_assoc]
  simp only [eulerMatrix, Matrix.of_apply, Module.gradedEulerChar, h1]
  let f : X.Gen → ℤ × ℚ := fun g => (X.maslov g, X.alexander g)
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image f), ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.image f) fun g _ => Finset.mem_image_of_mem f (Finset.mem_univ g)]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.filter_filter, Finset.sum_congr rfl (g := fun _ => single p.2 (p.1.negOnePow : ℤ))
      fun g hg => ?_, Finset.sum_const, smul_single, nsmul_eq_mul, mul_comm]
    rw [← (Finset.mem_filter.1 hg).2.2]
  · intro p hp
    by_contra h0
    refine hp ?_
    dsimp only
    rw [Finset.filter_eq_empty_iff.2 fun g _ hg =>
      h0 (Finset.mem_image.2 ⟨g, Finset.mem_univ g, hg.2⟩)]
    simp

open Classical in
/-- The matrix of a tensor product is the product of the matrices. -/
theorem eulerMatrix_box (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂) (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    eulerMatrix (X.box Y) = eulerMatrix X * eulerMatrix Y := by
  ext1 x y
  simp only [Matrix.mul_apply, eulerMatrix_apply]
  have h1 : ∀ z, (∑ g : X.Gen with X.left g = x ∧ X.right g = z,
      (single (X.alexander g) ((X.maslov g).negOnePow : ℤ) : AddMonoidAlgebra ℤ ℚ)) *
        ∑ g : Y.Gen with Y.left g = z ∧ Y.right g = y,
          single (Y.alexander g) ((Y.maslov g).negOnePow : ℤ) =
      ∑ p ∈ (Finset.univ.filter fun p : X.Gen × Y.Gen =>
          X.right p.1 = Y.left p.2 ∧ X.left p.1 = x ∧ Y.right p.2 = y) with Y.left p.2 = z,
        single (X.alexander p.1 + Y.alexander p.2)
          (((X.maslov p.1 + Y.maslov p.2).negOnePow : ℤˣ) : ℤ) := fun z => by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr ?_ fun p _ => ?_
    · ext p
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      grind
    · rw [single_mul_single, Int.negOnePow_add, Units.val_mul]
  rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_fiberwise]
  refine Finset.sum_bij (fun p _ => p.1) ?_ (fun _ _ _ _ => Subtype.ext) ?_ fun _ _ => rfl
  · intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2, (Finset.mem_filter.1 hp).2⟩
  · intro p hp
    have h2 := (Finset.mem_filter.1 hp).2
    exact ⟨⟨p, h2.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.2⟩, rfl⟩

/-- The matrix of the identity bimodule is the identity matrix. -/
theorem eulerMatrix_identityBimodule (m k : ℕ) (S : Finset ℕ) :
    eulerMatrix (identityBimodule m k S) = 1 := by
  classical
  ext1 x y
  rw [eulerMatrix_apply, Matrix.one_apply]
  change ∑ g : IdemState m k with g = x ∧ g = y, single (0 : ℚ) (((0 : ℤ).negOnePow : ℤˣ) : ℤ) = _
  split_ifs with h
  · subst h
    simp only [and_self, Finset.filter_eq', Finset.mem_univ, if_true, Finset.sum_singleton,
      Int.negOnePow_zero, Units.val_one, one_def]
  · rw [Finset.filter_eq_empty_iff.2 fun g _ hg => h (hg.1.symm.trans hg.2), Finset.sum_empty]

/-- The matrix of a crossing is the transfer matrix of the state sum, in which the corners have the
weights `(-1) ^ M t ^ A`. -/
theorem eulerMatrix_positiveCrossing (m k : ℕ) (S : Finset ℕ) (i : ℕ) :
    eulerMatrix (positiveCrossing m k S i) = (BorderedKnot.crossingMatrix (fun q =>
      (single (q.alexander (S.image (Equiv.swap i (i + 1))) i)
        ((q.maslov (S.image (Equiv.swap i (i + 1))) i).negOnePow : ℤ) : AddMonoidAlgebra ℤ ℚ))
          m k i).transpose := by
  ext1 x y
  rw [eulerMatrix_apply, Matrix.transpose_apply, BorderedKnot.crossingMatrix, Matrix.of_apply]
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun g _ => if_congr and_comm rfl rfl

end Published2.DABimodule.EulerMatrixSanity
