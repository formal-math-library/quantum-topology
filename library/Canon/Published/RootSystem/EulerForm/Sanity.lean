/-
Tests for the Euler matrix and the Euler form of a Cartan datum.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.RootSystem.RootNorm
import Canon.Published.RootSystem.EulerForm
import Mathlib

/-!
# Tests for the Euler form

* The matrices in types `A₃`, `B₂` and `G₂` and the affine type `A₁⁽¹⁾`.
* The symmetrization of the Euler form is the invariant form of the root lattice, and the value at
  `(x, x)` is half the square length of `x`.
* For a quiver without oriented cycles the form is `∑ i, x i * y i - ∑ (i → j), x i * y j`.
* The form is not symmetric; the Coxeter transformation exchanges its arguments up to a sign.
* The value at `(β, β)` for a root `β`, and the determinant.
-/

namespace Published.RootSystem

namespace EulerFormSanity

open QuantumGroup

section Values

/-- Value. The Euler matrix of type `A₃`: the arrows `3 → 2 → 1` of a linear quiver. -/
theorem eulerMatrix_typeA_three :
    eulerMatrix (CartanDatum.typeA 3) = !![1, 0, 0; -1, 1, 0; 0, -1, 1] := by
  decide

/-- Value. The Euler matrix of type `B₂`, with symmetrizers `1` and `2`. -/
theorem eulerMatrix_typeB2 : eulerMatrix CartanDatum.typeB2 = !![1, 0; -2, 2] := by
  decide

/-- Value. The Euler matrix of type `G₂`, with symmetrizers `1` and `3`. -/
theorem eulerMatrix_typeG2 : eulerMatrix CartanDatum.typeG2 = !![1, 0; -3, 3] := by
  decide

/-- Value. The Euler matrix of the affine datum `A₁⁽¹⁾`, that of the Kronecker quiver. -/
theorem eulerMatrix_affineA1 : eulerMatrix CartanDatum.affineA1 = !![1, 0; -2, 1] := by
  decide

/-- Non-example. The Euler form of type `A₂` is not symmetric: the two simple roots have the values
`0` and `-1` in the two orders. -/
theorem eulerForm_typeA_two :
    eulerForm (CartanDatum.typeA 2) ![1, 0] ![0, 1] = 0 ∧
      eulerForm (CartanDatum.typeA 2) ![0, 1] ![1, 0] = -1 := by
  have h : eulerMatrix (CartanDatum.typeA 2) = !![1, 0; -1, 1] := by decide
  simp [eulerForm, h, Matrix.toBilin'_apply, Fin.sum_univ_two]

/-- Value. In type `B₂` the sum of the simple roots is a short root, with the value `1`; the
combination `2 α + β` of the short root `α` and the long root `β` is a long root, with the
value `2`. -/
theorem eulerForm_typeB2_roots :
    eulerForm CartanDatum.typeB2 ![1, 1] ![1, 1] = 1 ∧
      eulerForm CartanDatum.typeB2 ![2, 1] ![2, 1] = 2 := by
  simp [eulerForm, eulerMatrix_typeB2, Matrix.toBilin'_apply, Fin.sum_univ_two]

/-- Value. For the Kronecker quiver the imaginary root `(1, 1)` has the value `0`. -/
theorem eulerForm_affineA1_imaginary :
    eulerForm CartanDatum.affineA1 ![1, 1] ![1, 1] = 0 := by
  simp [eulerForm, eulerMatrix_affineA1, Matrix.toBilin'_apply, Fin.sum_univ_two]

end Values

section Properties

variable {I : Type*} [LinearOrder I] (C : CartanDatum I)

/-- Property. The Euler matrix and its transpose add up to the matrix `d i * a i j`. -/
theorem eulerMatrix_add_transpose (i j : I) :
    eulerMatrix C i j + eulerMatrix C j i = C.pairing i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [eulerMatrix, h.ne, h.ne', h, h.not_gt, CartanDatum.pairing, C.symm j i]
  · simp [eulerMatrix, CartanDatum.pairing, C.cartan_diag, mul_two]
  · simp [eulerMatrix, h.ne, h.ne', h, h.not_gt]

/-- The Euler matrix is lower triangular. -/
theorem eulerMatrix_of_lt {i j : I} (h : i < j) : eulerMatrix C i j = 0 := by
  simp [eulerMatrix, h.ne, h.not_gt]

variable [Fintype I]

/-- The Euler form as a double sum. -/
theorem eulerForm_apply (x y : I → ℤ) :
    eulerForm C x y = ∑ i, ∑ j, x i * eulerMatrix C i j * y j := by
  simp [eulerForm, Matrix.toBilin'_apply]

/-- Property. The symmetrization of the Euler form is the invariant form of the root lattice. -/
theorem eulerForm_add_flip (x y : I → ℤ) :
    eulerForm C x y + eulerForm C y x = C.form x (C.toWeight y) := by
  rw [eulerForm_apply, eulerForm_apply,
    Finset.sum_comm (f := fun i j => y i * eulerMatrix C i j * x j), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, CartanDatum.toWeight, Finset.sum_apply, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := eulerMatrix_add_transpose C i j
  rw [CartanDatum.pairing] at h
  simp only [Pi.smul_apply, CartanDatum.simpleRoot, smul_eq_mul]
  linear_combination x i * y j * h

/-- Property. The value of the Euler form at `(x, x)` is half the square length of `x`. -/
theorem two_mul_eulerForm_self (x : I → ℤ) : 2 * eulerForm C x x = C.rootNorm x := by
  rw [CartanDatum.rootNorm, ← eulerForm_add_flip, two_mul]

/-- Property. The value of the Euler form at `(β, β)`, for a real root `β`, is the symmetrizer of a
simple root; for a quiver it is `1`. -/
theorem exists_eulerForm_self_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ i, eulerForm C β β = C.d i := by
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  exact ⟨i, by linarith [two_mul_eulerForm_self C β]⟩

/-- The reflections in an initial segment `l` of the simple roots, in increasing order, change `y`
only at the coordinates in `l`, and there they turn the values of the Euler form on the right into
the negatives of those on the left. -/
theorem foldl_rootReflection (y : I → ℤ) (l : List I) (hl : l.Pairwise (· < ·))
    (hlow : ∀ i ∈ l, ∀ j < i, j ∈ l) :
    (∀ j ∉ l, l.foldl (fun z i => C.rootReflection i z) y j = y j) ∧
      ∀ i ∈ l, ∑ j, eulerMatrix C i j * l.foldl (fun z i => C.rootReflection i z) y j =
        -∑ j, y j * eulerMatrix C j i := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l k ih =>
    obtain ⟨hl', -, hk⟩ := List.pairwise_append.1 hl
    have hk (i : I) (hi : i ∈ l) : i < k := hk i hi k (List.mem_singleton_self k)
    obtain ⟨h1, h2⟩ := ih hl' fun i hi j hj => by
      simpa [(hj.trans (hk i hi)).ne] using hlow i (List.mem_append_left _ hi) j hj
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set z := l.foldl (fun z i => C.rootReflection i z) y
    have hz (i : I) : ∑ j, eulerMatrix C i j * C.rootReflection k z j =
        ∑ j, eulerMatrix C i j * z j - C.toWeight z k * eulerMatrix C i k := by
      simp [CartanDatum.rootReflection, mul_sub, Pi.single_apply, mul_comm]
    refine ⟨fun j hj => ?_, fun i hi => ?_⟩
    · rw [List.mem_append, List.mem_singleton, not_or] at hj
      simp [CartanDatum.rootReflection, hj.2, h1 j hj.1]
    · rw [hz]
      rcases List.mem_append.1 hi with hi | hi
      · rw [eulerMatrix_of_lt C (hk i hi), mul_zero, sub_zero, h2 i hi]
      · obtain rfl := List.mem_singleton.1 hi
        have h3 : C.toWeight z i * eulerMatrix C i i =
            ∑ j, (eulerMatrix C i j * z j + z j * eulerMatrix C j i) := by
          rw [C.toWeight_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have := eulerMatrix_add_transpose C i j
          simp only [CartanDatum.pairing] at this
          simp only [eulerMatrix, Matrix.of_apply, if_true] at this ⊢
          linear_combination -z j * this
        rw [h3, Finset.sum_add_distrib, sub_add_cancel_left, neg_inj]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ l
        · rw [eulerMatrix_of_lt C (hk j hj), mul_zero, mul_zero]
        · rw [h1 j hj]

/-- Property. The Coxeter transformation `c`, the composite of the simple reflections in which that
of the smallest index acts first, satisfies `⟨x, c y⟩ = -⟨y, x⟩` for the Euler form. -/
theorem eulerForm_coxeter (x y : I → ℤ) :
    eulerForm C x ((Finset.univ.sort (· ≤ ·)).foldl (fun z i => C.rootReflection i z) y) =
      -eulerForm C y x := by
  have h := (foldl_rootReflection C y (Finset.univ.sort (· ≤ ·)) (Finset.sortedLT_sort _).pairwise
    (by simp)).2
  simp only [Finset.mem_sort, Finset.mem_univ, forall_true_left] at h
  rw [eulerForm_apply, eulerForm_apply,
    Finset.sum_comm (f := fun i j => y i * eulerMatrix C i j * x j)]
  simp only [mul_assoc, ← Finset.mul_sum, h]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_neg, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)

/-- Property. The determinant of the Euler matrix is the product of the symmetrizers. -/
theorem det_eulerMatrix : (eulerMatrix C).det = ∏ i, (C.d i : ℤ) := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [eulerMatrix]
  · exact fun i j h => eulerMatrix_of_lt C h

/-- Property. For a quiver without oriented cycles, with `m i j` arrows from `i` to `j`, all of
them from larger to smaller vertices, the Euler form is
`∑ i, x i * y i - ∑ (i → j), x i * y j`. -/
theorem eulerForm_quiver (m : I → I → ℕ) (hm : ∀ i j, i ≤ j → m i j = 0) (hd : ∀ i, C.d i = 1)
    (hC : ∀ i j, i ≠ j → C.cartan i j = -(m i j + m j i)) (x y : I → ℤ) :
    eulerForm C x y = ∑ i, x i * y i - ∑ i, ∑ j, m i j * (x i * y j) := by
  rw [eulerForm_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (j : I) : x i * eulerMatrix C i j * y j =
      (if i = j then x i * y j else 0) - m i j * (x i * y j) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [eulerMatrix, h.ne, h.not_gt, hm i j h.le]
    · simp [eulerMatrix, hd, hm i i le_rfl]
    · simp [eulerMatrix, h.ne', h, CartanDatum.pairing, hd, hC i j h.ne', hm j i h.le]
      ring
  simp [h, Finset.sum_sub_distrib]

end Properties

end EulerFormSanity

end Published.RootSystem
