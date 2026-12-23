/-
Tests for characteristic sets of indices of an integer matrix.
-/
import Canon.Published2.CharacteristicSet
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

/-!
# Tests for characteristic sets

* The unknot with framing `n`: two characteristic sublinks for `n` even, as `S¹ × S²` and the real
  projective space have two spin structures, and one for `n` odd, as the 3-sphere has one.
* The Hopf link with framings `1` and `0`: the one characteristic sublink is the component with
  framing `0`, so the components of odd framing need not be characteristic.
* Every symmetric matrix has a characteristic set: every closed oriented 3-manifold has a spin
  structure.
* A characteristic set is the same as a characteristic element of the symmetric bilinear form of the
  matrix whose coordinates are `0` and `1`.
* The characteristic solutions modulo `2` are the characteristic sets.  Each of these gives a
  solution modulo every even number `d`, and two solutions differ by one of the homogeneous
  equations.  The unknot with framing `3` has three solutions modulo `6`, the lens space `L(3, 1)`
  having three spin structures modulo `6`.
-/

namespace Published2.CharacteristicSetSanity

open Matrix

variable {ι : Type*}

/-- For the matrix `(n)`, the linking matrix of the unknot with framing `n`, the set of the one
index is always characteristic, and the empty set is characteristic exactly when `n` is even. -/
theorem unknot (n : ℤ) :
    IsCharacteristicSet !![n] {0} ∧ (IsCharacteristicSet !![n] ∅ ↔ Even n) := by
  constructor
  · intro i
    fin_cases i
    simp
  · constructor
    · intro h
      have h0 := h 0
      rw [Finset.sum_empty] at h0
      exact even_iff_two_dvd.2 (Int.modEq_zero_iff_dvd.1 h0.symm)
    · intro h i
      fin_cases i
      rw [Finset.sum_empty]
      exact (Int.modEq_zero_iff_dvd.2 (even_iff_two_dvd.1 h)).symm

/-- For the Hopf link with framings `1` and `0` the component of framing `0` is a characteristic
sublink, and it is the only one. -/
theorem hopf_one_zero (C : Finset (Fin 2)) :
    IsCharacteristicSet !![1, 1; 1, 0] C ↔ C = {1} := by
  simp only [IsCharacteristicSet]
  revert C
  decide

/-- For the Hopf link with both framings `0`, a surgery presentation of the 3-sphere, only the empty
sublink is characteristic. -/
theorem hopf_zero_zero (C : Finset (Fin 2)) :
    IsCharacteristicSet !![0, 1; 1, 0] C ↔ C = ∅ := by
  simp only [IsCharacteristicSet]
  revert C
  decide

/-- The sums run along the rows: the matrix with the rows `(0, 1)` and `(0, 1)` has no
characteristic set, and its transpose has two. -/
theorem rows_and_columns (C : Finset (Fin 2)) :
    ¬ IsCharacteristicSet !![0, 1; 0, 1] C ∧
      (IsCharacteristicSet !![0, 0; 1, 1] C ↔ C = {0} ∨ C = {1}) := by
  simp only [IsCharacteristicSet]
  revert C
  decide

/-- The empty set is characteristic exactly when all the diagonal entries are even. -/
theorem empty_iff (A : Matrix ι ι ℤ) : IsCharacteristicSet A ∅ ↔ ∀ i, Even (A i i) := by
  refine forall_congr' fun i => ?_
  rw [Finset.sum_empty, even_iff_two_dvd, ← Int.modEq_zero_iff_dvd]
  exact ⟨Int.ModEq.symm, Int.ModEq.symm⟩

variable [Fintype ι] [DecidableEq ι]

/-- A set of indices is characteristic exactly when the vector with entries `1` on the set and `0`
elsewhere is mapped by the matrix to the diagonal, modulo `2`. -/
theorem iff_mulVec (A : Matrix ι ι ℤ) (C : Finset ι) :
    IsCharacteristicSet A C ↔
      (A.map (Int.cast : ℤ → ZMod 2)) *ᵥ (fun j => if j ∈ C then 1 else 0) =
        fun i => (A i i : ZMod 2) := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [← Nat.cast_ofNat, ← ZMod.intCast_eq_intCast_iff, Int.cast_sum]
  simp [mulVec, dotProduct]

/-- The value of a symmetric bilinear form modulo `2` on the diagonal is linear. -/
theorem dotProduct_mulVec_self {B : Matrix ι ι (ZMod 2)} (hB : B.IsSymm) (x : ι → ZMod 2) :
    x ⬝ᵥ B *ᵥ x = ∑ i, x i * B i i := by
  let q : (ι → ZMod 2) →+ ZMod 2 :=
    { toFun := fun y => y ⬝ᵥ B *ᵥ y
      map_zero' := by simp
      map_add' := fun y z => by
        have h : z ⬝ᵥ B *ᵥ y = y ⬝ᵥ B *ᵥ z := by
          rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hB.eq]
        rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h]
        linear_combination CharTwo.add_self_eq_zero (y ⬝ᵥ B *ᵥ z) }
  have hx : x = ∑ i, Pi.single i (x i) := (Finset.univ_sum_single x).symm
  calc x ⬝ᵥ B *ᵥ x = q (∑ i, Pi.single i (x i)) := by rw [← hx]; rfl
    _ = ∑ i, q (Pi.single i (x i)) := map_sum q _ _
    _ = ∑ i, x i * B i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      show Pi.single i (x i) ⬝ᵥ B *ᵥ Pi.single i (x i) = _
      have h2 : ∀ a b : ZMod 2, a * (b * a) = a * b := by decide
      rw [single_dotProduct, mulVec_single]
      exact h2 _ _

/-- **Every symmetric integer matrix has a characteristic set**: every framed link in the 3-sphere
has a characteristic sublink. -/
theorem exists_isCharacteristicSet {A : Matrix ι ι ℤ} (hA : A.IsSymm) :
    ∃ C, IsCharacteristicSet A C := by
  set B : Matrix ι ι (ZMod 2) := A.map Int.cast with hBdef
  have hB : B.IsSymm := hA.map _
  have hmem : (fun i => (A i i : ZMod 2)) ∈ LinearMap.range B.mulVecLin := by
    by_contra hn
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨x, rfl⟩ := (dotProductEquiv (ZMod 2) ι).surjective f
    refine hf ?_
    have h0 : x ⬝ᵥ B *ᵥ x = 0 := hle ⟨x, rfl⟩
    rw [dotProduct_mulVec_self hB] at h0
    exact h0
  obtain ⟨v, hv⟩ := hmem
  refine ⟨Finset.univ.filter fun i => v i = 1, (iff_mulVec A _).2 ?_⟩
  rw [← hv]
  show _ = B *ᵥ v
  congr 1
  funext j
  have h2 : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a := by decide
  simpa using h2 (v j)

/-- For a symmetric matrix, a set `C` is characteristic exactly when the sum `c` of the basis
vectors in `C` is a characteristic element of the bilinear form of the matrix: the products `(x, x)`
and `(x, c)` have the same parity for every integer vector `x`. -/
theorem iff_characteristic_element {A : Matrix ι ι ℤ} (hA : A.IsSymm) (C : Finset ι) :
    IsCharacteristicSet A C ↔
      ∀ x : ι → ℤ, x ⬝ᵥ A *ᵥ x ≡ x ⬝ᵥ A *ᵥ (fun j => if j ∈ C then 1 else 0) [ZMOD 2] := by
  have hc (y z : ι → ℤ) : ((y ⬝ᵥ A *ᵥ z : ℤ) : ZMod 2) =
      (fun i => (y i : ZMod 2)) ⬝ᵥ A.map Int.cast *ᵥ fun i => (z i : ZMod 2) := by
    simp [dotProduct, mulVec]
  have key (x : ι → ℤ) : x ⬝ᵥ A *ᵥ x ≡ x ⬝ᵥ fun i => A i i [ZMOD 2] := by
    rw [← Nat.cast_ofNat, ← ZMod.intCast_eq_intCast_iff, hc, dotProduct_mulVec_self (hA.map _)]
    simp [dotProduct]
  have hsum (i : ι) : (A *ᵥ fun j => if j ∈ C then 1 else 0) i = ∑ j ∈ C, A i j := by
    simp [mulVec, dotProduct]
  constructor
  · intro h x
    refine (key x).trans ?_
    rw [dotProduct, dotProduct]
    refine Int.ModEq.sum fun i _ => Int.ModEq.mul_left _ ?_
    rw [hsum]
    exact (h i).symm
  · intro h i
    have h1 := (h (Pi.single i 1)).symm.trans (key (Pi.single i 1))
    rwa [single_one_dotProduct, single_one_dotProduct, hsum] at h1

/-- The characteristic solutions modulo `2` are the characteristic sets. -/
theorem isCharacteristicSolution_one_iff (A : Matrix ι ι ℤ) (C : Finset ι) :
    IsCharacteristicSolution 1 A (fun j => if j ∈ C then 1 else 0) ↔ IsCharacteristicSet A C := by
  rw [iff_mulVec, funext_iff]
  simp [IsCharacteristicSolution, mulVec, dotProduct]

/-- A characteristic set gives a characteristic solution modulo every even number: every spin
structure is one modulo `d`. -/
theorem isCharacteristicSolution_of_isCharacteristicSet {A : Matrix ι ι ℤ} {C : Finset ι}
    (h : IsCharacteristicSet A C) (e : ℕ) :
    IsCharacteristicSolution e A fun j => if j ∈ C then e else 0 := by
  intro i
  obtain ⟨k, hk⟩ := (h i).dvd
  have h2 : ((2 * e : ℕ) : ZMod (2 * e)) = 0 := ZMod.natCast_self _
  have h1 : ∑ j, (A i j : ZMod (2 * e)) * (if j ∈ C then (e : ZMod (2 * e)) else 0) =
      e * ((∑ j ∈ C, A i j : ℤ) : ZMod (2 * e)) := by
    simp [mul_ite, ← Finset.sum_mul, mul_comm]
  rw [h1, show ∑ j ∈ C, A i j = A i i - 2 * k by linarith]
  push_cast at h2 ⊢
  linear_combination -(k : ZMod (2 * e)) * h2

omit [DecidableEq ι] in
/-- Two characteristic solutions differ by a solution of the homogeneous equations, as two spin
structures modulo `d` differ by a class modulo `d`. -/
theorem isCharacteristicSolution_add_iff {e : ℕ} {A : Matrix ι ι ℤ} {s x : ι → ZMod (2 * e)}
    (h : IsCharacteristicSolution e A s) :
    IsCharacteristicSolution e A (s + x) ↔ ∀ i, ∑ j, A i j * x j = 0 := by
  refine forall_congr' fun i => ?_
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [h i, add_eq_left]

/-- For the unknot with framing `3` there are three characteristic solutions modulo `6`. -/
theorem unknot_three (s : Fin 1 → ZMod (2 * 3)) :
    IsCharacteristicSolution 3 !![3] s ↔ s 0 = 1 ∨ s 0 = 3 ∨ s 0 = 5 := by
  simp only [IsCharacteristicSolution]
  revert s
  decide

end Published2.CharacteristicSetSanity
