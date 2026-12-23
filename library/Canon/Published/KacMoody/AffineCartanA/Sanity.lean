/-
Tests of the affine Cartan matrix of type A.
-/
import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Canon.Published.KacMoody.AffineCartanA
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Tactic

/-!
# Tests of the affine Cartan matrix of type A

The matrices for two and for four vertices are written out. For at least two vertices it is a
generalized Cartan matrix, and without one vertex it is the Cartan matrix of type `A`. Its quadratic
form is a sum of squares, and its kernel consists of the multiples of `(1, …, 1)`, so it is of affine
type.
-/

namespace Published.KacMoody

open scoped Matrix

/-- The cycle of two vertices is a double edge. -/
theorem affineCartanA_two (i : ZMod 2) :
    affineCartanA 2 i i = 2 ∧ affineCartanA 2 i (i + 1) = -2 := by
  revert i
  decide

/-- In the cycle of four vertices opposite vertices are not joined. -/
theorem affineCartanA_four (i : ZMod 4) : affineCartanA 4 i i = 2 ∧
    affineCartanA 4 i (i + 1) = -1 ∧ affineCartanA 4 i (i + 2) = 0 ∧
      affineCartanA 4 i (i + 3) = -1 := by
  revert i
  decide

/-- Type `A_0^{(1)}` does not exist: the value for one vertex is no generalized Cartan matrix. -/
theorem not_isGeneralizedCartan_affineCartanA_one :
    ¬ (affineCartanA 1).IsGeneralizedCartan := fun h => by
  have := h.diag 0
  revert this
  decide

/-- The matrix is a generalized Cartan matrix. -/
theorem isGeneralizedCartan_affineCartanA {n : ℕ} (hn : n ≠ 1) :
    (affineCartanA n).IsGeneralizedCartan where
  diag i := by
    have : (1 : ZMod n) ≠ 0 := by
      rw [← Nat.cast_one, Ne, ZMod.natCast_eq_zero_iff]
      simpa
    simp [affineCartanA, this]
  nonpos i j h := by
    simp only [affineCartanA, Matrix.of_apply, if_neg h]
    split_ifs <;> decide
  eq_zero_iff i j := by
    simp only [affineCartanA, Matrix.of_apply, eq_comm (a := i) (b := j)]
    lia

/-- Without one vertex the cycle is the Dynkin diagram of type `A`. -/
theorem affineCartanA_natCast (n : ℕ) (i j : Fin (n + 1)) :
    affineCartanA (n + 2) (i : ℕ) (j : ℕ) = CartanMatrix.A (n + 1) i j := by
  have h {a b : ℕ} (ha : a < n + 2) (hb : b < n + 2) : (a : ZMod (n + 2)) = b ↔ a = b := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have h₁ := h (i.2.trans (Nat.lt_succ_self _)) (j.2.trans (Nat.lt_succ_self _))
  have h₂ := h (Nat.succ_lt_succ i.2) (j.2.trans (Nat.lt_succ_self _))
  have h₃ := h (Nat.succ_lt_succ j.2) (i.2.trans (Nat.lt_succ_self _))
  push_cast at h₂ h₃
  simp only [affineCartanA, Matrix.of_apply, CartanMatrix.A, h₁,
    eq_comm (b := (_ + 1 : ZMod (n + 2))), h₂, h₃, Fin.ext_iff]
  lia

variable {n : ℕ} (v : ZMod n → ℤ)

/-- The matrix is the discrete Laplace operator of the cycle. -/
theorem affineCartanA_mulVec [NeZero n] (i : ZMod n) :
    (affineCartanA n *ᵥ v) i = 2 * v i - v (i + 1) - v (i - 1) := by
  have h (x : ZMod n) : i = x + 1 ↔ i - 1 = x := sub_eq_iff_eq_add.symm
  simp [affineCartanA, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, h]

/-- The quadratic form of the matrix is a sum of squares over the edges of the cycle. -/
theorem dotProduct_affineCartanA_mulVec [NeZero n] :
    v ⬝ᵥ affineCartanA n *ᵥ v = ∑ i, (v i - v (i + 1)) ^ 2 := by
  have h : ∑ i, v i * v (i - 1) = ∑ i, v (i + 1) * v i :=
    (Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => by simp).symm
  have h' : ∑ i, v (i + 1) ^ 2 = ∑ i, v i ^ 2 := Equiv.sum_comp (Equiv.addRight 1) fun i => v i ^ 2
  simp only [dotProduct, affineCartanA_mulVec, mul_sub, sub_sq, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, h, h']
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The matrix is singular of corank one: its kernel consists of the constant vectors. -/
theorem affineCartanA_mulVec_eq_zero_iff [NeZero n] :
    affineCartanA n *ᵥ v = 0 ↔ ∀ i, v i = v 0 := by
  constructor
  · intro h i
    have h₁ := dotProduct_affineCartanA_mulVec v
    rw [h, dotProduct_zero, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h₁
    have h₂ (i : ZMod n) : v (i + 1) = v i := by
      have := h₁ i (Finset.mem_univ i)
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact this.symm
    rw [← ZMod.natCast_zmod_val i]
    induction i.val with
    | zero => simp
    | succ k hk => rw [Nat.cast_succ, h₂, hk]
  · intro h
    ext i
    rw [affineCartanA_mulVec, h, h (i + 1), h (i - 1), Pi.zero_apply]
    ring

/-- The determinant vanishes, so the matrix is not of finite type. -/
theorem det_affineCartanA (n : ℕ) [NeZero n] : (affineCartanA n).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.1
    ⟨1, one_ne_zero, (affineCartanA_mulVec_eq_zero_iff 1).2 fun _ => rfl⟩

end Published.KacMoody
