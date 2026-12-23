import Canon.RingTheory.MatrixRing
import Canon.RingTheory.PrimeRing
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests for the matrix ring `M_n(C)`

The elements and the ring operations of `RingCat.matrix n C` are those of square matrices:
entrywise addition, the row-by-column product, the identity matrix. A product is computed in
`M_2(ℤ)`, which is not commutative; `M_1(C)` is `C`, `M_0(C)` is the zero ring, `M_n(ℤ/q)` has
`q ^ (n * n)` elements, and over an integral domain the matrix ring is prime.
-/

namespace RingCat

universe u

section General

variable (n : ℕ) (C : Type u) [CommRing C]

/-- The elements of `M_n(C)` are the `n × n` arrays with entries in `C`. -/
theorem matrix_carrier : (RingCat.matrix n C : Type u) = Matrix (Fin n) (Fin n) C := rfl

/-- Addition in `M_n(C)` is entrywise. -/
theorem matrix_add_apply (A B : RingCat.matrix n C) (i j : Fin n) : (A + B) i j = A i j + B i j := rfl

/-- Multiplication in `M_n(C)` is the row-by-column product. -/
theorem matrix_mul_apply (A B : RingCat.matrix n C) (i j : Fin n) :
    (A * B) i j = ∑ k, A i k * B k j := rfl

/-- The unit of `M_n(C)` is the identity matrix. -/
theorem matrix_one_apply (i j : Fin n) : (1 : RingCat.matrix n C) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

/-- The zero of `M_n(C)` is the zero matrix. -/
theorem matrix_zero_apply (i j : Fin n) : (0 : RingCat.matrix n C) i j = 0 := rfl

end General

/-- A product computed in `M_2(ℤ)`. -/
theorem matrix_two_mul_example :
    (!![1, 2; 3, 4] * !![0, 1; 1, 0] : RingCat.matrix 2 ℤ) = !![2, 1; 4, 3] := by
  change (!![1, 2; 3, 4] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) = !![2, 1; 4, 3]
  decide

/-- A sum computed in `M_2(ℤ)`. -/
theorem matrix_two_add_example :
    (!![1, 2; 3, 4] + !![0, 1; 1, 0] : RingCat.matrix 2 ℤ) = !![1, 3; 4, 4] := by
  change (!![1, 2; 3, 4] + !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 3; 4, 4]
  decide

/-- The ring `M_2(ℤ)` is not commutative, so its product is not the entrywise one. -/
theorem matrix_two_not_commutative :
    ∃ A B : RingCat.matrix 2 ℤ, A * B ≠ B * A := by
  refine ⟨!![1, 2; 3, 4], !![0, 1; 1, 0], ?_⟩
  change (!![1, 2; 3, 4] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ≠ !![0, 1; 1, 0] * !![1, 2; 3, 4]
  decide

/-- `M_0(C)` is the zero ring. -/
theorem matrix_zero_subsingleton (C : Type u) [CommRing C] : Subsingleton (RingCat.matrix 0 C) :=
  inferInstanceAs (Subsingleton (Matrix (Fin 0) (Fin 0) C))

/-- `M_1(C)` is isomorphic to `C`. -/
theorem matrix_one_ringEquiv (C : Type u) [CommRing C] : Nonempty (RingCat.matrix 1 C ≃+* C) :=
  ⟨{ toFun := fun A => A 0 0
     invFun := fun c => Matrix.of fun _ _ => c
     left_inv := fun A => by
       refine Matrix.ext fun i j => ?_
       rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
       rfl
     right_inv := fun c => rfl
     map_mul' := fun A B => by
       rw [matrix_mul_apply, Fin.sum_univ_one]
     map_add' := fun A B => rfl }⟩

/-- The ring `M_n(ℤ/q)` has `q ^ (n * n)` elements. -/
theorem matrix_card (n q : ℕ) [NeZero q] : Nat.card (RingCat.matrix n (ZMod q)) = q ^ (n * n) := by
  change Nat.card (Fin n → Fin n → ZMod q) = _
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_pi, ZMod.card, ← pow_mul]

/-- Over an integral domain `D` and for `n ≥ 1`, the matrix ring `M_n(D)` is a prime ring. -/
theorem matrix_isPrimeRing (n : ℕ) (hn : 0 < n) (D : Type u) [CommRing D] [IsDomain D] :
    IsPrimeRingB (RingCat.matrix n D) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  change IsPrimeRingB (Matrix (Fin n) (Fin n) D)
  refine ⟨inferInstance, fun A B h => ?_⟩
  by_contra hAB
  rw [not_or] at hAB
  obtain ⟨hA, hB⟩ := hAB
  have hA' : ∃ i j, A i j ≠ 0 := by
    by_contra hcon
    exact hA (Matrix.ext fun i j => not_not.1 fun hij => hcon ⟨i, j, hij⟩)
  obtain ⟨i, j, hij⟩ := hA'
  refine hB (Matrix.ext fun k l => ?_)
  have key : (A * Matrix.single j k (1 : D) * B) i l = A i j * B k l := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [Matrix.mul_single_apply_same, mul_one]
    · intro m _ hm
      rw [Matrix.mul_single_apply_of_ne (1 : D) j k i m hm A, zero_mul]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have h0 := congrFun (congrFun (h (Matrix.single j k (1 : D))) i) l
  rw [key] at h0
  exact (mul_eq_zero.1 h0).resolve_left hij

/-- The ring `M_2(ℤ/4)` is not prime. -/
theorem matrix_two_zmod_four_not_isPrimeRing : ¬ IsPrimeRingB (RingCat.matrix 2 (ZMod 4)) := by
  change ¬ IsPrimeRingB (Matrix (Fin 2) (Fin 2) (ZMod 4))
  intro h
  have h2 : ∀ r : Matrix (Fin 2) (Fin 2) (ZMod 4), (2 : Matrix (Fin 2) (Fin 2) (ZMod 4)) * r * 2 = 0 := by
    intro r
    have e : (2 : Matrix (Fin 2) (Fin 2) (ZMod 4)) * r * 2 = (2 * 2) * r := by
      rw [mul_assoc, (Commute.ofNat_right r 2).eq, ← mul_assoc]
    rw [e]
    have : (2 * 2 : Matrix (Fin 2) (Fin 2) (ZMod 4)) = 0 := by decide
    rw [this, zero_mul]
  have hne : (2 : Matrix (Fin 2) (Fin 2) (ZMod 4)) ≠ 0 := by decide
  rcases h.2 2 2 h2 with h' | h' <;> exact hne h'

end RingCat
