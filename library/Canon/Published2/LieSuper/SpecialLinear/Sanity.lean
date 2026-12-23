import Canon.Published2.LieSuper.SpecialLinear
import Canon.LieSuper.Classical
import Mathlib.Algebra.Lie.Classical

/-!
# Tests of the matrices of supertrace zero

Without odd basis vectors these are the matrices of trace zero and the action is the commutator.
With the supercommutator as bracket the matrices of supertrace zero form the Lie superalgebra
`sl(m|n)`, on which all matrices act.
-/

namespace Published2.SpecialLinearTests

open _root_.Published2.LieSuper _root_.LieSuper LieSuperalgebraB Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {ε : ι → ZMod 2}

/-- If all basis vectors are even, the matrices of supertrace zero are those of trace zero. -/
theorem mem_specialLinear_zero (X : Matrix ι ι R) :
    X ∈ specialLinear R (0 : ι → ZMod 2) ↔ X ∈ LieAlgebra.SpecialLinear.sl ι R := by
  rw [LieAlgebra.SpecialLinear.sl, specialLinear, LinearMap.mem_ker, supertrace_apply]
  simp [Matrix.trace]

/-- The identity matrix has supertrace zero when there are as many even as odd basis vectors. -/
theorem one_mem_specialLinear :
    ∀ m n : ℕ, 1 ∈ specialLinear ℤ (blockParity (Fin m) (Fin n)) ↔ m = n := by
  intro m n
  rw [specialLinear, LinearMap.mem_ker, supertrace_apply]
  simp [blockParity, ZMod.val_one, add_neg_eq_zero]

/-- All matrices act on those of supertrace zero: the supercommutator of two homogeneous matrices
acts as the supercommutator of their actions. -/
theorem specialLinearAdjoint_superCommutator {i j : ZMod 2} {X Y : Matrix ι ι R}
    (hX : X ∈ parityPart ε i) (hY : Y ∈ parityPart ε j) :
    specialLinearAdjoint ε (superCommutator (parityPart (R := R) ε) X Y) =
      specialLinearAdjoint ε X * specialLinearAdjoint ε Y -
        (-1 : R) ^ (i.val * j.val) • (specialLinearAdjoint ε Y * specialLinearAdjoint ε X) := by
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  have key : ∀ {k : ZMod 2} {Z : Matrix ι ι R}, Z ∈ parityPart ε k →
      superCommutator (parityPart (R := R) ε) (superCommutator (parityPart (R := R) ε) X Y) Z =
        superCommutator (parityPart (R := R) ε) X (superCommutator (parityPart (R := R) ε) Y Z) -
          (-1 : R) ^ (i.val * j.val) • superCommutator (parityPart (R := R) ε) Y
            (superCommutator (parityPart (R := R) ε) X Z) := by
    intro k Z hZ
    rw [superCommutator_of_mem (superCommutator_mem _ hX hY) hZ,
      superCommutator_of_mem hX (superCommutator_mem _ hY hZ),
      superCommutator_of_mem hY (superCommutator_mem _ hX hZ), superCommutator_of_mem hX hY,
      superCommutator_of_mem hX hZ, superCommutator_of_mem hY hZ]
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;>
      simp [ZMod.val_one, h11, mul_sub, sub_mul, mul_add, add_mul, mul_assoc] <;> abel
  refine LinearMap.ext fun Z => Subtype.ext ?_
  have h0 := key (proj_mem (parityPart (R := R) ε) 0 (Z : Matrix ι ι R))
  have h1 := key (proj_mem (parityPart (R := R) ε) 1 (Z : Matrix ι ι R))
  have h := congrArg₂ (· + ·) h0 h1
  simp only [sub_add_sub_comm, ← smul_add, ← map_add, proj_zero_add_proj_one] at h
  exact h

/-- The component of degree `i` keeps the entries of degree `i` and has zeros elsewhere. -/
theorem specialLinearComponent_apply (i : ZMod 2) (X : specialLinear R ε) (a b : ι) :
    (specialLinearComponent ε i X : Matrix ι ι R) a b =
      if ε a + ε b = i then (X : Matrix ι ι R) a b else 0 := by
  change GradedAlgebra.proj (parityPart (R := R) ε) i X a b = _
  split_ifs with h
  · conv_rhs => rw [← proj_zero_add_proj_one (parityPart (R := R) ε) (X : Matrix ι ι R)]
    rw [Matrix.add_apply]
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · rw [proj_mem (parityPart (R := R) ε) 1 (X : Matrix ι ι R) a b (by rw [h]; decide), add_zero]
    · rw [proj_mem (parityPart (R := R) ε) 0 (X : Matrix ι ι R) a b (by rw [h]; decide), zero_add]
  · exact proj_mem (parityPart (R := R) ε) i (X : Matrix ι ι R) a b h

/-- The odd component of a matrix in `sl(1|1)`. -/
theorem specialLinearComponent_one_one : ∀ X : specialLinear ℤ (![0, 1] : Fin 2 → ZMod 2),
    (X : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2; 3, 1] →
      (specialLinearComponent _ 1 X : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 2; 3, 0] := by
  intro X hX
  ext a b
  rw [specialLinearComponent_apply, hX]
  have h11 : (1 : ZMod 2) + 1 ≠ 1 := by decide
  fin_cases a <;> fin_cases b <;> simp [h11]

/-- With the action as bracket and the components as parts the matrices of supertrace zero are the
Lie superalgebra `sl(m|n)`. -/
theorem exists_isSl (m n : ℕ) :
    ∃ g : LieSuperalgebraB R (specialLinear R (blockParity (Fin m) (Fin n))), g.IsSl m n ∧
      (∀ X Y, g.bracket X Y = specialLinearAdjoint _ (X : Matrix _ _ R) Y) ∧
      ∀ i X, X ∈ g.part i ↔ specialLinearComponent _ i X = X := by
  set ε := blockParity (Fin m) (Fin n)
  refine ⟨ofSubmodule (parityPart (R := R) ε) _ (ker_supertrace_closed ε) (ker_supertrace_graded ε),
    ⟨ker_supertrace_closed ε, ker_supertrace_graded ε, LinearMap.id, Function.surjective_id,
      fun X => ?_, fun i X hX => hX, fun X Y Z hZ => Subtype.ext hZ⟩, fun X Y => rfl, fun i X => ?_⟩
  · exact Subtype.ext_iff.trans (Submodule.mem_bot R).symm
  · refine ⟨fun hX => Subtype.ext ?_, fun hX => ?_⟩
    · exact (proj_of_mem hX i).trans (if_pos rfl)
    · rw [← hX]
      exact proj_mem (parityPart (R := R) ε) i (X : Matrix _ _ R)

/-- In `sl(1|1)`, the bracket of the two odd matrix units is their anticommutator, the identity
matrix, and the bracket of an even with an odd matrix unit is their commutator. -/
theorem specialLinearAdjoint_one_one :
    (∀ Y : specialLinear ℤ (![0, 1] : Fin 2 → ZMod 2),
      (Y : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 0; 1, 0] →
        (specialLinearAdjoint _ !![0, 1; 0, 0] Y : Matrix (Fin 2) (Fin 2) ℤ) = 1) ∧
    ∀ Y : specialLinear ℤ (![0, 1] : Fin 2 → ZMod 2),
      (Y : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 0; 1, 0] →
        (specialLinearAdjoint _ !![0, 0; 0, 1] Y : Matrix (Fin 2) (Fin 2) ℤ) = Y := by
  have h1 : !![0, 1; 0, 0] ∈ parityPart (R := ℤ) (![0, 1] : Fin 2 → ZMod 2) 1 := by
    intro a b; fin_cases a <;> fin_cases b <;> simp
  have h2 : !![0, 0; 1, 0] ∈ parityPart (R := ℤ) (![0, 1] : Fin 2 → ZMod 2) 1 := by
    intro a b; fin_cases a <;> fin_cases b <;> simp
  have h3 : !![0, 0; 0, 1] ∈ parityPart (R := ℤ) (![0, 1] : Fin 2 → ZMod 2) 0 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    intro a b; fin_cases a <;> fin_cases b <;> simp [h11]
  constructor
  · intro Y hY
    change superCommutator _ _ (Y : Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [hY, superCommutator_of_mem h1 h2]
    decide
  · intro Y hY
    change superCommutator _ _ (Y : Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [hY, superCommutator_of_mem h3 h2]
    decide

end Published2.SpecialLinearTests
