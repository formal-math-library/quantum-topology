/-
Tests for the cyclic commutator relations.
-/
import Canon.Skein.Torus.CyclicCommutator
import Canon.Skein.Algebra.Stacking
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Tests for `Skein.cyclicCommutatorRelators`

* The three relations written out: the set consists of the elements of the relations
  `[t₁, t₂]_A = δ t₃`, `[t₂, t₃]_A = δ t₁` and `[t₃, t₁]_A = δ t₂` (`mem_iff`), and all three
  hold exactly when the set is contained in `{0}` (`subset_zero_iff`).
* Properties: the set is the same for `(t₂, t₃, t₁)` as for `(t₁, t₂, t₃)` (`comp_add_one`); at
  `A = 1`, where `δ = 0`, the relations say that the three elements commute with each other
  (`one_subset_zero_iff`).
* Examples: in a commutative ring the triple `(A + A⁻¹, A + A⁻¹, A + A⁻¹)` satisfies the three
  relations (`const_add_inv`). Over `ℤ/17` with `A = 2`, where `A² = 4` is a square root of `-1`
  and `δ = 8`, the multiples by `A + A⁻¹ = 11` of the three Pauli matrices satisfy them
  (`pauli_relators`), although they do not commute (`pauli_not_commute`).
* Things that fail: the same three matrices in the reverse order do not satisfy the relations
  (`pauli_reverse_relators`), so the order of the two factors of the deformed commutator matters;
  and over `ℚ` with `A = 2` the triple `(1, 2, 3)` gives the three non-zero elements `-33/4`,
  `21/4` and `-3` (`rat_relators`).
* The set is the one given by the deformed commutator `deformedCommutator` and the scalar
  `Kauffman.delta` of the skein algebras (`eq_range_deformedCommutator`).
-/

namespace Skein.CyclicCommutatorSanity

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- The three relations written out: the set consists of the elements of the relations
`[t₁, t₂]_A = δ t₃`, `[t₂, t₃]_A = δ t₁` and `[t₃, t₁]_A = δ t₂`. -/
theorem mem_iff (A : Rˣ) (t₁ t₂ t₃ x : B) :
    x ∈ cyclicCommutatorRelators A ![t₁, t₂, t₃] ↔
      x = (A : R) • (t₁ * t₂) - (↑A⁻¹ : R) • (t₂ * t₁) - ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • t₃ ∨
      x = (A : R) • (t₂ * t₃) - (↑A⁻¹ : R) • (t₃ * t₂) - ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • t₁ ∨
      x = (A : R) • (t₃ * t₁) - (↑A⁻¹ : R) • (t₁ * t₃) - ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • t₂ := by
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The three relations hold for `t₁, t₂, t₃` exactly when the set is contained in `{0}`. -/
theorem subset_zero_iff (A : Rˣ) (t₁ t₂ t₃ : B) :
    cyclicCommutatorRelators A ![t₁, t₂, t₃] ⊆ {0} ↔
      (A : R) • (t₁ * t₂) - (↑A⁻¹ : R) • (t₂ * t₁) = ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • t₃ ∧
      (A : R) • (t₂ * t₃) - (↑A⁻¹ : R) • (t₃ * t₂) = ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • t₁ ∧
      (A : R) • (t₃ * t₁) - (↑A⁻¹ : R) • (t₁ * t₃) = ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • t₂ := by
  constructor
  · intro h
    have h' := fun x hx => Set.mem_singleton_iff.mp (h ((mem_iff A t₁ t₂ t₃ x).mpr hx))
    exact ⟨sub_eq_zero.mp (h' _ (Or.inl rfl)),
      sub_eq_zero.mp (h' _ (Or.inr (Or.inl rfl))), sub_eq_zero.mp (h' _ (Or.inr (Or.inr rfl)))⟩
  · rintro ⟨h₁, h₂, h₃⟩ x hx
    rcases (mem_iff A t₁ t₂ t₃ x).mp hx with rfl | rfl | rfl
    · exact sub_eq_zero.mpr h₁
    · exact sub_eq_zero.mpr h₂
    · exact sub_eq_zero.mpr h₃

/-- The relations for `(t₂, t₃, t₁)` are those for `(t₁, t₂, t₃)`. -/
theorem comp_add_one (A : Rˣ) (t : Fin 3 → B) :
    cyclicCommutatorRelators A (fun i => t (i + 1)) = cyclicCommutatorRelators A t := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i + 1, by simp only [add_assoc]; rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i + 2, ?_⟩
    have h : ∀ j : Fin 3, j + 2 + 1 = j := by decide
    simp only [h, add_assoc]

/-- At `A = 1` the three relations say that `t₁`, `t₂`, `t₃` commute with each other. -/
theorem one_subset_zero_iff (t₁ t₂ t₃ : B) :
    cyclicCommutatorRelators (1 : Rˣ) ![t₁, t₂, t₃] ⊆ {0} ↔
      t₁ * t₂ = t₂ * t₁ ∧ t₂ * t₃ = t₃ * t₂ ∧ t₃ * t₁ = t₁ * t₃ := by
  rw [subset_zero_iff]
  simp [sub_eq_zero]

/-- In a commutative ring the triple `(A + A⁻¹, A + A⁻¹, A + A⁻¹)` satisfies the three
relations. -/
theorem const_add_inv (A : Rˣ) :
    cyclicCommutatorRelators A (fun _ : Fin 3 => (A : R) + (↑A⁻¹ : R)) = {0} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    simp only [smul_eq_mul, Set.mem_singleton_iff]
    ring
  · rintro rfl
    exact ⟨0, by simp only [smul_eq_mul]; ring⟩

/-- The inverse of a unit of `ℤ/17` equal to `2` is `9`. -/
theorem inv_eq_nine (A : (ZMod 17)ˣ) (hA : (A : ZMod 17) = 2) : (↑A⁻¹ : ZMod 17) = 9 := by
  have h : (↑A⁻¹ : ZMod 17) = 9 * ((A : ZMod 17) * ↑A⁻¹) := by
    rw [hA, ← mul_assoc]
    have h18 : (9 : ZMod 17) * 2 = 1 := by decide
    rw [h18, one_mul]
  rw [h, Units.mul_inv, mul_one]

/-- Over `ℤ/17` with `A = 2`, where `A² = 4` is a square root of `-1` and `δ = 8`, the three
Pauli matrices (with `4` for the square root of `-1`) multiplied by `A + A⁻¹ = 11` satisfy the
three relations. -/
theorem pauli_relators (A : (ZMod 17)ˣ) (hA : (A : ZMod 17) = 2) :
    cyclicCommutatorRelators A
      ![(!![0, 11; 11, 0] : Matrix (Fin 2) (Fin 2) (ZMod 17)), !![0, -44; 44, 0],
        !![11, 0; 0, -11]] = {0} := by
  ext x
  rw [mem_iff, inv_eq_nine A hA, hA, Set.mem_singleton_iff]
  have h₁ : (2 : ZMod 17) • ((!![0, 11; 11, 0] : Matrix (Fin 2) (Fin 2) (ZMod 17)) *
      !![0, -44; 44, 0]) - (9 : ZMod 17) • (!![0, -44; 44, 0] * !![0, 11; 11, 0]) -
      ((2 : ZMod 17) ^ 2 - 9 ^ 2) • !![11, 0; 0, -11] = 0 := by decide
  have h₂ : (2 : ZMod 17) • ((!![0, -44; 44, 0] : Matrix (Fin 2) (Fin 2) (ZMod 17)) *
      !![11, 0; 0, -11]) - (9 : ZMod 17) • (!![11, 0; 0, -11] * !![0, -44; 44, 0]) -
      ((2 : ZMod 17) ^ 2 - 9 ^ 2) • !![0, 11; 11, 0] = 0 := by decide
  have h₃ : (2 : ZMod 17) • ((!![11, 0; 0, -11] : Matrix (Fin 2) (Fin 2) (ZMod 17)) *
      !![0, 11; 11, 0]) - (9 : ZMod 17) • (!![0, 11; 11, 0] * !![11, 0; 0, -11]) -
      ((2 : ZMod 17) ^ 2 - 9 ^ 2) • !![0, -44; 44, 0] = 0 := by decide
  rw [h₁, h₂, h₃]
  simp

/-- The first two of these three matrices do not commute. -/
theorem pauli_not_commute :
    (!![0, 11; 11, 0] : Matrix (Fin 2) (Fin 2) (ZMod 17)) * !![0, -44; 44, 0] ≠
      !![0, -44; 44, 0] * !![0, 11; 11, 0] := by
  decide

/-- In the reverse order the three matrices do not satisfy the relations: the order of the two
factors of the deformed commutator matters. -/
theorem pauli_reverse_relators (A : (ZMod 17)ˣ) (hA : (A : ZMod 17) = 2) :
    (0 : Matrix (Fin 2) (Fin 2) (ZMod 17)) ∉
      cyclicCommutatorRelators A
        ![(!![11, 0; 0, -11] : Matrix (Fin 2) (Fin 2) (ZMod 17)), !![0, -44; 44, 0],
          !![0, 11; 11, 0]] := by
  rw [mem_iff, inv_eq_nine A hA, hA]
  decide

/-- Over `ℚ` with `A = 2` the triple `(1, 2, 3)` gives the elements `-33/4`, `21/4` and `-3`,
none of which is `0`. -/
theorem rat_relators (A : ℚˣ) (hA : (A : ℚ) = 2) :
    cyclicCommutatorRelators A ![(1 : ℚ), 2, 3] = {-33 / 4, 21 / 4, -3} := by
  have hinv : (↑A⁻¹ : ℚ) = 1 / 2 := by
    rw [Units.val_inv_eq_inv_val, hA, one_div]
  ext x
  rw [mem_iff, hinv, hA]
  simp only [smul_eq_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
  norm_num

/-- The set is the one defined through the deformed commutator and the scalar `δ` of the skein
algebras. -/
theorem eq_range_deformedCommutator (A : Rˣ) (t : Fin 3 → B) :
    cyclicCommutatorRelators A t =
      Set.range fun i => deformedCommutator A (t i) (t (i + 1)) - Kauffman.delta A • t (i + 2) :=
  rfl

end Skein.CyclicCommutatorSanity
