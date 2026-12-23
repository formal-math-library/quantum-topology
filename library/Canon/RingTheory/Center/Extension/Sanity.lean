import Canon.RingTheory.Center.Extension
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic

/-!
Tests for `Subring.IsCentralExtension`: the source's example `ℤ ⊂ ℤ[i]`, a noncommutative
example (scalar matrices), subrings that fail (all matrices; diagonal matrices, which are
commutative but not central), and the first properties.
-/

namespace CentralExtensionSanity

open Matrix

/-- The copy of `ℤ` inside the Gaussian integers `ℤ[i]`. -/
def intInGaussian : Subring GaussianInt := (Int.castRingHom GaussianInt).range

/-- The scalar matrices `ℤ · 1` inside `M₂(ℤ)`. -/
def scalarMatrices : Subring (Matrix (Fin 2) (Fin 2) ℤ) :=
  (algebraMap ℤ (Matrix (Fin 2) (Fin 2) ℤ)).range

/-- The diagonal matrices inside `M₂(ℤ)`: a commutative subring that is not central. -/
def diagonalMatrices : Subring (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, ha', hb, hb']
  one_mem' := by constructor <;> simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    constructor <;> simp [ha, ha', hb, hb']
  zero_mem' := by constructor <;> simp
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    constructor <;> simp [ha, ha']

/-- The source's example: `ℤ[i]` is a central ring extension of `ℤ`. -/
theorem intInGaussian_isCentralExtension : intInGaussian.IsCentralExtension := by
  intro x _
  exact Subring.mem_center_iff.mpr fun y => mul_comm y x

/-- In the source's example the subring is proper: `i` is not an integer. -/
theorem intInGaussian_ne_top : intInGaussian ≠ ⊤ := by
  intro h
  have hi : (⟨0, 1⟩ : GaussianInt) ∈ intInGaussian := h ▸ Subring.mem_top _
  obtain ⟨n, hn⟩ := hi
  have := congrArg Zsqrtd.im hn
  simp at this

/-- A noncommutative example: `M₂(ℤ)` is a central ring extension of the scalar matrices. -/
theorem scalarMatrices_isCentralExtension : scalarMatrices.IsCentralExtension := by
  rintro _ ⟨n, rfl⟩
  exact Subring.mem_center_iff.mpr fun y => (Algebra.commutes n y).symm

/-- `M₂(ℤ)` is not a central ring extension of itself. -/
theorem not_isCentralExtension_top_matrix :
    ¬ (⊤ : Subring (Matrix (Fin 2) (Fin 2) ℤ)).IsCentralExtension := by
  intro h
  have h1 := Subring.mem_center_iff.mp (h (Subring.mem_top !![0, 1; 0, 0])) !![0, 0; 1, 0]
  have := congrFun (congrFun h1 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- The diagonal matrices are a commutative subring of `M₂(ℤ)`. -/
theorem diagonalMatrices_commute (a b : Matrix (Fin 2) (Fin 2) ℤ)
    (ha : a ∈ diagonalMatrices) (hb : b ∈ diagonalMatrices) : a * b = b * a := by
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hb, hb'⟩ := hb
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, ha', hb, hb', mul_comm]

/-- Commutativity of the subring is not enough: `M₂(ℤ)` is not a central ring extension of
its diagonal matrices. -/
theorem not_isCentralExtension_diagonalMatrices : ¬ diagonalMatrices.IsCentralExtension := by
  intro h
  have hd : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) ∈ diagonalMatrices := by
    constructor <;> simp
  have h1 := Subring.mem_center_iff.mp (h hd) !![0, 1; 0, 0]
  have := congrFun (congrFun h1 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- Unfolded form: every element of `C` commutes with every element of `R`. -/
theorem isCentralExtension_iff_commute {R : Type*} [Ring R] (C : Subring R) :
    C.IsCentralExtension ↔ ∀ c ∈ C, ∀ r : R, c * r = r * c :=
  ⟨fun h _ hc r => (Subring.mem_center_iff.mp (h hc) r).symm,
    fun h _ hc => Subring.mem_center_iff.mpr fun r => (h _ hc r).symm⟩

/-- The subring of a central ring extension is commutative, as the source asks. -/
theorem IsCentralExtension_mul_comm {R : Type*} [Ring R] {C : Subring R}
    (h : C.IsCentralExtension) (a b : C) : a * b = b * a :=
  Subtype.ext ((isCentralExtension_iff_commute C).mp h a a.2 b)

/-- The prime subring is always central. -/
theorem isCentralExtension_bot {R : Type*} [Ring R] : (⊥ : Subring R).IsCentralExtension :=
  bot_le

/-- `C` may be the whole centre `Z(R)`. -/
theorem isCentralExtension_center {R : Type*} [Ring R] :
    (Subring.center R).IsCentralExtension :=
  le_rfl

/-- `C` may be all of `R`, and this happens exactly when `R` is commutative. -/
theorem isCentralExtension_top_iff {R : Type*} [Ring R] :
    (⊤ : Subring R).IsCentralExtension ↔ ∀ a b : R, a * b = b * a := by
  rw [isCentralExtension_iff_commute]
  exact ⟨fun h a b => h a (Subring.mem_top a) b, fun h a _ b => h a b⟩

/-- A subring of a central subring is central. -/
theorem IsCentralExtension_mono {R : Type*} [Ring R] {C D : Subring R} (hCD : C ≤ D)
    (h : D.IsCentralExtension) : C.IsCentralExtension :=
  le_trans hCD h

/-- The image of the structure map of an algebra is a central subring: an `Algebra C R`
with injective structure map is a central ring extension of (the image of) `C`. -/
theorem isCentralExtension_algebraMap_range (C R : Type*) [CommRing C] [Ring R] [Algebra C R] :
    (algebraMap C R).range.IsCentralExtension := by
  rintro _ ⟨c, rfl⟩
  exact Subring.mem_center_iff.mpr fun r => (Algebra.commutes c r).symm

/-- In the quaternions over `ℤ` the subring generated by `i` is not central, while the
integers are. -/
theorem not_isCentralExtension_closure_i :
    ¬ (Subring.closure {(⟨0, 1, 0, 0⟩ : Quaternion ℤ)}).IsCentralExtension := by
  intro h
  have h1 := Subring.mem_center_iff.mp (h (Subring.subset_closure rfl)) ⟨0, 0, 1, 0⟩
  have := congrArg QuaternionAlgebra.imK h1
  simp at this

end CentralExtensionSanity
