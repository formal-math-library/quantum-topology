import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cells of a scaled lattice

The points `(k + 1/2) / N` of `ℝⁿ` are the centres of the cubes `[k / N, (k + 1) / N]`.  A finite
set of indices stands for the union of its cubes; its outer facets are those between a cube of
the set and one outside it.

## Main definitions

* `VolumeConjecture.Expansion.cell N k`: the cube of index `k`.
* `VolumeConjecture.Expansion.cellCenter N k`: its centre.
* `VolumeConjecture.Expansion.IsOuterFacet N S j x`: `x` lies on an outer facet of `S` orthogonal
  to the `j`-th axis.
* `VolumeConjecture.Expansion.complexPoint x y`: the point `x + i y` of `ℂⁿ`.
-/

noncomputable section

open Set MeasureTheory

namespace VolumeConjecture.Expansion

variable {n : ℕ}

/-- The point `x + i y` of `ℂⁿ`. -/
def complexPoint (x y : Fin n → ℝ) : Fin n → ℂ := fun i => x i + y i * Complex.I

/-- The cube `[k / N, (k + 1) / N]` of index `k`. -/
def cell (N : ℕ) (k : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Icc (fun i => (k i : ℝ) / N) fun i => ((k i : ℝ) + 1) / N

/-- The centre `(k + 1/2) / N` of a cube. -/
def cellCenter (N : ℕ) (k : Fin n → ℤ) : Fin n → ℝ := fun i => (2 * (k i : ℝ) + 1) / (2 * N)

/-- The point lies on a facet orthogonal to the axis `j` between a cube of `S` and a cube
outside `S`. -/
def IsOuterFacet (N : ℕ) (S : Finset (Fin n → ℤ)) (j : Fin n) (x : Fin n → ℝ) : Prop :=
  ∃ k ∈ S, x ∈ cell N k ∧ ((x j = (k j : ℝ) / N ∧ k - Pi.single j 1 ∉ S) ∨
    (x j = ((k j : ℝ) + 1) / N ∧ k + Pi.single j 1 ∉ S))

@[simp]
theorem complexPoint_apply (x y : Fin n → ℝ) (i : Fin n) :
    complexPoint x y i = x i + y i * Complex.I := rfl

@[fun_prop]
theorem continuous_complexPoint {α : Type*} [TopologicalSpace α] {f g : α → Fin n → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => complexPoint (f a) (g a) := by
  unfold complexPoint
  fun_prop

theorem measurableSet_cell (N : ℕ) (k : Fin n → ℤ) : MeasurableSet (cell N k) := measurableSet_Icc

theorem isCompact_cell (N : ℕ) (k : Fin n → ℤ) : IsCompact (cell N k) := isCompact_Icc

theorem cellCenter_mem_cell (N : ℕ) (k : Fin n → ℤ) : cellCenter N k ∈ cell N k := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;>
  · simp only [cellCenter]
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    · have : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

/-- A cube has volume `N⁻ⁿ`. -/
theorem volume_real_cell (N : ℕ) (k : Fin n → ℤ) :
    volume.real (cell N k) = ((N : ℝ) ^ n)⁻¹ := by
  rw [Measure.real, cell, Real.volume_Icc_pi_toReal]
  · simp [← sub_div]
  · exact fun i => div_le_div_of_nonneg_right (by linarith) (by positivity)

end VolumeConjecture.Expansion

end
