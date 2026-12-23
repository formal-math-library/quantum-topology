import Canon.AlgebraicGeometry.IndCoh.ShiftedTangent
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.ShiftedTangent

open CategoryTheory

/-- The number of cells of `S²` in each degree: `1, 1, 2` in degrees `0, 1, 2`. -/
def sphereCells (i : ℤ) : ℕ := if i = 2 then 2 else if i = 0 ∨ i = 1 then 1 else 0

/-- The cellular coboundary matrix `C^i → C^j` of `S²`: nonzero only for `i = 1`, `j = 2`,
where it sends `e^*` to `D₊^* - D₋^*`. -/
def sphereIncidence (i j : ℤ) : Matrix (Fin (sphereCells j)) (Fin (sphereCells i)) ℚ :=
  fun a _ => if i = 1 ∧ j = 2 then (if a.val = 0 then 1 else -1) else 0

/-- The cellular cochain complex `C*(S²; ℚ)` (one vertex, the equator, two hemispheres). -/
noncomputable def sphereCochains : CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X i := ModuleCat.of ℚ (Fin (sphereCells i) → ℚ)
  d i j := ModuleCat.ofHom (Matrix.toLin' (sphereIncidence i j))
  shape i j hij := by
    have h : sphereIncidence i j = 0 := by
      ext a b
      have : ¬ (i = 1 ∧ j = 2) := by
        rintro ⟨rfl, rfl⟩; exact hij (by simp)
      simp [sphereIncidence, this]
    rw [h, map_zero]; rfl
  d_comp_d' i j k _ _ := by
    have h : sphereIncidence j k * sphereIncidence i j = 0 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hj : j = 2
      · simp [sphereIncidence, hj]
      · simp [sphereIncidence, hj]
    change ModuleCat.ofHom _ ≫ ModuleCat.ofHom _ = 0
    rw [← ModuleCat.ofHom_comp, ← Matrix.toLin'_mul, h, map_zero]
    rfl

/-- `S²` has one 1-cell, the equator. -/
theorem sum_sphereCells_one (g : Fin (sphereCells 1) → ℚ) : ∑ a, g a = g ⟨0, by decide⟩ :=
  Fin.sum_univ_one g

/-- `S²` has two 2-cells, the hemispheres. -/
theorem sum_sphereCells_two (g : Fin (sphereCells 2) → ℚ) :
    ∑ a, g a = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ :=
  Fin.sum_univ_two g

/-- The fundamental class of `S²`: the sum of the values on the two hemispheres. -/
noncomputable def sphereTrace : (Fin (sphereCells 2) → ℚ) →ₗ[ℚ] ℚ :=
  ∑ a, LinearMap.proj a

/-- The orientation of the 2-sphere on its cellular cochains `C*(S²; ℚ)`: evaluation on the
fundamental class `[S²] = D₊ + D₋`, which kills `δ e^* = D₊^* - D₋^*` and identifies
`H²(S²; ℚ) = ℚ²/ℚ(1, -1)` with `ℚ`. -/
noncomputable def sphereCellularOrientation :
    CochainComplex.SurfaceOrientation sphereCochains where
  trace := ModuleCat.ofHom sphereTrace
  d_comp_trace := by
    ext (x : Fin (sphereCells 1) → ℚ)
    change ∑ a, Matrix.toLin' (sphereIncidence 1 2) x a = 0
    rw [sum_sphereCells_two]
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, sphereIncidence]
  surjective_trace := by
    intro r
    refine ⟨⟨(fun a => if a.val = 0 then r else 0 : Fin (sphereCells 2) → ℚ),
      LinearMap.mem_ker.mpr (funext fun a => absurd a.2 (by simp [sphereCells]))⟩, ?_⟩
    change ∑ a : Fin (sphereCells 2), (if a.val = 0 then r else 0) = r
    rw [sum_sphereCells_two]
    simp
  ker_trace_inf_ker_le := by
    rintro (v : Fin (sphereCells 2) → ℚ) ⟨hv, -⟩
    have hv' : ∑ a, v a = 0 := hv
    rw [sum_sphereCells_two] at hv'
    refine ⟨(fun _ => v ⟨0, by decide⟩ : Fin (sphereCells 1) → ℚ), ?_⟩
    change Matrix.toLin' (sphereIncidence 1 2) _ = v
    ext ⟨a, ha⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, sum_sphereCells_one]
    have h2 : sphereCells 2 = 2 := rfl
    rcases a with _ | _ | a
    · simp [sphereIncidence]
    · simp [sphereIncidence]; linarith
    · omega

end RT.Witnesses.AlgebraicGeometry.IndCoh.ShiftedTangent
