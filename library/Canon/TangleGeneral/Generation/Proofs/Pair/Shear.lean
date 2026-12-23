import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The shear between horizontal and sloped turns

A curve with unit horizontal velocity `u` and slope `m` has the velocity `(u, m)`. Adding to a
vector its pairing with `u`, times the part of the slope which is left at time `t`, times the last
unit vector carries a turn which starts at `(u, 0)` to one which starts at `(u, m)`, keeps the
last unit vector, and is undone by the opposite slope.

## Main definitions

* `TangleGeneral.Generation.shear`: the shear.

## Main results

* `TangleGeneral.Generation.shear_neg_shear`: the opposite slope undoes it.
* `TangleGeneral.Generation.shear_snoc`: the start.
-/

open scoped Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

/-- The shear of slope `m` along `u` with the remaining fraction `1 - t`. -/
def shear (u : Fin k → ℝ) (m t : ℝ) (x : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  x + ((1 - t) * m * (u ⬝ᵥ fun i ↦ x i.castSucc)) • Pi.single (Fin.last k) 1

variable (u : Fin k → ℝ) (m t : ℝ) (x : Fin (k + 1) → ℝ)

/-- The horizontal coordinates are kept. -/
@[simp]
theorem shear_castSucc (i : Fin k) : shear u m t x i.castSucc = x i.castSucc := by
  simp [shear, Fin.castSucc_ne_last]

/-- The last coordinate moves by the pairing. -/
theorem shear_last : shear u m t x (Fin.last k) =
    x (Fin.last k) + (1 - t) * m * (u ⬝ᵥ fun i ↦ x i.castSucc) := by
  simp [shear]

/-- At time `1` nothing moves. -/
@[simp]
theorem shear_one : shear u m 1 x = x := by
  simp [shear]

/-- **The opposite slope undoes the shear.** -/
theorem shear_neg_shear : shear u (-m) t (shear u m t x) = x := by
  funext i
  cases i using Fin.lastCases with
  | cast i => simp
  | last => simp [shear_last]

/-- The shear commutes with scalars. -/
theorem shear_smul (a : ℝ) : shear u m t (a • x) = a • shear u m t x := by
  funext i
  cases i using Fin.lastCases with
  | cast i => simp
  | last =>
    simp only [shear_last, Pi.smul_apply, smul_eq_mul]
    rw [show (fun i : Fin k ↦ a * x i.castSucc) = a • fun i : Fin k ↦ x i.castSucc from rfl,
      dotProduct_smul, smul_eq_mul]
    ring

variable {x} in
/-- The shear of a nonzero vector is nonzero. -/
theorem shear_ne_zero (hx : x ≠ 0) : shear u m t x ≠ 0 := fun e ↦ hx <| by
  rw [← shear_neg_shear u m t x, e, ← zero_smul ℝ (0 : Fin (k + 1) → ℝ), shear_smul, zero_smul,
    zero_smul]

/-- **The start**: the horizontal unit vector goes to the velocity of slope `m`. -/
theorem shear_snoc (hu : u ⬝ᵥ u = 1) :
    shear u m 0 (Fin.snoc (α := fun _ ↦ ℝ) u 0) = Fin.snoc (α := fun _ ↦ ℝ) u m := by
  funext i
  cases i using Fin.lastCases with
  | cast i => simp
  | last => simp [shear_last, hu]

/-- The shear is continuous in all its arguments. -/
theorem continuousOn_shear {X : Type*} [TopologicalSpace X] {S : Set X} {u : X → Fin k → ℝ}
    {m t : X → ℝ} {x : X → Fin (k + 1) → ℝ} (hu : ContinuousOn u S) (hm : ContinuousOn m S)
    (ht : ContinuousOn t S) (hx : ContinuousOn x S) :
    ContinuousOn (fun p ↦ shear (u p) (m p) (t p) (x p)) S := by
  have hd : ContinuousOn (fun p ↦ u p ⬝ᵥ fun i ↦ x p i.castSucc) S := by
    refine (continuous_fst.dotProduct continuous_snd).comp_continuousOn
      (hu.prodMk (continuousOn_pi.2 fun i ↦ ?_))
    exact (continuous_apply _).comp_continuousOn hx
  exact hx.add ((((continuousOn_const.sub ht).mul hm).mul hd).smul continuousOn_const)

end TangleGeneral.Generation
