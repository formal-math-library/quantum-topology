import Canon.TangleGeneral.Higher.Proofs.Birth.InflectionFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.LocalLevels
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightChoices

/-!
# The frame of a straight move from data at points

Data at the points of the extended simplex give a frame of a straight move: at every parameter the
fields are those of the point of the simplex with its last coordinates, the end is chosen from the
profile and the slopes.  The slope of the weighted times reads the coordinates of the times off
the vectors, so that of the last row is the coordinate along the axis.

## Main definitions

* `TangleGeneral.Higher.birthFrame`: **the frame.**

## Main results

* `TangleGeneral.Higher.slopeRead_mulVec`: **the slopes read coordinates of the vectors.**
* `TangleGeneral.Higher.covectorRead_dotProduct`, `weightedDot_slopeVelocity`: **the mark reads
  the velocities of the plane by the fields.**
-/

open Matrix Set HigherBord CobordismGeneral
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

section Frame

variable {ι : Type*} (ax : Fin (k + n)) (hi : i + 1 ≤ n) (D : ExtSimplex l → BirthPoint k n)

/-- **The frame** with centres `c` and profiles `g`, its end chosen for the slopes `R`. -/
def birthFrame [Fintype ι] (R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ)
    (c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ) (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) :
    StraightFrame k n i l :=
  StraightFrame.withChoices (R := R)
    { centre := c
      plane := fun u ↦ LinearMap.toContinuousLinearMap (D (simplexPoint u)).plane.mulVecLin
      read := fun u ↦ orthoRead ((D (simplexPoint u)).product ax hi)
      lift := fun u ↦ orthoLift ((D (simplexPoint u)).product ax hi)
      rows := fun u ↦ (D (simplexPoint u)).rowsRead ax hi
      axis := fun u ↦ (D (simplexPoint u)).axisRead ax hi
      form := fun u ↦ (D (simplexPoint u)).formRead ax hi
      profile := g
      model := g
      scale := fun _ ↦ 1
      weight := fun _ ↦ 1 }

end Frame

variable (D : BirthPoint k n) (ax : Fin (k + n)) (hi : i + 1 ≤ n)

/-- **The slopes read coordinates** of the vectors with given coordinates. -/
theorem slopeRead_mulVec (x : Fin (k + n) → ℝ) (b : Fin (i + 1)) :
    (D.slopeRead ax hi *ᵥ x) b =
      orthoLift (D.product ax hi) x ⟨k + n - (i + 1) + b, by omega⟩ := by
  rw [BirthPoint.slopeRead, ← mulVec_mulVec, timedSelection_mulVec]
  rfl

/-- The lift along a slope of a vector of the plane is a velocity over it. -/
theorem slopeLift_mulVec (a₀ : ℝ) (u : Fin (k + n) → ℝ) :
    slopeLift ax a₀ *ᵥ u = horizontalIncl k n u + (a₀ * u ax) • lastUnit k n := by
  funext r
  induction r using Fin.lastCases with
  | last =>
    simp [slopeLift, mulVec, dotProduct, horizontalIncl, lastUnit, ite_mul]
  | cast r =>
    simp [slopeLift, mulVec, dotProduct, horizontalIncl, lastUnit, Fin.castSucc_ne_last]

variable {D ax hi}

/-- The plane map fixes the plane. -/
theorem planeMap_mulVec_of_plane {u : Fin (k + n) → ℝ} (hu : D.plane *ᵥ u = u) :
    D.planeMap hi *ᵥ u = u := by
  rw [BirthPoint.planeMap, obliquePlane, add_mulVec, hu, ← mulVec_mulVec, sub_mulVec, one_mulVec,
    hu, sub_self, mulVec_zero, add_zero]

/-- **The product of the mark reads the velocities over the plane by the coordinates.** -/
theorem weightedDot_slopeVelocity (hpos : (D.product ax hi).PosDef) {u u' : Fin (k + n) → ℝ}
    (hu : D.planeMap hi *ᵥ u = u) (hu' : D.planeMap hi *ᵥ u' = u') :
    weightedDot D.mark.2.1 (horizontalIncl k n u + (D.slope * u ax) • lastUnit k n)
        (horizontalIncl k n u' + (D.slope * u' ax) • lastUnit k n) =
      orthoRead (D.product ax hi) u ⬝ᵥ orthoRead (D.product ax hi) u' := by
  rw [orthoRead_dotProduct hpos, ← slopeLift_mulVec, ← slopeLift_mulVec, weightedDot,
    BirthPoint.product, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, hu', sub_self, mulVec_zero,
    dotProduct_zero, add_zero, dotProduct_mulVec u, vecMul_transpose, ← mulVec_mulVec, hu]

/-- **Its covectors read them by the covectors in the coordinates.** -/
theorem covectorRead_dotProduct (hpos : (D.product ax hi).PosDef) (a : Fin (n + 1))
    {u : Fin (k + n) → ℝ} (hu : D.planeMap hi *ᵥ u = u) :
    D.covectorRead ax hi a ⬝ᵥ orthoRead (D.product ax hi) u =
      D.mark.1 a ⬝ᵥ (horizontalIncl k n u + (D.slope * u ax) • lastUnit k n) := by
  rw [BirthPoint.covectorRead, mulVec_transpose, ← dotProduct_mulVec, ← mulVec_mulVec,
    show orthoBasis (D.product ax hi) *ᵥ orthoRead (D.product ax hi) u = u from
      orthoLift_orthoRead hpos u, ← mulVec_mulVec, hu, slopeLift_mulVec]

/-- **The form in the coordinates takes the values of the form** on the vectors of the plane. -/
theorem dotProduct_formRead_of_plane (hpos : (D.product ax hi).PosDef) {u : Fin (k + n) → ℝ}
    (hu : D.plane *ᵥ u = u) :
    orthoRead (D.product ax hi) u ⬝ᵥ D.formRead ax hi *ᵥ orthoRead (D.product ax hi) u =
      u ⬝ᵥ D.form *ᵥ u := by
  rw [BirthPoint.formRead, dotProduct_restrict, show orthoBasis (D.product ax hi) *ᵥ
      orthoRead (D.product ax hi) u = u from orthoLift_orthoRead hpos u,
    add_mulVec, dotProduct_add, dotProduct_restrict, planeMap_mulVec_of_plane hu,
    ← mulVec_mulVec, sub_mulVec, one_mulVec, planeMap_mulVec_of_plane hu, sub_self, mulVec_zero,
    dotProduct_zero, add_zero]

end TangleGeneral.Higher
