/-
The points of an ideal tetrahedron as a smooth map of the barycentric coordinates.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.SignedStraightVolume
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The map of an ideal tetrahedron

Four vectors of `ℂ²` send weights to the point of the weighted sum of their null forms.  In the
coordinates `(z, t)` this map is smooth where the sum is positive definite, an open set of
weights that contains the simplex without its vertices.  The sign of the determinant of the four
forms gives the sign with which the ordered tetrahedron is counted.

## Main definitions

* `VolumeConjecture.Expansion.cellCoords v`: the map in the coordinates `(z, t)`.
* `VolumeConjecture.Expansion.cellDet v`, `VolumeConjecture.Expansion.cellSign v`

## Main results

* `VolumeConjecture.Expansion.cellCoords_eq_coords`
* `VolumeConjecture.Expansion.contDiffOn_cellCoords`
-/

noncomputable section

open Matrix Set
open scoped ContDiff ComplexConjugate

namespace VolumeConjecture.Expansion

open Canon.IdealTetrahedron
open Canon.UpperHalfSpace3 (formCoords)

/-- The point of the weighted sum of the null forms of four vectors, in the coordinates
`(z, t)`. -/
def cellCoords (v : Fin 4 → Fin 2 → ℂ) (u : Fin 4 → ℝ) : ℂ × ℝ :=
  (nullSum v u 0 1 / (nullSum v u 1 1).re, √(nullSum v u).det.re / (nullSum v u 1 1).re)

/-- The weights for which the sum of the null forms is positive definite. -/
def cellDomain (v : Fin 4 → Fin 2 → ℂ) : Set (Fin 4 → ℝ) :=
  {u | 0 < (nullSum v u 1 1).re ∧ 0 < (nullSum v u).det.re}

/-- The determinant of the four null forms in the coordinates `h₀₀, h₁₁, Re h₀₁, Im h₀₁`. -/
def cellDet (v : Fin 4 → Fin 2 → ℂ) : ℝ :=
  (Matrix.of fun k => formCoords (nullForm (v k))).det

/-- The sign of the ordered tetrahedron: `-1` when the determinant of its null forms is positive,
`1` when not. -/
def cellSign (v : Fin 4 → Fin 2 → ℂ) : ℤ :=
  if 0 < cellDet v then -1 else 1

/-- The sum of the null forms is a smooth function of the weights, entry by entry. -/
theorem contDiff_nullSum_apply (v : Fin 4 → Fin 2 → ℂ) (a b : Fin 2) :
    ContDiff ℝ ∞ fun u => nullSum v u a b := by
  simp only [nullSum_apply]
  exact ContDiff.sum fun k _ =>
    (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ k)).mul contDiff_const

/-- The determinant of the sum of the null forms is smooth. -/
theorem contDiff_det_nullSum (v : Fin 4 → Fin 2 → ℂ) :
    ContDiff ℝ ∞ fun u => (nullSum v u).det.re := by
  simp only [det_fin_two]
  exact Complex.reCLM.contDiff.comp (((contDiff_nullSum_apply v 0 0).mul
    (contDiff_nullSum_apply v 1 1)).sub ((contDiff_nullSum_apply v 0 1).mul
    (contDiff_nullSum_apply v 1 0)))

/-- The domain is open. -/
theorem isOpen_cellDomain (v : Fin 4 → Fin 2 → ℂ) : IsOpen (cellDomain v) :=
  (isOpen_lt continuous_const
      (Complex.continuous_re.comp (contDiff_nullSum_apply v 1 1).continuous)).inter
    (isOpen_lt continuous_const (contDiff_det_nullSum v).continuous)

/-- The simplex without its vertices lies in the domain. -/
theorem weightSimplex_subset_cellDomain {v : Fin 4 → Fin 2 → ℂ} (hv : IsIndependent v) :
    weightSimplex ⊆ cellDomain v :=
  fun _ hu => nullSum_pos_of_mem hv hu

/-- On the domain the map gives the coordinates of the point of the form. -/
theorem cellCoords_eq_coords {v : Fin 4 → Fin 2 → ℂ} {u : Fin 4 → ℝ} (hu : u ∈ cellDomain v) :
    cellCoords v u = ((cellPoint v u).base, (cellPoint v u).height) := by
  rw [cellPoint, formPoint_base hu.1 hu.2, formPoint_height hu.1 hu.2]
  rfl

/-- **The map is smooth on the domain.** -/
theorem contDiffOn_cellCoords (v : Fin 4 → Fin 2 → ℂ) :
    ContDiffOn ℝ ∞ (cellCoords v) (cellDomain v) := fun u hu => by
  have h1 : ContDiffAt ℝ ∞ (fun u => (nullSum v u 1 1).re) u :=
    (Complex.reCLM.contDiff.comp (contDiff_nullSum_apply v 1 1)).contDiffAt
  refine (ContDiffAt.prodMk ?_ ?_).contDiffWithinAt
  · exact (contDiff_nullSum_apply v 0 1).contDiffAt.mul
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp u h1).inv
        (Complex.ofReal_ne_zero.2 hu.1.ne'))
  · exact ((contDiff_det_nullSum v).contDiffAt.sqrt hu.2.ne').div h1 hu.1.ne'

end VolumeConjecture.Expansion

end
