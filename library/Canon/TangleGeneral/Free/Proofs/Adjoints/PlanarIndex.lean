import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarTurn
import Canon.TangleGeneral.Free.Proofs.Adjoints.ChangeMember

/-!
# The directions of planar grids as those of tangles

Planar grids live in `r + 2 + j` directions and tangles of codimension `k` in `k + n` of them.
When these numbers agree the directions, times and indices of the one are read as those of the
other.

## Main definitions

* `TangleGeneral.Free.planarTimes`, `TangleGeneral.Free.tangleTimes`: times read across.
* `TangleGeneral.Free.planarIndex`: indices read across.
-/

open CategoryTheory Set Canon.Bordism

noncomputable section

namespace TangleGeneral.Free

variable {j r N : ℕ}

/-- Times of tangles read as times of planar grids. -/
def planarTimes (h : r + 2 + j = N) : (Fin N → ℝ) →L[ℝ] (Fin (r + 2 + j) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.cast h i)

/-- Times of planar grids read as times of tangles. -/
def tangleTimes (h : r + 2 + j = N) : (Fin (r + 2 + j) → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.cast h.symm i)

/-- Indices of tangles read as indices of planar grids. -/
def planarIndex (h : r + 2 + j = N) :
    (Fin N → SimplexCategory) ⥤ (Fin (r + 2 + j) → SimplexCategory) where
  obj K i := K (Fin.cast h i)
  map u i := u (Fin.cast h i)

end TangleGeneral.Free
