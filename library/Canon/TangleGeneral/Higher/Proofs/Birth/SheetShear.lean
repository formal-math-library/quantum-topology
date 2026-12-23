import Canon.TangleGeneral.Higher.Proofs.Birth.Data
import Canon.TangleGeneral.Higher.Proofs.Cap.Turns
import Canon.TangleGeneral.Higher.Proofs.ShearLabel

/-!
# Shears between sheets of births

The normal plane of a sheet is orthogonal to the range of its differential, whose horizontal part
is injective.  Two such planes are shearable along the vertical, with the last horizontal
coordinate as the direction left free, as soon as both differentials move this coordinate and the
tangent vectors which do not move it lie over one another horizontally.  So the labels of births
follow straight lines and changes of height which keep the horizontal planes across the axis.

## Main results

* `TangleGeneral.Higher.isShearable_of_velocity`: planes orthogonal to two frames are shearable.
-/

open Function HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (pathStart baseMap points)
open scoped InnerProductSpace

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- The unit vector of a horizontal coordinate. -/
def horizontalVector (r : Fin (k + n)) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) :=
  EuclideanSpace.single (Sum.inr r.castSucc) 1

/-- It reads that coordinate. -/
theorem inner_horizontalVector (r : Fin (k + n))
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) :
    ⟪horizontalVector r, v⟫_ℝ = v (Sum.inr r.castSucc) := by
  simp [horizontalVector, EuclideanSpace.inner_single_left]

/-- It is orthogonal to the vertical. -/
theorem inner_verticalVector_horizontalVector (r : Fin (k + n)) :
    ⟪verticalVector k n, horizontalVector r⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_horizontalVector]
  simp [verticalVector, lastUnit, Fin.castSucc_ne_last]

section Planes

variable {P Q : Plane k (n + 1)} {A A' : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}

/-- The vertical is not tangent to a horizontally immersed sheet. -/
theorem apply_verticalVector_ne_zero
    (hP : P.toSubmoduleᗮ = LinearMap.range ((euclidVectorL (k + (n + 1))).comp A).toLinearMap)
    (hA : Injective ((horizontal k n).comp A)) : P.1 (verticalVector k n) ≠ 0 := by
  intro h
  have hm := (mem_orthogonal_toSubmodule_iff P).2 h
  rw [hP] at hm
  obtain ⟨v, hv⟩ := hm
  have hv' : A v = lastUnit k n := euclidVectorL_injective _ hv
  obtain rfl : v = 0 := hA (by
    rw [ContinuousLinearMap.comp_apply, hv', map_zero]
    funext i
    simp [horizontal, lastUnit, Fin.castSucc_ne_last])
  simpa [lastUnit] using congrFun hv' (Fin.last (k + n))

/-- A coordinate which the sheet moves is not normal to it. -/
theorem apply_horizontalVector_ne
    (hP : P.toSubmoduleᗮ = LinearMap.range ((euclidVectorL (k + (n + 1))).comp A).toLinearMap)
    {r : Fin (k + n)} {v : Fin (n + 1) → ℝ} (hr : A v r.castSucc ≠ 0) :
    P.1 (horizontalVector r) ≠ horizontalVector r := by
  intro h
  have hm : horizontalVector r ∈ P.toSubmodule := by
    rw [RealGrassmannian.toSubmodule]
    exact ⟨_, h⟩
  have ht : euclidVectorL (k + (n + 1)) (A v) ∈ P.toSubmoduleᗮ := hP ▸ ⟨v, rfl⟩
  exact hr (by simpa [inner_horizontalVector] using (Submodule.mem_orthogonal _ _).1 ht _ hm)

/-- **Planes orthogonal to two horizontally immersed frames are shearable** when both move the
coordinate left free and the vectors which do not move it lie over one another horizontally. -/
theorem isShearable_of_velocity
    (hP : P.toSubmoduleᗮ = LinearMap.range ((euclidVectorL (k + (n + 1))).comp A).toLinearMap)
    (hQ : Q.toSubmoduleᗮ = LinearMap.range ((euclidVectorL (k + (n + 1))).comp A').toLinearMap)
    (hA : Injective ((horizontal k n).comp A)) (hA' : Injective ((horizontal k n).comp A'))
    {r : Fin (k + n)} (hr : ∃ v, A v r.castSucc ≠ 0) (hr' : ∃ v, A' v r.castSucc ≠ 0)
    (hover : ∀ v, A v r.castSucc = 0 → ∃ v', horizontal k n (A' v') = horizontal k n (A v)) :
    IsShearable (verticalVector k n) (horizontalVector r) P Q where
  apply_source := apply_verticalVector_ne_zero hP hA
  apply_target := apply_verticalVector_ne_zero hQ hA'
  axis_source := let ⟨_, h⟩ := hr; apply_horizontalVector_ne hP h
  axis_target := let ⟨_, h⟩ := hr'; apply_horizontalVector_ne hQ h
  over t ht hft := by
    have hm := (mem_orthogonal_toSubmodule_iff P).2 ht
    rw [hP] at hm
    obtain ⟨v, rfl⟩ := hm
    obtain ⟨v', hv'⟩ := hover v (by simpa [inner_horizontalVector] using hft)
    refine ⟨euclidVectorL (k + (n + 1)) (A' v'),
      (mem_orthogonal_toSubmodule_iff Q).1 (hQ ▸ ⟨v', rfl⟩), ?_⟩
    ext (i | i)
    · exact i.elim0
    · simp only [real_inner_comm _ (verticalVector k n), inner_verticalVector]
      induction i using Fin.lastCases with
      | last => simp [verticalVector, lastUnit]
      | cast i =>
        simpa [verticalVector, lastUnit, Fin.castSucc_ne_last, horizontal] using congrFun hv' i

end Planes

end TangleGeneral.Higher
