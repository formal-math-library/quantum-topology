import Canon.TangleGeneral.Slices.Proofs.Planes
import Canon.TangleGeneral.Slices.Proofs.Suspension

/-!
# Planes under shrinking the last coordinate

In `ℝ^r × ℝ^(d+1)` a plane that does not contain the last basis vector is moved by shrinking the
last coordinate by a factor in the unit interval to the plane orthogonal to the preimage of its
orthogonal.  This is continuous in the plane and the factor together, down to the factor zero,
where the plane is that of the slice in `ℝ^r × ℝ^d`.

## Main definitions

* `TangleGeneral.Slices.lastVec`: the last basis vector.
* `TangleGeneral.Slices.shrinkPlane`: the plane at a factor.
* `TangleGeneral.Slices.lastSlice`: the plane of the slice.

## Main results

* `TangleGeneral.Slices.mem_orthogonal_shrinkPlane`: the orthogonal is the preimage.
* `TangleGeneral.Slices.shrinkPlane_zero`, `shrinkPlane_one`: the two ends.
-/

open Module ContinuousLinearMap HigherTangle

noncomputable section

namespace TangleGeneral.Slices

/-- The last basis vector of `ℝ^r × ℝ^(d+1)`. -/
def lastVec (r d : ℕ) : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) :=
  EuclideanSpace.single (Sum.inr (Fin.last d)) 1

/-- The last basis vector has length one. -/
theorem norm_lastVec (r d : ℕ) : ‖lastVec r d‖ = 1 := by
  simp [lastVec]

/-- The inner product with the last basis vector is the last coordinate. -/
theorem inner_lastVec {r d : ℕ} (x : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))) :
    inner ℝ (lastVec r d) x = x (Sum.inr (Fin.last d)) := by
  simp [lastVec, EuclideanSpace.inner_single_left]

/-- The vectors with vanishing last time are those orthogonal to the last basis vector. -/
theorem range_inclTime (r d : ℕ) :
    Set.range (inclTime r d) = {x | inner ℝ (lastVec r d) x = 0} := by
  ext x
  rw [Set.mem_ofPred_eq, inner_lastVec]
  constructor
  · rintro ⟨v, rfl⟩
    simp [inclTime]
  · intro hx
    refine ⟨dropTime x, ?_⟩
    ext (i | j)
    · simp [inclTime, dropTime]
    · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [inclTime, dropTime, hx]

variable {c r d : ℕ}

/-- The plane of the slice of a plane that does not contain the last basis vector. -/
def lastSlice : C(RegularPlane c (lastVec r d),
    RealGrassmannian c (EuclideanSpace ℝ (Fin r ⊕ Fin d))) :=
  levelPlane (range_inclTime r d) (norm_lastVec r d)

/-- **The plane of a shrunk tangle**: the plane at a factor of shrinking of the last
coordinate. -/
def shrinkPlane : C(RegularPlane c (lastVec r d) × unitInterval,
    RealGrassmannian c (EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)))) :=
  straightTrack (lastVec r d)

/-- **The orthogonal of the plane of a shrunk tangle is the preimage** of the orthogonal of the
plane under shrinking the last coordinate. -/
theorem mem_orthogonal_shrinkPlane (P : RegularPlane c (lastVec r d)) (ρ : unitInterval)
    (x : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))) :
    x ∈ (shrinkPlane (P, ρ)).toSubmoduleᗮ ↔
      x - ((1 - (ρ : ℝ)) * x (Sum.inr (Fin.last d))) • lastVec r d ∈ P.1.toSubmoduleᗮ := by
  change x ∈ (shrinkPlane (P, ρ)).1.rangeᗮ ↔ _ ∈ P.1.1.rangeᗮ
  rw [mem_orthogonal_range_iff (shrinkPlane (P, ρ)).2.1, mem_orthogonal_range_iff P.1.2.1,
    ← inner_lastVec]
  exact slidePlane_apply_eq_zero_iff (norm_lastVec r d) P ρ.2 x

/-- At the factor one the plane is kept. -/
@[simp]
theorem shrinkPlane_one (P : RegularPlane c (lastVec r d)) : shrinkPlane (P, 1) = P.1 := by
  change slidePlane _ (P, shrinkTime _ (1 : ℝ)) = P.1
  rw [shrinkTime_one, slidePlane_one]

/-- **At the factor zero the plane is that of the slice.** -/
theorem shrinkPlane_zero (P : RegularPlane c (lastVec r d)) :
    shrinkPlane (P, 0) = includePlane (inclTime r d) (lastSlice P) := by
  rw [lastSlice, includePlane_levelPlane]
  change slidePlane _ (P, shrinkTime _ (0 : ℝ)) = _
  rw [shrinkTime_zero]

end TangleGeneral.Slices
