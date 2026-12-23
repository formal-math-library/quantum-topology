import Canon.TangleGeneral.Values.Proofs.Hemispheres.CapLabels

/-!
# The equator of the boundary sphere in one dimension more

The boundary sphere lies as the equator in the sphere of one dimension more.  There the normal
planes at points of an arc towards a pole are the planes of the turn of the radius down to the
last basis vector.

## Main definitions

* `TangleGeneral.Values.equatorVector`, `equatorPoint`: the equator.

## Main results

* `TangleGeneral.Values.spherePlane_eq_capTurn`: the planes along the arcs are those of the turn.
-/

open CategoryTheory Metric Module unitInterval HigherTangle
open TangleGeneral.Slices

noncomputable section

namespace TangleGeneral.Values

variable (c m : ℕ)

/-- The equator among the vectors of one dimension more. -/
def equatorVector : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i.castSucc (1 : ℝ))

/-- Its coordinates before the last. -/
theorem equatorVector_castSucc (w : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    equatorVector m w i.castSucc = w i := by
  simp [equatorVector, Finset.sum_apply, WithLp.ofLp_sum, Pi.single_apply]

/-- Its last coordinate vanishes. -/
theorem equatorVector_last (w : EuclideanSpace ℝ (Fin (m + 1))) :
    equatorVector m w (Fin.last (m + 1)) = 0 := by
  simp [equatorVector, Finset.sum_apply, WithLp.ofLp_sum]

/-- A point of the smaller sphere lies on the larger one. -/
theorem norm_equatorVector (w : EuclideanSpace ℝ (Fin (m + 1))) : ‖equatorVector m w‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp [equatorVector_castSucc, equatorVector_last]

/-- **The equator** of the sphere of one dimension more. -/
def equatorPoint : C(RadiusSphere m, RadiusSphere (m + 1)) where
  toFun p := ⟨equatorVector m p.1, mem_sphere_zero_iff_norm.2
    ((norm_equatorVector m p.1).trans (norm_eq_of_mem_sphere p))⟩
  continuous_toFun := ((equatorVector m).continuous.comp continuous_subtype_val).subtype_mk _

/-- The equator in the space of the caps. -/
theorem radiusEmbed_equatorVector (w : EuclideanSpace ℝ (Fin (m + 1))) :
    radiusEmbed c (m + 1) (equatorVector m w) =
      inclTime 0 ((c + 1) + m) (radiusEmbed c m w) := by
  ext (i | j)
  · exact i.elim0
  refine Fin.lastCases (n := (c + 1) + m) ?_ (fun j => ?_) j
  · have e : Sum.inr (Fin.last ((c + 1) + m)) = radiusIndex c (m + 1) (Fin.last (m + 1)) :=
      congrArg Sum.inr (Fin.ext (by simp; omega))
    refine (congrArg (radiusEmbed c (m + 1) (equatorVector m w)) e).trans ?_
    rw [radiusEmbed_radiusIndex, equatorVector_last]
    simp [inclTime]
  · have e : inclTime 0 ((c + 1) + m) (radiusEmbed c m w) (Sum.inr j.castSucc) =
        radiusEmbed c m w (Sum.inr j) := by simp [inclTime]
    rw [e]
    rcases lt_or_ge (j : ℕ) c with h | h
    · exact (radiusEmbed_of_lt c (m + 1) _ j.castSucc h).trans (radiusEmbed_of_lt c m w j h).symm
    · have e₁ : Sum.inr j.castSucc =
          radiusIndex c (m + 1) (⟨j - c, by omega⟩ : Fin (m + 1)).castSucc :=
        congrArg Sum.inr (Fin.ext (by simp; omega))
      have e₂ : Sum.inr j = radiusIndex c m ⟨j - c, by omega⟩ :=
        congrArg Sum.inr (Fin.ext (by simp; omega))
      refine (congrArg (radiusEmbed c (m + 1) (equatorVector m w)) e₁).trans ?_
      rw [radiusEmbed_radiusIndex, equatorVector_castSucc, e₂, radiusEmbed_radiusIndex]

/-- The last radius is the last basis vector. -/
theorem radiusEmbed_single_last :
    radiusEmbed c (m + 1) (EuclideanSpace.single (Fin.last (m + 1)) 1) =
      Slices.lastVec 0 ((c + 1) + m) := by
  rw [radiusEmbed_single]
  exact congrArg (fun i => EuclideanSpace.single i (1 : ℝ))
    (congrArg Sum.inr (Fin.ext (by simp; omega)))

/-- The first axes in one dimension more are those of the caps. -/
theorem firstAxes_succ : firstAxes c (m + 1) = capAxes c m := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨w, hw, rfl⟩ i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have e : radiusIndex c (m + 1) (Fin.last (m + 1)) = Sum.inr (Fin.last ((c + 1) + m)) :=
        congrArg Sum.inr (Fin.ext (by simp; omega))
      refine (congrArg (inclTime 0 ((c + 1) + m) w) e).trans ?_
      simp [inclTime]
    · have e : radiusIndex c (m + 1) i.castSucc =
          Sum.inr (⟨c + i, by omega⟩ : Fin ((c + 1) + m)).castSucc :=
        congrArg Sum.inr (Fin.ext (by simp))
      refine (congrArg (inclTime 0 ((c + 1) + m) w) e).trans ?_
      change Fin.snoc (α := fun _ => ℝ) (fun j => w (Sum.inr j)) 0
        (Fin.castSucc (⟨c + i, by omega⟩ : Fin ((c + 1) + m))) = 0
      rw [Fin.snoc_castSucc]
      exact hw i
  · exact Nat.succ_injective ((finrank_capAxes c m).trans (finrank_firstAxes c (m + 1)).symm)

/-- The plane at a point whose radius is a multiple of a turned radius is the plane of the turn. -/
theorem spherePlane_eq_capTurn {x : RadiusSphere (m + 1)} {q : RadiusSphere m} {t : I} {a : ℝ}
    (ha : a ≠ 0) (h : radiusEmbed c (m + 1) x.1 = a • (turnVector c m (q, t)).1) :
    spherePlane c (m + 1) x = capTurn c m (q, t) := by
  refine Subtype.ext (ContinuousLinearMap.IsStarProjection.ext (spherePlane c (m + 1) x).2.1
    (capTurn c m (q, t)).2.1 ?_)
  refine (toSubmodule_spherePlane c (m + 1) x).trans
    (Eq.trans ?_ (toSubmodule_addLinePlane (finrank_capAxes c m) _).symm)
  rw [h, Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha), firstAxes_succ]

end TangleGeneral.Values
