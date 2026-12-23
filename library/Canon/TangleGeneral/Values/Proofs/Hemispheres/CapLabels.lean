import Canon.TangleGeneral.Values.Proofs.Hemispheres.Labels
import Canon.TangleGeneral.Slices.Proofs.LabelPaths
import Canon.TangleGeneral.Slices.Proofs.LastShrink
import Canon.TangleGeneral.Slices.Proofs.Setting

/-!
# Labels of the boundary of a cap

At an extremum of the last time a framed tangle carries a path of planes from the first axes of
space with the last basis vector to the base plane.  Just above a minimum the outward normal of a
point of the boundary sphere turns from the radius down to minus the last basis vector.  So the
point carries as label of the slices its normal plane and, in the larger space, this turn followed
by the path at the minimum; this is continuous in the path and the point.  At a maximum the label
is that of the opposite point.

## Main definitions

* `TangleGeneral.Values.ExtremalPath c m`: the framings at an extremum.
* `TangleGeneral.Values.capLabel c m`: the labels of the boundary sphere at an extremal framing.

## Main results

* `TangleGeneral.Values.slicedPlane_capLabel`: the labels lie over the normal planes.
-/

open CategoryTheory Metric Module unitInterval HigherTangle
open TangleGeneral.Slices

noncomputable section

namespace TangleGeneral.Values

variable (c m : ℕ)

/-- The Euclidean space of the caps. -/
abbrev CapSpace : Type :=
  EuclideanSpace ℝ (Fin 0 ⊕ Fin (((c + 1) + m) + 1))

/-- The first axes of space, among the vectors of the space of the caps. -/
def capAxes : Submodule ℝ (CapSpace c m) :=
  (firstAxes c m).map (inclTime 0 ((c + 1) + m)).toLinearMap

/-- There are `c` of them. -/
theorem finrank_capAxes : finrank ℝ (capAxes c m) + 1 = 0 + (c + 1) := by
  rw [capAxes, ← (Submodule.equivMapOfInjective _
    (inclTime 0 ((c + 1) + m)).injective (firstAxes c m)).finrank_eq]
  exact finrank_firstAxes c m

/-- The last basis vector is orthogonal to them. -/
theorem lastVec_mem : Slices.lastVec 0 ((c + 1) + m) ∈ (capAxes c m)ᗮ := by
  rintro _ ⟨w, -, rfl⟩
  rw [real_inner_comm]
  exact (Set.ext_iff.1 (range_inclTime 0 _) _).1 ⟨w, rfl⟩

/-- The vectors turning a radius down to minus the last basis vector. -/
def turnVector : C(RadiusSphere m × I, {v : CapSpace c m // v ∈ (capAxes c m)ᗮ ∧ v ≠ 0}) where
  toFun q := ⟨(1 - (q.2 : ℝ)) • inclTime 0 ((c + 1) + m) (radiusEmbed c m q.1.1) -
      (q.2 : ℝ) • Slices.lastVec 0 ((c + 1) + m), by
    refine ⟨sub_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ (lastVec_mem c m)),
      fun h => ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ((inclTime 0 _).inner_map_map _ _).trans ((radiusEmbed_mem c m q.1).1 w hw)
    · have hi : inner ℝ (Slices.lastVec 0 ((c + 1) + m))
          (inclTime 0 ((c + 1) + m) (radiusEmbed c m q.1.1)) = 0 :=
        (Set.ext_iff.1 (range_inclTime 0 _) _).1 ⟨_, rfl⟩
      have ht := congrArg (inner ℝ (Slices.lastVec 0 ((c + 1) + m))) h
      rw [inner_sub_right, inner_smul_right, inner_smul_right, hi, real_inner_self_eq_norm_sq,
        Slices.norm_lastVec, inner_zero_right] at ht
      simp only [mul_zero, zero_sub, one_pow, mul_one, neg_eq_zero] at ht
      rw [ht, sub_zero, one_smul, zero_smul, sub_zero] at h
      exact (radiusEmbed_mem c m q.1).2 ((inclTime 0 _).injective (h.trans (map_zero _).symm))⟩
  continuous_toFun := by fun_prop

/-- The turn of the radius down to minus the last basis vector, as planes. -/
def capTurn : C(RadiusSphere m × I, RealGrassmannian (0 + (c + 1)) (CapSpace c m)) where
  toFun q := addLinePlane (finrank_capAxes c m) (turnVector c m q)
  continuous_toFun := (continuous_addLinePlane _).comp (turnVector c m).continuous

/-- **The normal plane at an extremum of the last time**: the first axes and the last vector. -/
def extremalPlane : RealGrassmannian (0 + (c + 1)) (CapSpace c m) :=
  addLinePlane (finrank_capAxes c m) ⟨Slices.lastVec 0 ((c + 1) + m), lastVec_mem c m,
    fun h => by simpa [h] using Slices.norm_lastVec 0 ((c + 1) + m)⟩

/-- The turn starts at the normal plane of the sphere. -/
theorem capTurn_zero (p : RadiusSphere m) :
    capTurn c m (p, 0) = includePlane (inclTime 0 ((c + 1) + m)) (spherePlane c m p) := by
  refine Subtype.ext (ContinuousLinearMap.IsStarProjection.ext (capTurn c m (p, 0)).2.1
    (includePlane _ (spherePlane c m p)).2.1 ?_)
  refine (toSubmodule_addLinePlane (finrank_capAxes c m) _).trans (Eq.symm ?_)
  refine (StarProjection.range_map _ _).trans ?_
  rw [show (spherePlane c m p).1.range = _ from toSubmodule_spherePlane c m p, Submodule.map_sup,
    Submodule.map_span, Set.image_singleton]
  refine congrArg₂ _ rfl (congrArg (fun v => ℝ ∙ v) (?_ : _ = (turnVector c m (p, 0)).1))
  change _ = (1 - ((0 : I) : ℝ)) • _ - ((0 : I) : ℝ) • _
  simp

/-- It ends at the plane of an extremum. -/
theorem capTurn_one (p : RadiusSphere m) : capTurn c m (p, 1) = extremalPlane c m := by
  refine Subtype.ext (ContinuousLinearMap.IsStarProjection.ext (capTurn c m (p, 1)).2.1
    (extremalPlane c m).2.1 ?_)
  refine (toSubmodule_addLinePlane (finrank_capAxes c m) _).trans
    (Eq.trans ?_ (toSubmodule_addLinePlane (finrank_capAxes c m) _).symm)
  refine congrArg₂ _ rfl (Eq.trans (congrArg (fun v => ℝ ∙ v) (?_ : (turnVector c m (p, 1)).1 = _))
    (Submodule.span_singleton_smul_eq (IsUnit.mk0 (-1 : ℝ) (by norm_num))
      (Slices.lastVec 0 ((c + 1) + m))))
  simp [turnVector]

/-- **The framings at an extremum**: the paths from its normal plane to the base plane. -/
abbrev ExtremalPath : Type :=
  {γ : C(I, RealGrassmannian (0 + (c + 1)) (CapSpace c m)) //
    γ 0 = extremalPlane c m ∧ γ 1 = basePoint 0 (c + 1) (m + 1)}

/-- An extremal framing, as a function of the point of the sphere. -/
def extremalTrack : C((ExtremalPath c m × RadiusSphere m) × I,
    RealGrassmannian (0 + (c + 1)) (CapSpace c m)) where
  toFun w := w.1.1.1 w.2
  continuous_toFun := (continuous_subtype_val.comp
    (continuous_fst.comp continuous_fst)).eval continuous_snd

/-- The turn, as a function of the extremal framing too. -/
def turnTrack : C((ExtremalPath c m × RadiusSphere m) × I,
    RealGrassmannian (0 + (c + 1)) (CapSpace c m)) :=
  (capTurn c m).comp (ContinuousMap.snd.prodMap (ContinuousMap.id I))

/-- The turn ends where the framing starts. -/
theorem turnTrack_one (z : ExtremalPath c m × RadiusSphere m) :
    turnTrack c m (z, 1) = extremalTrack c m (z, 0) :=
  (capTurn_one c m z.2).trans z.1.2.1.symm

/-- **The labels of the boundary sphere at an extremal framing**: the normal plane, the turn of the
radius and the framing. -/
def capLabel : C(ExtremalPath c m × RadiusSphere m, SlicedLabel 0 (c + 1) m) where
  toFun z := ⟨(spherePlane c m z.2,
    (prependTrack (extremalTrack c m) (turnTrack c m) (turnTrack_one c m)).curry (1, z)),
    (prependTrack_start (turnTrack_one c m) 1 z).trans (by
      rw [symm_one]
      exact capTurn_zero c m z.2),
    (prependTrack_end (turnTrack_one c m) 1 z).trans z.1.2.2⟩
  continuous_toFun := continuous_induced_rng.2
    (((spherePlane c m).continuous.comp continuous_snd).prodMk
      ((prependTrack (extremalTrack c m) (turnTrack c m) (turnTrack_one c m)).curry.continuous.comp
        (Continuous.prodMk_right 1)))

/-- **They lie over the normal planes.** -/
@[simp]
theorem slicedPlane_capLabel (z : ExtremalPath c m × RadiusSphere m) :
    labelPlane 0 (c + 1) m (capLabel c m z) = spherePlane c m z.2 :=
  rfl

end TangleGeneral.Values
