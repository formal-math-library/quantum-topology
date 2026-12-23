import Canon.TangleGeneral.Higher.Proofs.Cap.BandLabel
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Labels

/-!
# The boundary spheres at round frames

Where the plane of a path of frames starts at the coordinates of the round sphere and its frame is
orthonormal, the sphere at height two of the bowl is a round sphere, and the planes along it are
the normal planes of the round sphere at the points of the same direction.

## Main definitions

* `TangleGeneral.Values.IsRoundStart f e`: the start of the frames is the isometry `e` into the
  coordinates of the sphere.
* `TangleGeneral.Values.roundMap e`: the parameters of the sphere carried by `e`.

## Main results

* `TangleGeneral.Values.spherePlane_roundMap`: the planes agree.
-/

open Metric Module ContinuousLinearMap HigherBord HigherTangle
open TangleGeneral.Higher
open TangleGeneral.Slices (inclTime range_inclTime norm_lastVec levelPlane
  orthogonal_levelPlane)
open scoped RealInnerProductSpace

noncomputable section

namespace TangleGeneral.Values

variable {c m : ℕ} (f : CapFrames (c + 1) m)
  (e : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))

/-- **A round start**: the frame at the start is an isometry into the coordinates of the sphere. -/
def IsRoundStart : Prop :=
  ∀ τ : Fin (m + 1) → ℝ,
    euclidVectorL (c + 1 + m) (startDir f τ) = radiusEmbed c m (e (WithLp.toLp 2 τ))

/-- The parameters of the boundary sphere carried to directions. -/
def roundMap (e : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    C(CapSphere m, RadiusSphere m) :=
  ⟨fun w => ⟨e w.1, mem_sphere_zero_iff_norm.2
      ((e.norm_map w.1).trans (norm_eq_of_mem_sphere w))⟩,
    (e.continuous.comp continuous_subtype_val).subtype_mk _⟩

variable {f e}

/-- Squared lengths along a round start are those of the coordinates. -/
theorem sum_startDir_mul (he : IsRoundStart f e) (τ v : Fin (m + 1) → ℝ) :
    ∑ i, startDir f τ i * startDir f v i = ∑ i, τ i * v i := by
  have h : ⟪euclidVectorL (c + 1 + m) (startDir f τ), euclidVectorL (c + 1 + m) (startDir f v)⟫ =
      ⟪(WithLp.toLp 2 τ : EuclideanSpace ℝ (Fin (m + 1))), WithLp.toLp 2 v⟫ := by
    rw [he, he, LinearIsometry.inner_map_map, LinearIsometryEquiv.inner_map_map]
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
    zero_add, RCLike.inner_apply, RCLike.conj_to_real] at h
  simpa [euclidVectorL, mul_comm] using h

/-- The vectors of the space of the sphere are those without the first coordinates. -/
theorem radiusEmbed_coords (y : SliceSpace c m)
    (hy : ∀ j : Fin (c + 1 + m), (j : ℕ) < c → y (Sum.inr j) = 0) :
    radiusEmbed c m (WithLp.toLp 2 fun i => y (radiusIndex c m i)) = y := by
  ext (i | j)
  · exact i.elim0
  rcases lt_or_ge (j : ℕ) c with h | h
  · rw [radiusEmbed_of_lt c m _ j h, hy j h]
  · have e : radiusIndex c m ⟨j - c, by omega⟩ = Sum.inr j :=
      congrArg Sum.inr (Fin.ext (show c + ((j : ℕ) - c) = j by omega))
    rw [← e, radiusEmbed_radiusIndex]

/-- The tangents of the round sphere at a direction. -/
theorem mem_orthogonal_spherePlane (p : RadiusSphere m) (y : SliceSpace c m) :
    y ∈ (spherePlane c m p).toSubmoduleᗮ ↔
      (∀ j : Fin (c + 1 + m), (j : ℕ) < c → y (Sum.inr j) = 0) ∧
        ⟪radiusEmbed c m p.1, y⟫ = 0 := by
  rw [toSubmodule_spherePlane, ← Submodule.inf_orthogonal, Submodule.mem_inf,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  refine and_congr_left fun _ => ⟨fun h j hj => ?_, fun h w hw => ?_⟩
  · have hw : (EuclideanSpace.single (Sum.inr j) (1 : ℝ) : SliceSpace c m) ∈ firstAxes c m :=
      fun i => by simp [radiusIndex, Fin.ext_iff]; omega
    simpa [EuclideanSpace.inner_single_left] using h _ hw
  · rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with i | j
    · exact i.elim0
    rcases lt_or_ge (j : ℕ) c with hj | hj
    · simp [h j hj]
    · have e : radiusIndex c m ⟨j - c, by omega⟩ = Sum.inr j :=
        congrArg Sum.inr (Fin.ext (show c + ((j : ℕ) - c) = j by omega))
      have := hw ⟨j - c, by omega⟩
      rw [e] at this
      simp [this]

/-- The turned plane at the bottom level: the start, with the slope of the bowl in the last
direction. -/
theorem euclidVectorL_levelTurn_zero (τ v : Fin (m + 1) → ℝ) :
    euclidVectorL _ (levelTurn f τ 0 v) =
      inclTime 0 (c + 1 + m) (euclidVectorL _ (startDir f v)) +
        (8 * ∑ i, startDir f τ i * startDir f v i) • Slices.lastVec 0 (c + 1 + m) := by
  have h0 : f.1 0 v = horizontalIncl (c + 1) m (startDir f v) :=
    (DFunLike.congr_fun (horizontalIncl_comp_startDir f) v).symm
  have h1 : horizontal (c + 1) m (f.1 0 v) = startDir f v := rfl
  have h2 : levelTurn f τ 0 v = horizontalIncl (c + 1) m (startDir f v) +
      (8 * ∑ i, startDir f τ i * startDir f v i) • lastUnit (c + 1) m := by
    change f.1 0 v + ((1 - ((0 : unitInterval) : ℝ)) •
      bowlSlope (startDir f) τ (leftInverse (startDir f) (horizontal (c + 1) m (f.1 0 v)))) •
        lastUnit (c + 1) m = _
    rw [h1, leftInverse_apply (injective_startDir f), bowlSlope_apply, h0]
    simp
  rw [h2]
  ext (i | i)
  · exact i.elim0
  induction i using Fin.lastCases with
  | last => simp [euclidVectorL, horizontalIncl, lastUnit, inclTime, Slices.lastVec]
  | cast i => simp [euclidVectorL, horizontalIncl, lastUnit, inclTime, Slices.lastVec]

/-- Inner products with the direction of a parameter, carried by the isometry. -/
theorem inner_radiusEmbed_roundMap (w : CapSphere m) (v : Fin (m + 1) → ℝ) :
    ⟪radiusEmbed c m (roundMap e w).1, radiusEmbed c m (e (WithLp.toLp 2 v))⟫ =
      ∑ i, sphereCoords w i * v i := by
  change ⟪radiusEmbed c m (e w.1), _⟫ = _
  rw [LinearIsometry.inner_map_map, LinearIsometryEquiv.inner_map_map, PiLp.inner_apply]
  simp [sphereCoords, mul_comm]

/-- **The planes along the boundary sphere at a round start are those of the round sphere.** -/
theorem spherePlane_roundMap (he : IsRoundStart f e) (w : CapSphere m) :
    spherePlane c m (roundMap e w) = capBandPlanes (f, w) := by
  suffices h : (spherePlane c m (roundMap e w)).toSubmodule =
      (capBandPlanes (f, w)).toSubmodule from
    Subtype.ext (IsStarProjection.ext (spherePlane c m (roundMap e w)).2.1
      (capBandPlanes (f, w)).2.1 h)
  rw [← Submodule.orthogonal_orthogonal (spherePlane c m (roundMap e w)).toSubmodule,
    ← Submodule.orthogonal_orthogonal (capBandPlanes (f, w)).toSubmodule]
  refine congrArg Submodule.orthogonal ?_
  show _ = (levelPlane (range_inclTime 0 (c + 1 + m)) (norm_lastVec 0 (c + 1 + m))
    ⟨Higher.levelPlanes (k := c + 1) (n := m) ((f, w), 0),
      levelPlanes_zero_apply_ne (k := c + 1) (n := m) (f, w)⟩).toSubmoduleᗮ
  rw [orthogonal_levelPlane]
  change _ = Submodule.comap _
    (normalPlaneOf (injective_levelTurn f (levelPoint (f, w)) 0)).toSubmoduleᗮ
  rw [toSubmodule_normalPlaneOf, Submodule.orthogonal_orthogonal]
  ext y
  rw [mem_orthogonal_spherePlane, Submodule.mem_comap]
  set τ := levelPoint (f, w) with hτ
  have hτw : τ = (Real.sqrt (2 * startSq (f, w)))⁻¹ • sphereCoords w := rfl
  have hr : (Real.sqrt (2 * startSq (f, w)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (mul_pos two_pos (startSq_pos (f, w)))).ne'
  constructor
  · rintro ⟨hy, hw⟩
    let z : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun i => y (radiusIndex c m i)
    have hz : radiusEmbed c m (e (WithLp.toLp 2 (e.symm z).ofLp)) = y := by
      rw [WithLp.toLp_ofLp, e.apply_symm_apply, radiusEmbed_coords y hy]
    refine ⟨(e.symm z).ofLp, ?_⟩
    have h0 : ∑ i, startDir f τ i * startDir f (e.symm z).ofLp i = 0 := by
      rw [sum_startDir_mul he, hτw]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [← inner_radiusEmbed_roundMap (e := e), hz, hw, mul_zero]
    refine (euclidVectorL_levelTurn_zero _ _).trans ?_
    rw [h0, mul_zero, zero_smul, add_zero, he, hz]
    rfl
  · rintro ⟨v, hv⟩
    replace hv : euclidVectorL _ (levelTurn f τ 0 v) = inclTime 0 (c + 1 + m) y := hv
    rw [euclidVectorL_levelTurn_zero] at hv
    have hlast := congrArg (fun u => u (Sum.inr (Fin.last (c + 1 + m)))) hv
    have hy : y = radiusEmbed c m (e (WithLp.toLp 2 v)) := by
      rw [← he]
      ext (i | i)
      · exact i.elim0
      have := congrArg (fun u => u (Sum.inr i.castSucc)) hv
      simpa [inclTime, Slices.lastVec, eq_comm, Fin.castSucc_ne_last] using this
    refine ⟨fun j hj => by rw [hy, radiusEmbed_of_lt c m _ j hj], ?_⟩
    rw [hy, inner_radiusEmbed_roundMap]
    simp [inclTime, Slices.lastVec] at hlast
    rw [sum_startDir_mul he, hτw] at hlast
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hlast
    exact (mul_eq_zero.1 hlast).resolve_left hr

end TangleGeneral.Values
