import Canon.TangleGeneral.Assembly.Proofs.BandSlices
import Canon.TangleGeneral.Higher.Proofs.Cap.BandLabel
import Canon.TangleGeneral.Labels.Proofs.PlaneSides.Tracks

/-!
# The discs of caps among paths of planes

A path of cap frames with a point of the closed disc gives a path of planes to the base plane: the
planes orthogonal to the frames sheared by the slope of the bowl at a multiple of the point, chosen
so that the start has height at least one half along the last time, and exactly one half on the
sphere.  The paths of the boundary spheres of caps, whose starts are lower, move among the low
starts to those of the sphere.

## Main definitions

* `TangleGeneral.Higher.capShearPath τ`: the paths of planes sheared at the points `τ`.
* `TangleGeneral.Higher.bandStart`, `discStart`: the spheres and discs among the paths.
* `TangleGeneral.Higher.levelStart`, `levelHomotopy`: the boundary spheres of caps, moved there.
* `TangleGeneral.bandStarts`, `discStarts`: their singular simplices over families of frames.

## Main results

* `TangleGeneral.Higher.height_capShearPath`: the height of the start.
* `TangleGeneral.bandStarts_discStarts`: the band bounds the discs.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral.PlaneSides (height low high band)
open TangleGeneral.Descent (singularSpace)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- A plane takes a vector to the vector of it which differs by a vector orthogonal to it. -/
theorem normalPlaneOf_apply_eq {d m : ℕ} {L : (Fin m → ℝ) →L[ℝ] Fin (d + m) → ℝ}
    (hL : Function.Injective L) {v z : EuclideanSpace ℝ (Fin 0 ⊕ Fin (d + m))}
    (hz : ∀ w, inner ℝ (euclidVectorL (d + m) (L w)) z = 0)
    (hv : ∃ w, euclidVectorL (d + m) (L w) = v - z) : (normalPlaneOf hL).1 v = z := by
  obtain ⟨K, hK, hPK⟩ := isStarProjection_iff_eq_starProjection.1 (normalPlaneOf hL).2.1
  have hs : K = (LinearMap.range ((euclidVectorL (d + m)).comp L).toLinearMap)ᗮ := by
    rw [← toSubmodule_normalPlaneOf hL, RealGrassmannian.toSubmodule, hPK,
      Submodule.range_starProjection]
  rw [hPK]
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [hs, Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    exact hz w
  · rw [hs, Submodule.orthogonal_orthogonal]
    exact hv

/-- The squared length of the image of a point in the starting plane. -/
abbrev dirSq (f : CapFrames k n) (τ : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, startDir f τ i ^ 2

/-- The squared length of the image of a multiple. -/
theorem dirSq_smul (f : CapFrames k n) (a : ℝ) (τ : Fin (n + 1) → ℝ) :
    dirSq f (a • τ) = a ^ 2 * dirSq f τ := by
  simp only [dirSq, map_smul, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

section Shear

variable {W : Type} [TopologicalSpace W] (τ : C(CapFrames k n × W, Fin (n + 1) → ℝ))

/-- The planes orthogonal to the frames sheared at the points `τ`. -/
def shearPlanes : C((CapFrames k n × W) × I, Continuous.Plane k (n + 1)) :=
  ⟨fun q ↦ normalPlaneOf (injective_levelTurn q.1.1 (τ q.1) q.2),
    continuous_normalPlaneOf (continuous_levelTurn.comp
      (((continuous_fst.comp continuous_fst).prodMk (τ.continuous.comp continuous_fst)).prodMk
        continuous_snd))
      fun q ↦ injective_levelTurn q.1.1 (τ q.1) q.2⟩

/-- **The paths of planes sheared at the points `τ`**, to the base plane. -/
def capShearPath : C(CapFrames k n × W, PathsTo (basePoint 0 k (n + 1))) :=
  ⟨fun p ↦ ⟨(shearPlanes τ).curry p,
    normalPlaneOf_lastFrame (injective_levelTurn p.1 (τ p) 1) (by simp [levelTurn, p.1.2.2.2])⟩,
    (shearPlanes τ).curry.continuous.subtype_mk _⟩

/-- **The height of the start of a sheared path.** -/
theorem height_capShearPath (p : CapFrames k n × W) :
    height (Slices.lastVec 0 (k + n)) (capShearPath τ p).start = (1 + 64 * dirSq p.1 (τ p))⁻¹ := by
  let q : ℝ := 64 * dirSq p.1 (τ p)
  have hpos : 0 < 1 + q := by positivity
  let D := startDir p.1
  let L := levelTurn p.1 (τ p) 0
  -- the vertical vector minus a multiple of the sheared image of the point
  let z : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) :=
    Slices.lastVec 0 (k + n) - euclidVectorL (k + (n + 1)) (L ((8 / (1 + q)) • τ p))
  have hlast : ∀ w, L w (Fin.last (k + n)) = 8 * ∑ i, D (τ p) i * D w i := fun w ↦ by
    have e : horizontal k n (p.1.1 0 w) = D w := rfl
    have h₀ : p.1.1 0 w (Fin.last (k + n)) = 0 := p.1.2.2.1 w
    simp [L, levelTurn, e, h₀, leftInverse_apply (injective_startDir p.1), bowlSlope_apply,
      lastUnit, D]
  have hcast : ∀ w i, L w (Fin.castSucc i) = D w i := fun w i ↦ by
    simp [L, levelTurn, D, startDir, horizontal, lastUnit, Fin.castSucc_ne_last]
  have he : ∀ (v : Fin (k + (n + 1)) → ℝ) (i : Fin (k + (n + 1))),
      (euclidVectorL (k + (n + 1)) v).ofLp (Sum.inr i) = v i := fun _ _ ↦ rfl
  have hτ : ∑ i, D (τ p) i * D (τ p) i = dirSq p.1 (τ p) :=
    Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  have hz : ∀ w, inner ℝ (euclidVectorL (k + (n + 1)) (L w)) z = 0 := fun w ↦ by
    have hu : inner ℝ (euclidVectorL (k + (n + 1)) (L w)) (Slices.lastVec 0 (k + n)) =
        L w (Fin.last (k + n)) := by
      rw [real_inner_comm, Slices.inner_lastVec]
      rfl
    have hi : inner ℝ (euclidVectorL (k + (n + 1)) (L w))
        (euclidVectorL (k + (n + 1)) (L ((8 / (1 + q)) • τ p))) =
        8 / (1 + q) *
          (∑ i, D w i * D (τ p) i + L w (Fin.last (k + n)) * (8 * dirSq p.1 (τ p))) := by
      rw [map_smul, map_smul, inner_smul_right, PiLp.inner_apply, Fintype.sum_sum_type,
        Fintype.sum_empty, zero_add]
      congr 1
      refine (Fin.sum_univ_castSucc (n := k + n) _).trans ?_
      simp only [RCLike.inner_apply, conj_trivial, he]
      rw [hlast (τ p), hτ]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (mul_comm _ _)
      rw [hcast, hcast, mul_comm]
    simp only [z, inner_sub_right, hu, hi]
    rw [hlast]
    simp only [mul_comm (D w _), q]
    field_simp
    ring
  have hP := normalPlaneOf_apply_eq (injective_levelTurn p.1 (τ p) 0)
    (v := Slices.lastVec 0 (k + n)) hz
    ⟨(8 / (1 + q)) • τ p, (sub_sub_cancel _ _).symm⟩
  change inner ℝ ((normalPlaneOf (injective_levelTurn p.1 (τ p) 0)).1 (Slices.lastVec 0 (k + n)))
    (Slices.lastVec 0 (k + n)) = (1 + q)⁻¹
  rw [hP, inner_sub_left, real_inner_self_eq_norm_sq, Slices.norm_lastVec,
    real_inner_comm, Slices.inner_lastVec]
  change 1 ^ 2 - L ((8 / (1 + q)) • τ p) (Fin.last (k + n)) = (1 + q)⁻¹
  rw [map_smul, Pi.smul_apply, hlast, hτ, smul_eq_mul]
  simp only [q]
  field_simp
  ring

end Shear

/-- The closed discs which the parameters of boundary spheres bound. -/
abbrev CapDisc (n : ℕ) : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The sphere in the disc. -/
abbrev sphereIncl : C(CapSphere n, CapDisc n) :=
  ⟨Set.inclusion Metric.sphere_subset_closedBall, continuous_inclusion _⟩

/-- The coordinates of a point of the disc. -/
def discCoords : C(CapDisc n, Fin (n + 1) → ℝ) :=
  ⟨fun w i ↦ w.1 i, continuous_pi fun i ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_subtype_val⟩

/-- The squared lengths of images of points of discs, corrected inside the discs. -/
def discScale : C(CapFrames k n × CapDisc n, ℝ) :=
  ⟨fun p ↦ dirSq p.1 (discCoords p.2) + (1 - ‖p.2.1‖ ^ 2),
    (continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp
      ((startDir.continuous.comp continuous_fst).clm_apply
        (discCoords.continuous.comp continuous_snd))).pow 2).add
      (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).norm.pow 2))⟩

/-- They are at least those of the images. -/
theorem dirSq_le_discScale (p : CapFrames k n × CapDisc n) :
    dirSq p.1 (discCoords p.2) ≤ discScale p := by
  have h : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
  exact le_add_of_nonneg_right (by nlinarith [norm_nonneg p.2.1])

/-- They are positive. -/
theorem discScale_pos (p : CapFrames k n × CapDisc n) : 0 < discScale p := by
  have h : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
  rcases h.lt_or_eq with h | h
  · have hd : 0 ≤ dirSq p.1 (discCoords p.2) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change (0 : ℝ) < dirSq p.1 (discCoords p.2) + (1 - ‖p.2.1‖ ^ 2)
    nlinarith [norm_nonneg p.2.1]
  · exact lt_of_lt_of_le (startSq_pos (p.1, ⟨p.2.1, mem_sphere_zero_iff_norm.2 h⟩))
      (dirSq_le_discScale p)

/-- The points at which the frames of discs are sheared. -/
def discPoint : C(CapFrames k n × CapDisc n, Fin (n + 1) → ℝ) :=
  ⟨fun p ↦ (8 * Real.sqrt (discScale p))⁻¹ • discCoords p.2,
    ((continuous_const.mul (Real.continuous_sqrt.comp discScale.continuous)).inv₀ fun p ↦
      (mul_pos (by norm_num : (0 : ℝ) < 8) (Real.sqrt_pos.2 (discScale_pos p))).ne').smul
        (discCoords.continuous.comp continuous_snd)⟩

/-- Their squared lengths in the starting planes. -/
theorem dirSq_discPoint (p : CapFrames k n × CapDisc n) :
    64 * dirSq p.1 (discPoint p) = dirSq p.1 (discCoords p.2) / discScale p := by
  have h := discScale_pos p
  change 64 * dirSq p.1 ((8 * Real.sqrt (discScale p))⁻¹ • discCoords p.2) = _
  rw [dirSq_smul, inv_pow, mul_pow, Real.sq_sqrt h.le]
  field_simp
  norm_num

/-- On the sphere the scale is the squared length. -/
theorem discScale_sphereIncl (p : CapFrames k n × CapSphere n) :
    discScale (p.1, sphereIncl p.2) = startSq p := by
  change startSq p + (1 - ‖p.2.1‖ ^ 2) = startSq p
  rw [mem_sphere_zero_iff_norm.1 p.2.2]
  norm_num

/-- The discs have high starts. -/
theorem capShearPath_discPoint_mem (p : CapFrames k n × CapDisc n) :
    (capShearPath discPoint p).start ∈ high (Slices.lastVec 0 (k + n)) := by
  have h₁ := (div_le_one (discScale_pos p)).2 (dirSq_le_discScale p)
  have h₀ : 0 ≤ dirSq p.1 (discCoords p.2) / discScale p :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (discScale_pos p).le
  change 1 / 2 ≤ height _ _
  rw [height_capShearPath, dirSq_discPoint, one_div,
    inv_le_inv₀ two_pos (add_pos_of_pos_of_nonneg one_pos h₀)]
  linarith

/-- The spheres have starts of height one half. -/
theorem capShearPath_discPoint_mem_band (p : CapFrames k n × CapSphere n) :
    (capShearPath discPoint (p.1, sphereIncl p.2)).start ∈ band (Slices.lastVec 0 (k + n)) := by
  change height _ _ = 1 / 2
  rw [height_capShearPath, dirSq_discPoint, discScale_sphereIncl,
    show dirSq p.1 (discCoords (sphereIncl p.2)) = startSq p from rfl, div_self (startSq_pos p).ne']
  norm_num

variable (k n) in
/-- **The discs among the paths with high start.** -/
def discStart : C(CapFrames k n × CapDisc n,
    PathsTo.StartsAt (basePoint 0 k (n + 1)) (high (Slices.lastVec 0 (k + n)))) :=
  ⟨fun p ↦ ⟨capShearPath discPoint p, capShearPath_discPoint_mem p⟩,
    (capShearPath discPoint).continuous.subtype_mk _⟩

variable (k n) in
/-- **The spheres among the paths starting on the band.** -/
def bandStart : C(CapFrames k n × CapSphere n,
    PathsTo.StartsAt (basePoint 0 k (n + 1)) (band (Slices.lastVec 0 (k + n)))) :=
  ⟨fun p ↦ ⟨capShearPath discPoint (p.1, sphereIncl p.2), capShearPath_discPoint_mem_band p⟩,
    ((capShearPath discPoint).continuous.comp
      (continuous_fst.prodMk (sphereIncl.continuous.comp continuous_snd))).subtype_mk _⟩

/-- The band is high. -/
theorem band_subset_high {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (u : E) : band (d := d) u ⊆ high u :=
  fun _ h ↦ ge_of_eq h

/-- **The band bounds the discs.** -/
theorem discStart_sphere (p : CapFrames k n × CapSphere n) :
    discStart k n (p.1, sphereIncl p.2) =
      PathsTo.startsAtIncl (band_subset_high _) (bandStart k n p) :=
  rfl

/-- The points from height two to height one half. -/
def levelRadius : C(I × (CapFrames k n × CapSphere n), Fin (n + 1) → ℝ) :=
  ⟨fun q ↦ (1 - (q.1 : ℝ)) • levelPoint q.2 + (q.1 : ℝ) • discPoint (q.2.1, sphereIncl q.2.2),
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (levelPoint.continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (discPoint.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (sphereIncl.continuous.comp (continuous_snd.comp continuous_snd)))))⟩

/-- The paths sheared at them have low starts. -/
theorem capShearPath_levelRadius_mem (q : CapFrames k n × (I × CapSphere n)) :
    (capShearPath (levelRadius.comp ⟨fun q : CapFrames k n × (I × CapSphere n) ↦
      (q.2.1, (q.1, q.2.2)), by fun_prop⟩) q).start ∈ low (Slices.lastVec 0 (k + n)) := by
  obtain ⟨f, s, w⟩ := q
  have h := startSq_pos (f, w)
  have hs := Real.sqrt_pos.2 h
  have h2 := Real.sqrt_pos.2 (mul_pos two_pos h)
  have e : levelRadius (s, (f, w)) = ((1 - (s : ℝ)) * (Real.sqrt (2 * startSq (f, w)))⁻¹ +
      (s : ℝ) * (8 * Real.sqrt (startSq (f, w)))⁻¹) • sphereCoords w := by
    change (1 - (s : ℝ)) • ((Real.sqrt (2 * startSq (f, w)))⁻¹ • sphereCoords w) +
      (s : ℝ) • ((8 * Real.sqrt (discScale (f, sphereIncl w)))⁻¹ • sphereCoords w) = _
    rw [discScale_sphereIncl (f, w), add_smul, smul_smul, smul_smul]
  have hle : (8 * Real.sqrt (startSq (f, w)))⁻¹ ≤ (Real.sqrt (2 * startSq (f, w)))⁻¹ := by
    refine (inv_le_inv₀ (by positivity) h2).2 ?_
    rw [Real.sqrt_mul zero_le_two]
    have := Real.sqrt_le_iff.2 (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ≤ 8 ∧ (2 : ℝ) ≤ 8 ^ 2)
    nlinarith
  have hge := mul_le_mul_of_nonneg_left hle (sub_nonneg.2 s.2.2)
  change height _ _ ≤ 1 / 2
  rw [height_capShearPath]
  change (1 + 64 * dirSq f (levelRadius (s, (f, w))))⁻¹ ≤ 1 / 2
  rw [e, dirSq_smul, one_div]
  refine inv_anti₀ two_pos ?_
  have hsq : dirSq f (sphereCoords w) = startSq (f, w) := rfl
  have key : (8 * Real.sqrt (startSq (f, w)))⁻¹ ^ 2 * startSq (f, w) = 1 / 64 := by
    rw [inv_pow, mul_pow, Real.sq_sqrt h.le]
    field_simp
    norm_num
  have hb : (0 : ℝ) ≤ (8 * Real.sqrt (startSq (f, w)))⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (by linarith :
    (8 * Real.sqrt (startSq (f, w)))⁻¹ ≤ (1 - (s : ℝ)) * (Real.sqrt (2 * startSq (f, w)))⁻¹ +
      (s : ℝ) * (8 * Real.sqrt (startSq (f, w)))⁻¹) 2) h.le
  rw [hsq]
  linarith

variable (k n) in
/-- **From the boundary spheres of caps to the band**, among the low starts. -/
def levelHomotopy : C(I × (CapFrames k n × CapSphere n),
    PathsTo.StartsAt (basePoint 0 k (n + 1)) (low (Slices.lastVec 0 (k + n)))) :=
  let π : C(CapFrames k n × (I × CapSphere n), I × (CapFrames k n × CapSphere n)) :=
    ⟨fun q ↦ (q.2.1, (q.1, q.2.2)), by fun_prop⟩
  ⟨fun q ↦ ⟨capShearPath (levelRadius.comp π) (q.2.1, (q.1, q.2.2)),
      capShearPath_levelRadius_mem (q.2.1, (q.1, q.2.2))⟩,
    ((capShearPath (levelRadius.comp π)).continuous.comp (by fun_prop)).subtype_mk _⟩

variable (k n) in
/-- **The boundary spheres of caps among the low starts.** -/
def levelStart : C(CapFrames k n × CapSphere n,
    PathsTo.StartsAt (basePoint 0 k (n + 1)) (low (Slices.lastVec 0 (k + n)))) :=
  (levelHomotopy k n).comp ⟨fun p ↦ (0, p), continuous_const.prodMk continuous_id⟩

/-- Their paths are the regular paths of the boundary spheres. -/
theorem levelStart_path (p : CapFrames k n × CapSphere n) :
    (levelStart k n p).1.1 = (bandRegularPath p).1.2 := by
  refine ContinuousMap.ext fun t ↦ ?_
  refine normalPlaneOf_congr (L := levelTurn p.1 (levelRadius (0, p)) t)
    (L' := levelTurn p.1 (levelPoint p) t) (hL := injective_levelTurn _ _ _)
    (hL' := injective_levelTurn _ _ _) ?_
  simp [levelRadius]

/-- The moved spheres end on the band. -/
theorem levelHomotopy_one (p : CapFrames k n × CapSphere n) :
    levelHomotopy k n (1, p) =
      PathsTo.startsAtIncl (fun _ h ↦ le_of_eq h) (bandStart k n p) := by
  refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun t ↦ ?_))
  refine normalPlaneOf_congr (L := levelTurn p.1 (levelRadius (1, p)) t)
    (L' := levelTurn p.1 (discPoint (p.1, sphereIncl p.2)) t) (hL := injective_levelTurn _ _ _)
    (hL' := injective_levelTurn _ _ _) ?_
  simp [levelRadius]

end TangleGeneral.Higher

namespace TangleGeneral

variable (k n : ℕ)

/-- Families of cap frames with smooth starts, on standard simplices. -/
abbrev frameSimplices :
    (Higher.smoothFrameSet k n : SSet.{0}) ⟶ singularSpace (Higher.CapFrames k n) :=
  (Higher.smoothFrameSet k n).ι ≫ extSing.toSing (Higher.CapFrames k n)

/-- **The band over the families of frames**, among the simplices of starts of height one half. -/
abbrev bandStarts : singularSpace (Higher.CapSphere n) ⊗ (Higher.smoothFrameSet k n : SSet.{0}) ⟶
    singularSpace (PathsTo.StartsAt (basePoint 0 k (n + 1)) (band (Slices.lastVec 0 (k + n)))) :=
  bandSimplices (frameSimplices k n) (Higher.bandStart k n)

/-- **The discs over the families of frames**, among the simplices of high starts. -/
abbrev discStarts : singularSpace (Higher.CapDisc n) ⊗ (Higher.smoothFrameSet k n : SSet.{0}) ⟶
    singularSpace (PathsTo.StartsAt (basePoint 0 k (n + 1)) (high (Slices.lastVec 0 (k + n)))) :=
  bandSimplices (frameSimplices k n) (Higher.discStart k n)

/-- **The band bounds the discs, on simplices.** -/
theorem bandStarts_discStarts :
    TopCat.toSSet.map (TopCat.ofHom (Higher.sphereIncl (n := n))) ▷ _ ≫ discStarts k n =
      bandStarts k n ≫ TopCat.toSSet.map
        (TopCat.ofHom (PathsTo.startsAtIncl (Higher.band_subset_high _))) := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact ((TopCat.of _).toSSetObjEquiv L).injective (ContinuousMap.ext fun x ↦
    Higher.discStart_sphere
      ((TopCat.of (Higher.CapFrames k n)).toSSetObjEquiv L ((frameSimplices k n).app L z.2) x,
        (TopCat.of (Higher.CapSphere n)).toSSetObjEquiv L z.1 x))

end TangleGeneral
