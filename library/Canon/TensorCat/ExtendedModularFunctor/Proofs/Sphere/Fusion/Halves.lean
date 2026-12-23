/-
The halves of the round sphere in coordinates of space, and in standard spheres placed on it.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Placement
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.BallPairing

/-!
# The halves of the round sphere

The halves of the sphere about the plane of the rows are the signs of the third coordinate of
space.  A placement takes the halves of a standard sphere to them.

## Main results

* `BordismPresentation.ModularFunctor.upperHalf_eq`, `lowerHalf_eq`.
* `BordismPresentation.ModularFunctor.Placement.upper_iff`, `Placement.lower_iff`.
* `BordismPresentation.ModularFunctor.image_halves`: a homeomorphism mapping each half into
  itself maps it onto itself.
-/

open scoped Manifold Topology
open Set Filter Function Metric BordismB BordismB.ParametrizedSurface DGGPR DGGPR.Spanning

noncomputable section

namespace BordismPresentation.ModularFunctor

theorem continuous_spacePoint : Continuous spacePoint := by
  unfold spacePoint
  fun_prop

/-- Every point of the unit sphere of space is a point of the sphere. -/
theorem exists_spacePoint_eq {v : ℝ × ℝ × ℝ} (hv : sqRadius v = 1) :
    ∃ y : (ClosedOrientedManifold.sphere 2).carrier, spacePoint y = v := by
  refine ⟨⟨!₂[v.1, v.2.1, v.2.2], ?_⟩, by simp [spacePoint]⟩
  refine mem_sphere_zero_iff_norm.2 ?_
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simpa [sqRadius] using hv

/-- The third coordinate of a point over the plane has the sign of the imaginary part. -/
theorem exists_spacePoint_spherePoint_snd_snd (w : ℂ) :
    ∃ c > (0 : ℝ), (spacePoint (spherePoint w)).2.2 = c * w.im := by
  let v := Surface.CircleDomain.planeEquiv (blend w)
  refine ⟨(1 + v 0 ^ 2 + v 1 ^ 2)⁻¹ * (2 * blendFactor (‖w‖ ^ 2)),
    mul_pos (by positivity) (mul_pos two_pos (blendFactor_pos _)), ?_⟩
  show frontRotation (StereoSphere.vec v) 2 = _
  simp [StereoSphere.vec, v, Surface.CircleDomain.planeEquiv, blend, Manifold.radialMap,
    Complex.orthonormalBasisOneI_repr_apply]
  ring

theorem spacePoint_spherePole : spacePoint spherePole = (0, 1, 0) := by
  have h : spherePole = frontTurn StereoSphere.pole := by
    show frontTurn (StereoSphere.model OnePoint.infty) = _
    rfl
  rw [h]
  show ((frontRotation StereoSphere.pole.1) 0, (frontRotation StereoSphere.pole.1) 1,
    (frontRotation StereoSphere.pole.1) 2) = ((0 : ℝ), (1 : ℝ), (0 : ℝ))
  simp [StereoSphere.pole]

/-- Far out in the plane the points lie on the back of the sphere. -/
theorem eventually_back : ∀ᶠ w in cocompact ℂ, 0 ≤ (spacePoint (spherePoint w)).2.1 := by
  let f : OnePoint ℂ → ℝ := fun y => (spacePoint (sphereModel y)).2.1
  have hc : Continuous f := (continuous_spacePoint.comp sphereModel.continuous).snd.fst
  have h0 : f OnePoint.infty = 1 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) spacePoint_spherePole
  have h : Tendsto (fun w : ℂ => f w) (coclosedCompact ℂ) (𝓝 (f OnePoint.infty)) :=
    (hc.tendsto _).comp OnePoint.tendsto_coe_infty
  rw [coclosedCompact_eq_cocompact, h0] at h
  exact h.eventually (eventually_ge_nhds (show (0 : ℝ) < 1 from one_pos))

/-- The upper half of the sphere. -/
theorem upperHalf_eq : insert spherePole (spherePoint '' {w | 0 ≤ w.im}) =
    {y | 0 ≤ (spacePoint y).2.2} := by
  ext y
  rcases eq_pole_or_exists y with rfl | ⟨w, rfl⟩
  · simp [spacePoint_spherePole]
  · obtain ⟨c, hc, h⟩ := exists_spacePoint_spherePoint_snd_snd w
    rw [mem_insert_iff, injective_spherePoint.mem_set_image, mem_ofPred_eq, mem_ofPred_eq, h,
      mul_nonneg_iff_of_pos_left hc]
    simp [spherePoint_ne_pole]

/-- The lower half of the sphere. -/
theorem lowerHalf_eq : insert spherePole (spherePoint '' {w | w.im ≤ 0}) =
    {y | (spacePoint y).2.2 ≤ 0} := by
  ext y
  rcases eq_pole_or_exists y with rfl | ⟨w, rfl⟩
  · simp [spacePoint_spherePole]
  · obtain ⟨c, hc, h⟩ := exists_spacePoint_spherePoint_snd_snd w
    rw [mem_insert_iff, injective_spherePoint.mem_set_image, mem_ofPred_eq, mem_ofPred_eq, h,
      show c * w.im ≤ 0 ↔ w.im ≤ 0 from ⟨fun h' => nonpos_of_mul_nonpos_right h' hc,
        fun h' => mul_nonpos_of_nonneg_of_nonpos hc.le h'⟩]
    simp [spherePoint_ne_pole]

/-- A closed set containing the open upper half of the sphere contains the closed one, and
alike below. -/
theorem half_subset_of_strict {ε : ℝ} (hε : ε ≠ 0)
    {A : Set (ClosedOrientedManifold.sphere 2).carrier} (hA : IsClosed A)
    (h : ∀ y, 0 < ε * (spacePoint y).2.2 → y ∈ A) :
    {y | 0 ≤ ε * (spacePoint y).2.2} ⊆ A := by
  intro y hy
  replace hy : 0 ≤ ε * (spacePoint y).2.2 := hy
  rcases hy.lt_or_eq with hy' | hy'
  · exact h y hy'
  have hpos : ∀ {t : ℝ}, 0 < t → ∀ {w : ℂ}, w.im = 0 →
      spherePoint (w + (ε * t : ℝ) * Complex.I) ∈ A := fun {t} ht {w} hw => h _ <| by
    obtain ⟨c, hc, e⟩ := exists_spacePoint_spherePoint_snd_snd (w + (ε * t : ℝ) * Complex.I)
    rw [e, show (w + (ε * t : ℝ) * Complex.I).im = ε * t by simp [hw]]
    nlinarith [mul_pos (mul_pos hc ht) (mul_self_pos.2 hε)]
  have hs : Continuous spherePoint := isOpenEmbedding_spherePoint.continuous
  rcases eq_pole_or_exists y with rfl | ⟨w, rfl⟩
  · have hl : Tendsto (fun t : ℝ => (0 : ℂ) + (ε * t : ℝ) * Complex.I) atTop
        (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      refine (tendsto_id.const_mul_atTop (abs_pos.2 hε)).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp [abs_of_nonneg ht]
    have hinf : Tendsto (fun z : ℂ => spherePoint z) (coclosedCompact ℂ) (𝓝 spherePole) :=
      Tendsto.congr (fun z => sphereModel_coe z)
        (Tendsto.comp (sphereModel.continuous.tendsto OnePoint.infty)
          (OnePoint.tendsto_coe_infty (X := ℂ)))
    have hev : ∀ᶠ t in atTop, spherePoint ((0 : ℂ) + (ε * t : ℝ) * Complex.I) ∈ A :=
      (eventually_gt_atTop (0 : ℝ)).mono fun t ht => hpos ht (w := 0) Complex.zero_im
    have hlim : Tendsto (fun t : ℝ => spherePoint ((0 : ℂ) + (ε * t : ℝ) * Complex.I)) atTop
        (𝓝 spherePole) :=
      Tendsto.comp (g := spherePoint) (f := fun t : ℝ => (0 : ℂ) + (ε * t : ℝ) * Complex.I) hinf hl
    exact hA.mem_of_tendsto hlim hev
  · have hl : Continuous fun t : ℝ => w + (ε * t : ℝ) * Complex.I :=
      continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    obtain ⟨c₀, hc₀, e₀⟩ := exists_spacePoint_spherePoint_snd_snd w
    have hw : w.im = 0 := by
      rw [e₀] at hy'
      exact (mul_eq_zero.1 ((mul_eq_zero.1 hy'.symm).resolve_left hε)).resolve_left hc₀.ne'
    exact hA.mem_of_tendsto (((hs.comp hl).tendsto' 0 (spherePoint w) (by simp)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun t ht => hpos ht hw)

/-- **A homeomorphism of the sphere which maps each half into itself maps it onto itself.** -/
theorem image_halves
    (h : (ClosedOrientedManifold.sphere 2).carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier)
    (hup : ∀ y, 0 ≤ (spacePoint y).2.2 → 0 ≤ (spacePoint (h y)).2.2)
    (hlow : ∀ y, (spacePoint y).2.2 ≤ 0 → (spacePoint (h y)).2.2 ≤ 0) :
    h '' insert spherePole (spherePoint '' {w | 0 ≤ w.im}) =
        insert spherePole (spherePoint '' {w | 0 ≤ w.im}) ∧
      h '' insert spherePole (spherePoint '' {w | w.im ≤ 0}) =
        insert spherePole (spherePoint '' {w | w.im ≤ 0}) := by
  rw [upperHalf_eq, lowerHalf_eq]
  have hc : Continuous fun y : (ClosedOrientedManifold.sphere 2).carrier => (spacePoint y).2.2 :=
    continuous_spacePoint.snd.snd
  constructor
  · refine Subset.antisymm (image_subset_iff.2 hup) fun y hy => ?_
    refine half_subset_of_strict one_ne_zero
      (h.isClosed_image.2 (isClosed_le continuous_const hc)) (fun z hz => ?_) (by simpa using hy)
    obtain ⟨x, rfl⟩ := h.surjective z
    exact ⟨x, le_of_not_gt fun hx => absurd (hlow x hx.le) (by linarith), rfl⟩
  · refine Subset.antisymm (image_subset_iff.2 hlow) fun y hy => ?_
    refine half_subset_of_strict (neg_ne_zero.2 (one_ne_zero (α := ℝ)))
      (h.isClosed_image.2 (isClosed_le hc continuous_const)) (fun z hz => ?_) (by simpa using hy)
    obtain ⟨x, rfl⟩ := h.surjective z
    exact ⟨x, le_of_not_gt fun hx => absurd (hup x hx.le) (by linarith), rfl⟩

namespace Placement

variable {n : ℕ} (π : Placement n) {S : ParametrizedSurface} (P : StandardSphere S n)

/-- A placement takes the upper half of a standard sphere to that of the round sphere. -/
theorem upper_iff (x : S.surface.carrier) :
    0 ≤ (spacePoint (π.homeo P x)).2.2 ↔ x ∈ P.upper := by
  obtain ⟨y, rfl⟩ := P.model.surjective x
  rw [StandardSphere.upper, P.model.injective.mem_set_image]
  induction y using OnePoint.rec with
  | infty => simp [π.homeo_model_infty P, spacePoint_spherePole]
  | coe z =>
    obtain ⟨c, hc, e⟩ := exists_spacePoint_spherePoint_snd_snd (π.planeHomeo z)
    rw [π.homeo_model P, e, mul_nonneg_iff_of_pos_left hc, planeHomeo_apply, mem_insert_iff,
      OnePoint.coe_injective.mem_set_image]
    simp

/-- A placement takes the lower half of a standard sphere to that of the round sphere. -/
theorem lower_iff (x : S.surface.carrier) :
    (spacePoint (π.homeo P x)).2.2 ≤ 0 ↔ x ∈ P.lower := by
  obtain ⟨y, rfl⟩ := P.model.surjective x
  rw [StandardSphere.lower, P.model.injective.mem_set_image]
  induction y using OnePoint.rec with
  | infty => simp [π.homeo_model_infty P, spacePoint_spherePole]
  | coe z =>
    obtain ⟨c, hc, e⟩ := exists_spacePoint_spherePoint_snd_snd (π.planeHomeo z)
    rw [π.homeo_model P, e, planeHomeo_apply, mem_insert_iff,
      OnePoint.coe_injective.mem_set_image]
    simp only [OnePoint.coe_ne_infty, false_or, mem_ofPred_eq]
    exact ⟨fun h => by nlinarith [nonpos_of_mul_nonpos_right h hc],
      fun h => mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)⟩

end Placement

end BordismPresentation.ModularFunctor

end
