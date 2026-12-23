import Canon.PL.Map.Witnesses.HalfSpace
import Canon.PL.Orientable
import Canon.Lemmas.PL.AffineGerm
import Canon.Lemmas.HomotopyGroup.Sphere
import Mathlib.Topology.Homotopy.Contractible

/-!
# An essential piecewise-linear sphere in the punctured half-space

Support for the tests of `PL.IsPLMap` and of the sphere theorem: the closed half-space of
dimension three with an interior point removed is an orientable piecewise-linear 3-manifold with
non-trivial second homotopy group, and the boundary of a cube around the removed point is an
injective piecewise-linear map of the 2-sphere into it that is not null-homotopic.

* `PL.isOrientable_opens`: open subsets of the model space are orientable.
* `PL.puncturedHalfSpace`: the half-space `x₀ ≥ 0` without the point `(2, 0, 0)`.
* `PL.puncturedCubeSphere`: the boundary of the cube `[1, 3] × [-1, 1]²` as a map of the frontier
  of the cube `[-1, 1]³` into the punctured half-space; it is piecewise linear, injective and not
  null-homotopic (`PL.not_nullhomotopic_puncturedCubeSphere`), the last because the radial
  projection from the removed point turns it into a homeomorphism onto the round sphere, whose
  identity map is not null-homotopic.
* `PL.exists_nontrivial_pi_two_puncturedHalfSpace`: the second homotopy group of the punctured
  half-space is not trivial.
-/

namespace PL

open Set Filter Topology Metric
open scoped Manifold

section Opens

/-- An open subset of the model space, charted by the restriction of the identity, is
orientable. -/
theorem isOrientable_opens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (U : TopologicalSpace.Opens H) : IsOrientableB I U := by
  refine exists_sign_maximalAtlas_of_atlas I (fun _ _ => 1)
    (fun _ _ _ _ => Eventually.of_forall fun _ => rfl) ?_
  intro e he e' he' x hx
  have hU : Nonempty U := ⟨x⟩
  obtain ⟨y, rfl⟩ := TopologicalSpace.Opens.chart_eq' hU he
  obtain ⟨y', rfl⟩ := TopologicalSpace.Opens.chart_eq' hU he'
  have heq := OpenPartialHomeomorph.subtypeRestr_symm_trans_subtypeRestr hU
    (chartAt H y.1) (chartAt H y'.1)
  have hsrc : (chartAt H y.1).subtypeRestr hU x ∈
      (((chartAt H y.1).subtypeRestr hU).symm ≫ₕ ((chartAt H y'.1).subtypeRestr hU)).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨OpenPartialHomeomorph.map_source _ hx.1, ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.left_inv _ hx.1]
    exact hx.2
  refine ⟨_, (OpenPartialHomeomorph.open_source _).mem_nhds hsrc, {AffineMap.id ℝ E}, ?_,
    fun z hz => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    simp
  · rw [Function.comp_apply, heq.eqOn hz]
    simp [chartAt_self_eq]

end Opens

section Punctured

/-- The centre `(2, 0, 0)` of the translated cube. -/
noncomputable def cubeCentre : EuclideanSpace ℝ (Fin 3) := vec3 2 0 0

/-- The closed half-space with the interior point `(2, 0, 0)` removed, as an open subset of the
half-space. -/
noncomputable def puncturedHalfSpace : TopologicalSpace.Opens (EuclideanHalfSpace 3) where
  carrier := {x | x.1 ≠ cubeCentre}
  is_open' := isOpen_ne_fun continuous_subtype_val continuous_const

/-- The punctured half-space is an orientable piecewise-linear manifold. -/
theorem isOrientable_puncturedHalfSpace : IsOrientableB (𝓡∂ 3) puncturedHalfSpace :=
  isOrientable_opens _ _

/-- The translated boundary of the cube does not pass through the centre `(2, 0, 0)`. -/
theorem cubeSphere_ne_centre (q : frontier (Icc (-1 : Fin 3 → ℝ) 1)) :
    (cubeSphere q).1 ≠ cubeCentre := by
  rw [cubeSphere_val, cubeCentre]
  intro h
  obtain ⟨h0, h1, h2⟩ := vec3_injective h
  obtain ⟨-, i, hi⟩ := mem_frontier_cube_iff.mp q.2
  have h0' : q.1 0 = 0 := by linarith
  fin_cases i <;> simp_all

/-- The boundary of the cube around the removed point, as a map into the punctured half-space. -/
noncomputable def puncturedCubeSphere :
    C(frontier (Icc (-1 : Fin 3 → ℝ) 1), puncturedHalfSpace) where
  toFun q := ⟨cubeSphere q, cubeSphere_ne_centre q⟩
  continuous_toFun := cubeSphere.continuous.subtype_mk _

/-- As a point of the half-space, the value of `puncturedCubeSphere` is that of `cubeSphere`. -/
theorem puncturedCubeSphere_val (q : frontier (Icc (-1 : Fin 3 → ℝ) 1)) :
    (puncturedCubeSphere q).1 = cubeSphere q := rfl

/-- The boundary of the cube around the removed point is embedded in the punctured half-space. -/
theorem injective_puncturedCubeSphere : Function.Injective puncturedCubeSphere := fun _ _ h =>
  injective_cubeSphere (congrArg Subtype.val h)

/-- The boundary of the cube around the removed point is a piecewise-linear map into the
punctured half-space. -/
theorem isPLMap_puncturedCubeSphere : IsPLMap (𝓡∂ 3) puncturedCubeSphere := by
  refine isPLMap_of_exists_chart puncturedCubeSphere.continuous fun p => ?_
  refine ⟨chartAt (EuclideanHalfSpace 3) (puncturedCubeSphere p),
    (plGroupoid (𝓡∂ 3)).chart_mem_maximalAtlas _, mem_chart_source _ _, ?_⟩
  refine isAffineSelectionAt_of_eventually_eq_affine
    (affine3 (coordAffine 0 + AffineMap.const ℝ (Fin 3 → ℝ) 2) (coordAffine 1) (coordAffine 2))
    (Eventually.of_forall fun q => ?_)
  rw [affine3_apply, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe,
    chartAt_self_eq]
  rfl

/-- Radial projection from the removed point onto the unit sphere. -/
noncomputable def radialProj :
    C(puncturedHalfSpace, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun x := ⟨‖x.1.1 - cubeCentre‖⁻¹ • (x.1.1 - cubeCentre), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr x.2)⟩
  continuous_toFun := by
    have h1 : Continuous fun x : puncturedHalfSpace => x.1.1 - cubeCentre :=
      (continuous_subtype_val.comp continuous_subtype_val).sub continuous_const
    exact ((h1.norm.inv₀ fun x => norm_ne_zero_iff.mpr (sub_ne_zero.mpr x.2)).smul
      h1).subtype_mk _

/-- The largest absolute value of a coordinate of a vector of Euclidean three-space. -/
noncomputable def supNorm3 (v : EuclideanSpace ℝ (Fin 3)) : ℝ := max (max |v 0| |v 1|) |v 2|

/-- Each coordinate of a vector has absolute value at most `supNorm3 v`. -/
theorem abs_le_supNorm3 (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |v i| ≤ supNorm3 v := by
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

/-- Some coordinate of a vector has absolute value `supNorm3 v`. -/
theorem exists_abs_eq_supNorm3 (v : EuclideanSpace ℝ (Fin 3)) : ∃ i, |v i| = supNorm3 v := by
  rw [supNorm3]
  rcases max_choice (max |v 0| |v 1|) |v 2| with h | h <;> rw [h]
  · rcases max_choice |v 0| |v 1| with h' | h' <;> rw [h']
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- The number `supNorm3 v` is positive when `v` is not zero. -/
theorem supNorm3_pos {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) : 0 < supNorm3 v := by
  by_contra h
  refine hv ?_
  ext i
  have h1 := abs_le_supNorm3 v i
  have h2 : |v i| ≤ 0 := h1.trans (not_lt.mp h)
  simpa using abs_nonpos_iff.mp h2

/-- The function `supNorm3` is continuous. -/
theorem continuous_supNorm3 : Continuous supNorm3 := by
  have h : ∀ i : Fin 3, Continuous fun v : EuclideanSpace ℝ (Fin 3) => |v i| := fun i =>
    (EuclideanSpace.proj i).continuous.abs
  exact ((h 0).max (h 1)).max (h 2)

/-- A point of the unit sphere of Euclidean three-space is not zero. -/
theorem ne_zero_of_mem_sphere (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (v : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  intro h
  have := mem_sphere_zero_iff_norm.mp v.2
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- A point `v` of the unit sphere, divided by `supNorm3 v`, lies on the boundary of the cube `[-1,
1]³`. -/
theorem sphereToCube_mem (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (fun i => (supNorm3 v.1)⁻¹ * v.1 i) ∈ frontier (Icc (-1 : Fin 3 → ℝ) 1) := by
  have hm := supNorm3_pos (ne_zero_of_mem_sphere v)
  have habs : ∀ i, |(supNorm3 v.1)⁻¹ * v.1 i| = (supNorm3 v.1)⁻¹ * |v.1 i| := fun i => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hm)]
  rw [mem_frontier_cube_iff]
  constructor
  · have h : ∀ i, |(supNorm3 v.1)⁻¹ * v.1 i| ≤ 1 := fun i => by
      rw [habs, inv_mul_le_iff₀ hm, mul_one]
      exact abs_le_supNorm3 v.1 i
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩
  · obtain ⟨i, hi⟩ := exists_abs_eq_supNorm3 v.1
    exact ⟨i, by rw [habs, hi, inv_mul_cancel₀ hm.ne']⟩

/-- Central projection of the unit sphere onto the boundary of the cube `[-1, 1]³`. -/
noncomputable def sphereToCube :
    C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, frontier (Icc (-1 : Fin 3 → ℝ) 1)) where
  toFun v := ⟨fun i => (supNorm3 v.1)⁻¹ * v.1 i, sphereToCube_mem v⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ((continuous_supNorm3.comp continuous_subtype_val).inv₀ fun v =>
      (supNorm3_pos (ne_zero_of_mem_sphere v)).ne').mul
      ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)

/-- Projecting the unit sphere onto the boundary of the cube around the removed point and then
radially back to the sphere is the identity. -/
theorem radialProj_puncturedCubeSphere_sphereToCube
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    radialProj (puncturedCubeSphere (sphereToCube v)) = v := by
  have hm := supNorm3_pos (ne_zero_of_mem_sphere v)
  have hv : ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have h1 : (puncturedCubeSphere (sphereToCube v)).1.1 - cubeCentre =
      (supNorm3 v.1)⁻¹ • (v : EuclideanSpace ℝ (Fin 3)) := by
    rw [puncturedCubeSphere_val, cubeSphere_val, cubeCentre]
    ext i
    fin_cases i <;> simp [sphereToCube, vec3]
  refine Subtype.ext ?_
  change ‖(puncturedCubeSphere (sphereToCube v)).1.1 - cubeCentre‖⁻¹ •
    ((puncturedCubeSphere (sphereToCube v)).1.1 - cubeCentre) = v
  rw [h1, norm_smul, hv, mul_one, norm_inv, Real.norm_of_nonneg hm.le, inv_inv, smul_smul,
    mul_inv_cancel₀ hm.ne', one_smul]

/-- The boundary of the cube around the removed point is not null-homotopic in the punctured
half-space: followed by the radial projection it is, up to the central projection of the sphere
onto the cube, the identity of the sphere. -/
theorem not_nullhomotopic_puncturedCubeSphere : ¬ puncturedCubeSphere.Nullhomotopic := by
  intro h
  have h1 := (h.comp_right radialProj).comp_left sphereToCube
  have h2 : (radialProj.comp puncturedCubeSphere).comp sphereToCube =
      ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ContinuousMap.ext radialProj_puncturedCubeSphere_sphereToCube
  rw [h2] at h1
  exact Brouwer.not_nullhomotopic_id_sphere h1

/-- The second homotopy group of the punctured half-space is not trivial at some base point. -/
theorem exists_nontrivial_pi_two_puncturedHalfSpace :
    ∃ x : puncturedHalfSpace, Nontrivial (HomotopyGroup.Pi 2 puncturedHalfSpace x) := by
  refine ⟨puncturedCubeSphere (sphereToCube (SphereCollapse.northPole 2)), ?_⟩
  rw [← not_subsingleton_iff_nontrivial]
  refine EuclideanSpace.not_subsingleton_homotopyGroup_of_not_nullhomotopic (k := 2) (by norm_num)
    (puncturedCubeSphere.comp sphereToCube) fun h => ?_
  have h1 := h.comp_right radialProj
  have h2 : radialProj.comp (puncturedCubeSphere.comp sphereToCube) =
      ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ContinuousMap.ext radialProj_puncturedCubeSphere_sphereToCube
  rw [h2] at h1
  exact Brouwer.not_nullhomotopic_id_sphere h1

end Punctured

end PL
