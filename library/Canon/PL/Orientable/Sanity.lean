/-
Tests for orientability of piecewise-linear manifolds.
-/
import Canon.PL.Orientable
import Canon.Lemmas.PL.AffineGerm
import Canon.Lemmas.PL.HalfSpaceAffine
import Canon.Lemmas.PL.Interval
import Canon.Lemmas.PL.MoebiusSign
import Canon.Lemmas.PL.SimplexOrientable
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Tests for `PL.IsOrientableB`

* The sign of a coordinate change is unique; the identity has sign `1` and not `-1`; a point
  reflection in odd dimension has sign `-1` and not `1`; signs multiply under composition.
  A coordinatewise affine homeomorphism of the half-space has the sign of the product of its
  factors; a reflection of the half-space of dimension three along its boundary has sign `-1`.
* Every local piecewise-linear homeomorphism of the model space has a sign at each point of its
  source: the affine pieces of an injective piecewise-linear map have determinants of one sign.
* Orientability can be tested on the charts of the given atlas: signs on these charts extend to
  the maximal piecewise-linear atlas.  In an orientable manifold the coordinate change between
  two charts with connected ranges keeps the orientation everywhere or reverses it everywhere.
* The model spaces are orientable, and so is the unit interval with its two charts, whose
  coordinate change reverses the orientation of the line.
* A product of orientable piecewise-linear manifolds is orientable; so the slab `ℝ² × [0, 1]` is.
  A factor of an orientable product is orientable; so the product of the Möbius strip with the
  line is a 3-manifold that is not orientable.
* The open Möbius strip is not orientable.
* On the model spaces and on the Möbius strip the notion agrees with orientability of smooth
  manifolds, `Manifold.IsOrientableB`.
* A piecewise-linear manifold is orientable exactly when it can be oriented in the sense of
  combinatorial manifolds: the simplices of top dimension that lie in its charts can be oriented
  so that two simplices with a common facet, on opposite sides of it, induce opposite
  orientations on the facet.
-/

namespace PL

namespace OrientableSanity

open Set Filter Topology
open scoped Manifold

section Single

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A map that is near `x` one affine map of the coordinate, whose determinant has the sign `ε`,
is a signed selection of sign `ε`. -/
theorem isSignedAffineSelectionAt_of_eventually_eq {X V : Type*} [TopologicalSpace X]
    [AddCommGroup V] [Module ℝ V] {ε : ℤˣ} {ι : X → V} {f : X → V} {x : X} (T : V →ᵃ[ℝ] V)
    (hdet : 0 < ((ε : ℤ) : ℝ) * LinearMap.det T.linear) (hT : ∀ᶠ y in 𝓝 x, f y = T (ι y)) :
    IsSignedAffineSelectionAt ε ι f x :=
  ⟨{y | f y = T (ι y)}, hT, {T}, fun a ha => by rwa [Finset.mem_singleton.1 ha],
    fun _ hy => ⟨T, Finset.mem_singleton_self T, hy⟩⟩

/-- Read in the model coordinate, the identity of the model space is near every point a selection
among affine maps of positive determinant. -/
theorem isSignedAffineSelectionAt_one_model (I : ModelWithCorners ℝ E H) (x : H) :
    IsSignedAffineSelectionAt 1 I I x :=
  isSignedAffineSelectionAt_of_eventually_eq (AffineMap.id ℝ E) (by simp)
    (Eventually.of_forall fun _ => rfl)

/-- On a real vector space of odd dimension the point reflection `v ↦ -v` is a selection among
affine maps of negative determinant near every point. -/
theorem isSignedAffineSelectionAt_neg_one_neg (h3 : Odd (Module.finrank ℝ E)) (x : E) :
    IsSignedAffineSelectionAt (-1) 𝓘(ℝ, E) (fun v : E => -v) x := by
  refine isSignedAffineSelectionAt_of_eventually_eq (-(AffineMap.id ℝ E)) ?_
    (Eventually.of_forall fun _ => rfl)
  have : (-(AffineMap.id ℝ E)).linear = (-1 : ℝ) • LinearMap.id := by
    ext v; simp
  rw [this, LinearMap.det_smul, LinearMap.det_id, h3.neg_one_pow]
  simp

/-- Signs multiply under composition: if `φ` has sign `ε₁` near `x` and `g` has sign `ε₂` near
`φ x`, then `g ∘ φ` has sign `ε₁ * ε₂` near `x`. -/
theorem isSignedAffineSelectionAt_comp (I : ModelWithCorners ℝ E H) {φ : H → H} {g : H → E}
    {x : H} {ε₁ ε₂ : ℤˣ} (hg : IsSignedAffineSelectionAt ε₂ I g (φ x))
    (hφ : IsSignedAffineSelectionAt ε₁ I (I ∘ φ) x) (hc : ContinuousAt φ x) :
    IsSignedAffineSelectionAt (ε₁ * ε₂) I (g ∘ φ) x :=
  signedSelection_comp I hg hφ hc

end Single

section Self

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M]

/-- The coordinate change from a chart to itself keeps the orientation. -/
theorem isSignedAffineSelectionAt_symm_trans_self (I : ModelWithCorners ℝ E H)
    (e : OpenPartialHomeomorph M H) {x : M} (hx : x ∈ e.source) :
    IsSignedAffineSelectionAt 1 I (I ∘ (e.symm ≫ₕ e)) (e x) := by
  refine isSignedAffineSelectionAt_of_eventually_eq (AffineMap.id ℝ E) (by simp) ?_
  filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with q hq
  simp [e.right_inv hq]

end Self

section Connected

/-- On a chart with connected domain a locally constant sign is constant. -/
theorem sign_eq_of_isPreconnected_target {H M : Type*} [TopologicalSpace H]
    [TopologicalSpace M] {σ : OpenPartialHomeomorph M H → M → ℤˣ}
    {e : OpenPartialHomeomorph M H} (h1 : ∀ x ∈ e.source, ∀ᶠ y in 𝓝 x, σ e y = σ e x)
    (hconn : IsPreconnected e.target) {x y : M} (hx : x ∈ e.source) (hy : y ∈ e.source) :
    σ e x = σ e y := by
  have hS : IsPreconnected e.source := by
    rw [← e.symm_image_target_eq_source]
    exact hconn.image _ e.symm.continuousOn
  have : PreconnectedSpace e.source := Subtype.preconnectedSpace hS
  have hlc : IsLocallyConstant fun u : e.source => σ e u := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    exact (continuous_subtype_val.tendsto u).eventually (h1 u u.2)
  exact hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

end Connected

section Germ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The sign is determined by the germ: if a signed selection of sign `ε` is near `x` one affine
map `T` of the model coordinate, then the determinant of `T` has the sign `ε`. -/
theorem det_sign_of_isSignedAffineSelectionAt {I : ModelWithCorners ℝ E H} {ε : ℤˣ} {f : H → E}
    {x : H} (hf : IsSignedAffineSelectionAt ε I f x) (T : E →ᵃ[ℝ] E)
    (hT : ∀ᶠ y in 𝓝 x, f y = T (I y)) : 0 < ((ε : ℤ) : ℝ) * LinearMap.det T.linear := by
  obtain ⟨u, hu, A, hA, hsel⟩ := hf
  exact hA T (affineMap_mem_of_selection_of_eventually_eq I hu A hsel T hT)

/-- A map on the model space cannot be, near one point, a selection among affine maps of positive
determinant and also a selection among affine maps of negative determinant. -/
theorem isSignedAffineSelectionAt_sign_unique {I : ModelWithCorners ℝ E H} {ε ε' : ℤˣ}
    {f : H → E} {x : H} (h : IsSignedAffineSelectionAt ε I f x)
    (h' : IsSignedAffineSelectionAt ε' I f x) : ε = ε' :=
  sign_unique_of_selection I h h'

/-- The identity of the model space is nowhere a selection among affine maps of negative
determinant. -/
theorem not_isSignedAffineSelectionAt_neg_one_model (I : ModelWithCorners ℝ E H) (x : H) :
    ¬ IsSignedAffineSelectionAt (-1) I I x := fun h =>
  absurd (isSignedAffineSelectionAt_sign_unique h (isSignedAffineSelectionAt_one_model I x))
    (by decide)

/-- The point reflection of an odd-dimensional real vector space is nowhere a selection among
affine maps of positive determinant. -/
theorem not_isSignedAffineSelectionAt_one_neg (h3 : Odd (Module.finrank ℝ E)) (x : E) :
    ¬ IsSignedAffineSelectionAt 1 𝓘(ℝ, E) (fun v : E => -v) x := fun h =>
  absurd (isSignedAffineSelectionAt_sign_unique h (isSignedAffineSelectionAt_neg_one_neg h3 x))
    (by decide)

/-- A coordinatewise affine homeomorphism `x i ↦ d i * x i + v i` of the closed half-space has
the sign of the product of its factors as orientation character at every point, boundary points
included. -/
theorem isSignedAffineSelectionAt_halfSpaceDiag {n : ℕ} [NeZero n] (d : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (hd0 : d 0 = 1) (hv0 : v 0 = 0) (hd : ∀ i, d i ≠ 0) {ε : ℤˣ}
    (hε : 0 < ((ε : ℤ) : ℝ) * ∏ i, d i) (x : EuclideanHalfSpace n) :
    IsSignedAffineSelectionAt ε (𝓡∂ n) ((𝓡∂ n) ∘ halfSpaceDiag d v hd0 hv0 hd) x :=
  isSignedAffineSelectionAt_of_eventually_eq (diagAffine d v) (by rwa [det_diagAffine_linear])
    (Eventually.of_forall fun _ => rfl)

/-- The reflection `x 1 ↦ -x 1` of the closed half-space of dimension three, which maps the
boundary plane to itself, reverses the orientation at every point: its orientation character is
`-1` and not `1`. -/
theorem isSignedAffineSelectionAt_reflection_halfSpace_iff (x : EuclideanHalfSpace 3) (ε : ℤˣ) :
    IsSignedAffineSelectionAt ε (𝓡∂ 3)
      ((𝓡∂ 3) ∘ halfSpaceDiag (fun i : Fin 3 => if i = 1 then (-1 : ℝ) else 1) 0 (by simp)
        (by simp) (fun i => by by_cases h : i = 1 <;> simp [h])) x ↔ ε = -1 := by
  have h : IsSignedAffineSelectionAt (-1) (𝓡∂ 3)
      ((𝓡∂ 3) ∘ halfSpaceDiag (fun i : Fin 3 => if i = 1 then (-1 : ℝ) else 1) 0 (by simp)
        (by simp) (fun i => by by_cases h : i = 1 <;> simp [h])) x :=
    isSignedAffineSelectionAt_halfSpaceDiag _ _ _ _ _ (by simp) x
  exact ⟨fun h' => isSignedAffineSelectionAt_sign_unique h' h, fun h' => h' ▸ h⟩

/-- Every local piecewise-linear homeomorphism of the model space keeps or reverses the
orientation near each point of its source: its affine pieces near the point can be taken with
determinants of one sign. -/
theorem exists_isSignedAffineSelectionAt_of_mem_plGroupoid {I : ModelWithCorners ℝ E H}
    {e : OpenPartialHomeomorph H H} (he : e ∈ plGroupoid I) {x : H} (hx : x ∈ e.source) :
    ∃ ε : ℤˣ, IsSignedAffineSelectionAt ε I (I ∘ e) x :=
  exists_signedSelection_of_mem_plGroupoid he hx

/-- A folding map is not injective: the absolute value on the line is a selection among the
identity and the reflection, but near `0` it is neither a selection among affine maps of positive
determinant nor one among affine maps of negative determinant. -/
theorem not_isSignedAffineSelectionAt_abs (ε : ℤˣ) :
    ¬ IsSignedAffineSelectionAt ε 𝓘(ℝ, ℝ) (fun t : ℝ => |t|) 0 := by
  rintro ⟨u, hu, A, hA, hsel⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hu
  -- the identity on the right of `0` and the reflection on its left both belong to `A`
  have hright : AffineMap.id ℝ ℝ ∈ A := by
    refine affineMap_mem_of_forall_exists_eq _ A (W := Ioo 0 r) ?_ fun t ht => ?_
    · rw [interior_Ioo]; exact nonempty_Ioo.2 hr
    · obtain ⟨a, ha, hfa⟩ := hsel t (hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2))
      refine ⟨a, ha, ?_⟩
      simp only [modelWithCornersSelf_coe, id] at hfa
      rw [AffineMap.id_apply, ← hfa, abs_of_pos ht.1]
  have hleft : -(AffineMap.id ℝ ℝ) ∈ A := by
    refine affineMap_mem_of_forall_exists_eq _ A (W := Ioo (-r) 0) ?_ fun t ht => ?_
    · rw [interior_Ioo]; exact nonempty_Ioo.2 (by linarith)
    · obtain ⟨a, ha, hfa⟩ := hsel t (hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht.2]; linarith [ht.1]))
      refine ⟨a, ha, ?_⟩
      simp only [modelWithCornersSelf_coe, id] at hfa
      rw [← hfa, abs_of_neg ht.2]
      simp
  have h1 := hA _ hright
  have h2 := hA _ hleft
  have hd1 : LinearMap.det (AffineMap.id ℝ ℝ).linear = 1 := LinearMap.det_id
  have hd2 : LinearMap.det (-(AffineMap.id ℝ ℝ)).linear = -1 := by
    have : (-(AffineMap.id ℝ ℝ)).linear = (-1 : ℝ) • LinearMap.id := by
      ext; simp
    rw [this, LinearMap.det_smul, LinearMap.det_id]
    simp
  rw [hd1] at h1
  rw [hd2] at h2
  linarith

end Germ

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Orientability can be tested on the given atlas: a piecewise-linear manifold is orientable if
and only if the charts of its atlas can be given locally constant signs such that each coordinate
change of the atlas has the product of the two signs.  So the notion does not depend on the atlas
that presents the piecewise-linear structure. -/
theorem isOrientable_iff_atlas (I : ModelWithCorners ℝ E H) [HasGroupoid M (plGroupoid I)] :
    IsOrientableB I M ↔ ∃ σ : OpenPartialHomeomorph M H → M → ℤˣ,
      (∀ e ∈ atlas H M, ∀ x ∈ e.source, ∀ᶠ y in 𝓝 x, σ e y = σ e x) ∧
      ∀ e ∈ atlas H M, ∀ e' ∈ atlas H M, ∀ x ∈ e.source ∩ e'.source,
        IsSignedAffineSelectionAt (σ e x * σ e' x) I (I ∘ (e.symm ≫ₕ e')) (e x) := by
  constructor
  · rintro ⟨σ, h1, h2⟩
    have hsub : atlas H M ⊆ (plGroupoid I).maximalAtlas M := (plGroupoid I).subset_maximalAtlas
    exact ⟨σ, fun e he => h1 e (hsub he), fun e he e' he' => h2 e (hsub he) e' (hsub he')⟩
  · rintro ⟨σ, h1, h2⟩
    exact exists_sign_maximalAtlas_of_atlas I σ h1 h2

/-- In an orientable piecewise-linear manifold, the coordinate change between two charts with
connected ranges keeps the orientation at all points of the overlap or reverses it at all of
them, also when the overlap is not connected. -/
theorem exists_sign_of_isOrientable_of_isPreconnected {I : ModelWithCorners ℝ E H}
    [HasGroupoid M (plGroupoid I)] (hM : IsOrientableB I M) {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ (plGroupoid I).maximalAtlas M) (he' : e' ∈ (plGroupoid I).maximalAtlas M)
    (hc : IsPreconnected e.target) (hc' : IsPreconnected e'.target) :
    ∃ ε : ℤˣ, ∀ x ∈ e.source ∩ e'.source,
      IsSignedAffineSelectionAt ε I (I ∘ (e.symm ≫ₕ e')) (e x) := by
  obtain ⟨σ, h1, h2⟩ := hM
  rcases (e.source ∩ e'.source).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · exact ⟨1, fun x hx => absurd hx (h0 ▸ notMem_empty x)⟩
  · refine ⟨σ e x₀ * σ e' x₀, fun x hx => ?_⟩
    rw [sign_eq_of_isPreconnected_target (h1 e he) hc hx₀.1 hx.1,
      sign_eq_of_isPreconnected_target (h1 e' he') hc' hx₀.2 hx.2]
    exact h2 e he e' he' x hx

/-- The model space, with its single identity chart, is orientable. -/
theorem isOrientable_model (I : ModelWithCorners ℝ E H) : IsOrientableB I H := by
  refine (isOrientable_iff_atlas I).2
    ⟨fun _ _ => 1, fun _ _ _ _ => Eventually.of_forall fun _ => rfl, ?_⟩
  intro e he e' he' x _
  rw [chartedSpaceSelf_atlas] at he he'
  subst he he'
  refine isSignedAffineSelectionAt_of_eventually_eq (AffineMap.id ℝ E) (by simp) ?_
  exact Eventually.of_forall fun y => by simp

end Atlas


/-- The closed half-space of dimension three is an orientable 3-manifold with boundary. -/
theorem isOrientable_euclideanHalfSpace_three :
    IsOrientableB (𝓡∂ 3) (EuclideanHalfSpace 3) :=
  isOrientable_model _

/-- Euclidean 3-space is an orientable 3-manifold. -/
theorem isOrientable_euclideanSpace_three :
    IsOrientableB (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  isOrientable_model _

section Interval

attribute [local instance] hasGroupoid_Icc

/-- The unit interval, with its two charts into the half-line, is orientable: the chart at the
right end point gets the sign `-1`, since the coordinate change `t ↦ 1 - t` reverses the
orientation of the line. -/
theorem isOrientable_Icc : IsOrientableB (𝓡∂ 1) (Icc (0 : ℝ) 1) := by
  classical
  refine (isOrientable_iff_atlas (𝓡∂ 1)).2
    ⟨fun e _ => if e = IccRightChart (0 : ℝ) 1 then -1 else 1,
      fun _ _ _ _ => Eventually.of_forall fun _ => rfl, ?_⟩
  intro e he e' he' x hx
  simp only [atlas] at he he'
  have hflip : (0 : ℝ) < (((-1 : ℤˣ) : ℤ) : ℝ) * LinearMap.det flipAffine.linear := by
    rw [det_flipAffine_linear]
    norm_num
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · simp only [if_neg IccLeftChart_ne_IccRightChart, mul_one]
    exact isSignedAffineSelectionAt_symm_trans_self _ _ hx.1
  · simp only [if_neg IccLeftChart_ne_IccRightChart, if_true, one_mul]
    exact isSignedAffineSelectionAt_of_eventually_eq flipAffine hflip
      (eventually_IccLeftChart_symm_trans_IccRightChart (by simp [hx.1, hx.2]))
  · simp only [if_neg IccLeftChart_ne_IccRightChart, if_true, mul_one]
    exact isSignedAffineSelectionAt_of_eventually_eq flipAffine hflip
      (eventually_IccRightChart_symm_trans_IccLeftChart (by simp [hx.1, hx.2]))
  · simp only [if_true]
    have : ((-1 : ℤˣ) * -1) = 1 := by decide
    rw [this]
    exact isSignedAffineSelectionAt_symm_trans_self _ _ hx.1

end Interval

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [HasGroupoid M (plGroupoid I)]
  [TopologicalSpace N] [ChartedSpace H' N] [HasGroupoid N (plGroupoid J)]

attribute [local instance] hasGroupoid_prod hasGroupoid_Icc

/-- The product of two orientable piecewise-linear manifolds is orientable, for the product
model: a product chart gets the product of the signs of its factors. -/
theorem isOrientable_prod (hM : IsOrientableB I M) (hN : IsOrientableB J N) :
    IsOrientableB (I.prod J) (M × N) := by
  classical
  obtain ⟨σ, hσ1, hσ2⟩ := hM
  obtain ⟨τ, hτ1, hτ2⟩ := hN
  have hdec : ∀ c ∈ atlas (ModelProd H H') (M × N),
      ∃ p : OpenPartialHomeomorph M H × OpenPartialHomeomorph N H',
        p.1 ∈ atlas H M ∧ p.2 ∈ atlas H' N ∧ c = p.1.prod p.2 := by
    rintro c ⟨e, he, f, hf, rfl⟩
    exact ⟨(e, f), he, hf, rfl⟩
  choose d hd1 hd2 hd3 using hdec
  refine exists_sign_maximalAtlas_of_atlas (I.prod J)
    (fun c z => if h : c ∈ atlas (ModelProd H H') (M × N) then
      σ (d c h).1 z.1 * τ (d c h).2 z.2 else 1) ?_ ?_
  · rintro c hc ⟨x, y⟩ hxy
    have hxy' : (x, y) ∈ ((d c hc).1.prod (d c hc).2).source := by
      rw [← hd3 c hc]; exact hxy
    have hx := hσ1 _ ((plGroupoid I).subset_maximalAtlas (hd1 c hc)) x hxy'.1
    have hy := hτ1 _ ((plGroupoid J).subset_maximalAtlas (hd2 c hc)) y hxy'.2
    filter_upwards [hx.prod_nhds hy] with z hz
    simp only [dif_pos hc]
    rw [hz.1, hz.2]
  · rintro c hc c' hc' ⟨x, y⟩ hxy
    have hs : (x, y) ∈ ((d c hc).1.prod (d c hc).2).source := by
      rw [← hd3 c hc]; exact hxy.1
    have hs' : (x, y) ∈ ((d c' hc').1.prod (d c' hc').2).source := by
      rw [← hd3 c' hc']; exact hxy.2
    have h1 := hσ2 _ ((plGroupoid I).subset_maximalAtlas (hd1 c hc)) _
      ((plGroupoid I).subset_maximalAtlas (hd1 c' hc')) x ⟨hs.1, hs'.1⟩
    have h2 := hτ2 _ ((plGroupoid J).subset_maximalAtlas (hd2 c hc)) _
      ((plGroupoid J).subset_maximalAtlas (hd2 c' hc')) y ⟨hs.2, hs'.2⟩
    have key := signedSelection_prodMap I J h1 h2
    simp only [dif_pos hc, dif_pos hc']
    have hmul : σ (d c hc).1 x * τ (d c hc).2 y * (σ (d c' hc').1 x * τ (d c' hc').2 y) =
        σ (d c hc).1 x * σ (d c' hc').1 x * (τ (d c hc).2 y * τ (d c' hc').2 y) :=
      mul_mul_mul_comm _ _ _ _
    rw [hmul]
    have hcc : (c.symm ≫ₕ c' : OpenPartialHomeomorph _ _) =
        ((d c hc).1.symm ≫ₕ (d c' hc').1).prod ((d c hc).2.symm ≫ₕ (d c' hc').2) := by
      conv_lhs => rw [hd3 c hc, hd3 c' hc']
      rw [OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_trans]
    have hcx : c (x, y) = ((d c hc).1 x, (d c hc).2 y) := by
      conv_lhs => rw [hd3 c hc]
      rfl
    rw [hcc, hcx]
    exact key

/-- The slab `ℝ² × [0, 1]`, a 3-manifold with boundary, is orientable. -/
theorem isOrientable_euclideanSpace_two_prod_Icc :
    IsOrientableB ((𝓡 2).prod (𝓡∂ 1)) (EuclideanSpace ℝ (Fin 2) × Icc (0 : ℝ) 1) :=
  isOrientable_prod (isOrientable_model _) isOrientable_Icc

/-- The cube `[0, 1]³`, a compact 3-manifold with boundary, charted by the products of the charts
of the interval, is orientable. -/
theorem isOrientable_Icc_prod_Icc_prod_Icc :
    CompactSpace ((Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1) ∧
      IsOrientableB (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1))
        ((Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1) :=
  ⟨inferInstance,
    isOrientable_prod (isOrientable_prod isOrientable_Icc isOrientable_Icc) isOrientable_Icc⟩

/-- If the product of a piecewise-linear manifold `M` with a nonempty piecewise-linear manifold
is orientable, then `M` is orientable: restrict the signs to a slice `M × {y₀}`. -/
theorem isOrientable_of_isOrientable_prod [Nonempty N] (h : IsOrientableB (I.prod J) (M × N)) :
    IsOrientableB I M := by
  obtain ⟨σ, h1, h2⟩ := h
  obtain ⟨y₀⟩ := ‹Nonempty N›
  have hy₀ : y₀ ∈ (chartAt H' y₀).source := mem_chart_source H' y₀
  have hmem : ∀ e ∈ atlas H M,
      e.prod (chartAt H' y₀) ∈ (plGroupoid (I.prod J)).maximalAtlas (M × N) := fun e he =>
    (plGroupoid (I.prod J)).subset_maximalAtlas
      ⟨e, he, chartAt H' y₀, chart_mem_atlas H' y₀, rfl⟩
  refine exists_sign_maximalAtlas_of_atlas I
    (fun e x => σ (e.prod (chartAt H' y₀)) (x, y₀)) ?_ ?_
  · intro e he x hx
    have := h1 _ (hmem e he) (x, y₀) ⟨hx, hy₀⟩
    exact (Continuous.prodMk_left y₀).continuousAt.eventually this
  · intro e he e' he' x hx
    have hsel := h2 _ (hmem e he) _ (hmem e' he') (x, y₀) ⟨⟨hx.1, hy₀⟩, ⟨hx.2, hy₀⟩⟩
    have ha : e.symm ≫ₕ e' ∈ plGroupoid I := (plGroupoid I).compatible he he'
    have hxa : e x ∈ (e.symm ≫ₕ e').source := by
      simp [hx.1, hx.2]
    obtain ⟨ε, hε⟩ := exists_signedSelection_of_mem_plGroupoid ha hxa
    have hb : IsSignedAffineSelectionAt 1 J (J ∘ ((chartAt H' y₀).symm ≫ₕ chartAt H' y₀))
        (chartAt H' y₀ y₀) := isSignedAffineSelectionAt_symm_trans_self J _ hy₀
    have hprod := signedSelection_prodMap I J hε hb
    have hcc : ((e.prod (chartAt H' y₀)).symm ≫ₕ (e'.prod (chartAt H' y₀))) =
        (e.symm ≫ₕ e').prod ((chartAt H' y₀).symm ≫ₕ chartAt H' y₀) := by
      rw [OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_trans]
    rw [hcc] at hsel
    have hs : σ (e.prod (chartAt H' y₀)) (x, y₀) * σ (e'.prod (chartAt H' y₀)) (x, y₀) = ε := by
      have := sign_unique_of_selection (I.prod J) hsel hprod
      rwa [mul_one] at this
    simp only [hs]
    exact hε

end Product

section Moebius

open Manifold Manifold.MoebiusStrip

attribute [local instance] hasGroupoid_moebiusStrip

/-- The open Möbius strip, with its two charts, is not orientable: the two charts overlap in two
strips, and their coordinate change keeps the orientation on one and reverses it on the other. -/
theorem not_isOrientable_moebiusStrip : ¬ IsOrientableB 𝓘(ℝ, ℝ × ℝ) MoebiusStrip := by
  rintro ⟨σ, h1, h2⟩
  have hA : chartA ∈ (plGroupoid 𝓘(ℝ, ℝ × ℝ)).maximalAtlas MoebiusStrip :=
    (plGroupoid 𝓘(ℝ, ℝ × ℝ)).subset_maximalAtlas (mem_insert _ _)
  have hB : chartB ∈ (plGroupoid 𝓘(ℝ, ℝ × ℝ)).maximalAtlas MoebiusStrip :=
    (plGroupoid 𝓘(ℝ, ℝ × ℝ)).subset_maximalAtlas (mem_insert_of_mem _ rfl)
  have hcA : IsPreconnected chartA.target := by
    have h := (isPreconnected_Ioo (a := (0 : ℝ)) (b := 1)).prod
      (isPreconnected_univ (α := ℝ))
    have hset : chartA.target = Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
      ext q
      simp [chartA]
    rw [hset]
    exact h
  have hcB : IsPreconnected chartB.target := by
    have h := (isPreconnected_Ioo (a := (-(1 / 2) : ℝ)) (b := 1 / 2)).prod
      (isPreconnected_univ (α := ℝ))
    have hset : chartB.target = Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ (univ : Set ℝ) := by
      ext q
      simp [chartB]
    rw [hset]
    exact h
  -- two points of the core circle, one in each strip of the overlap
  have hv1 : (core (1 / 4)).1 = ((1 / 4 : ℝ), (0 : ℝ)) := core_val ⟨by norm_num, by norm_num⟩
  have hv2 : (core (3 / 4)).1 = ((3 / 4 : ℝ), (0 : ℝ)) := core_val ⟨by norm_num, by norm_num⟩
  have h1A : core (1 / 4) ∈ chartA.source := by
    change 0 < (core (1 / 4)).1.1
    rw [hv1]; norm_num
  have h2A : core (3 / 4) ∈ chartA.source := by
    change 0 < (core (3 / 4)).1.1
    rw [hv2]; norm_num
  have h1B : core (1 / 4) ∈ chartB.source := by
    change (core (1 / 4)).1.1 ≠ 1 / 2
    rw [hv1]; norm_num
  have h2B : core (3 / 4) ∈ chartB.source := by
    change (core (3 / 4)).1.1 ≠ 1 / 2
    rw [hv2]; norm_num
  have hσA := sign_eq_of_isPreconnected_target (h1 chartA hA) hcA h1A h2A
  have hσB := sign_eq_of_isPreconnected_target (h1 chartB hB) hcB h1B h2B
  -- near the first point the coordinate change is the identity
  have key1 := det_sign_of_isSignedAffineSelectionAt (h2 chartA hA chartB hB _ ⟨h1A, h1B⟩)
    (AffineMap.id ℝ (ℝ × ℝ)) (by
      have hpt : chartA (core (1 / 4)) = ((1 / 4 : ℝ), (0 : ℝ)) := hv1
      rw [hpt]
      filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
        (show ((1 / 4 : ℝ), (0 : ℝ)) ∈ Prod.fst ⁻¹' Ioo (-(1 / 2) : ℝ) (1 / 2) by
          constructor <;> norm_num)] with q hq
      have := (coordB_proj (m := 0) (q := q) (by
        constructor <;> simp <;> linarith [hq.1, hq.2])).2
      rw [glide_zero] at this
      exact this)
  -- near the second point it is the glide reflection
  have key2 := det_sign_of_isSignedAffineSelectionAt (h2 chartA hA chartB hB _ ⟨h2A, h2B⟩)
    glideDown (by
      have hpt : chartA (core (3 / 4)) = ((3 / 4 : ℝ), (0 : ℝ)) := hv2
      rw [hpt]
      filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
        (show ((3 / 4 : ℝ), (0 : ℝ)) ∈ Prod.fst ⁻¹' Ioo (1 / 2 : ℝ) (3 / 2) by
          constructor <;> norm_num)] with q hq
      have := (coordB_proj (m := 1) (q := q) (by
        constructor <;> push_cast <;> linarith [hq.1, hq.2])).2
      rw [← glideDown_apply] at this
      exact this)
  rw [← hσA, ← hσB, det_glideDown_linear] at key2
  have hid : LinearMap.det (AffineMap.id ℝ (ℝ × ℝ)).linear = 1 := LinearMap.det_id
  rw [hid] at key1
  linarith

attribute [local instance] hasGroupoid_prod

/-- The product of the open Möbius strip with the line is a 3-manifold that is not orientable. -/
theorem not_isOrientable_moebiusStrip_prod_real :
    ¬ IsOrientableB (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (MoebiusStrip × ℝ) := fun h =>
  not_isOrientable_moebiusStrip (isOrientable_of_isOrientable_prod h)

end Moebius

section Smooth

open Manifold Manifold.MoebiusStrip

attribute [local instance] hasGroupoid_moebiusStrip

/-- On a model space the piecewise-linear and the smooth notion of orientability agree: both
hold. -/
theorem isOrientable_model_iff_manifold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) :
    IsOrientableB I H ↔ Manifold.IsOrientableB I H :=
  ⟨fun _ => ⟨Manifold.Orientation.ofModel I (Module.finBasis ℝ E).orientation⟩,
    fun _ => isOrientable_model I⟩

/-- On the open Möbius strip the piecewise-linear and the smooth notion of orientability agree:
neither holds. -/
theorem isOrientable_moebiusStrip_iff_manifold :
    IsOrientableB 𝓘(ℝ, ℝ × ℝ) MoebiusStrip ↔ Manifold.IsOrientableB 𝓘(ℝ, ℝ × ℝ) MoebiusStrip :=
  ⟨fun h => (not_isOrientable_moebiusStrip h).elim,
    fun ⟨o⟩ => (not_exists_coherent_orientation ⟨o.toFun, o.locally_const⟩).elim⟩

end Smooth

section Simplices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A piecewise-linear manifold `M` modelled on `I : H → E` is orientable if and only if it can
be oriented in the sense of combinatorial manifolds.  A simplex of `M` is given in a chart `e` of
the piecewise-linear structure by `dim E + 1` affinely independent points `v` of `E` whose convex
hull lies in the image of the chart, and an orientation of it is an ordering of its vertices up
to even permutations.  The condition is that there are signs `o e v` of the ordered simplices,
`1` for the positive orderings, such that

* `o` changes by the sign of the permutation when the vertices are permuted;
* a simplex that is also a simplex of a second chart `e'`, the coordinate change being an affine
  map `T` on it, has the same sign in both charts;
* two simplices of one chart with the same first `dim E` vertices, whose last vertices lie
  strictly on opposite sides of the common facet, have opposite signs: the orientations that the
  two simplices induce on their common facet are opposite. -/
theorem isOrientable_iff_exists_simplex_orientation (I : ModelWithCorners ℝ E H)
    [HasGroupoid M (plGroupoid I)] :
    IsOrientableB I M ↔
    ∃ o : OpenPartialHomeomorph M H → (Fin (Module.finrank ℝ E + 1) → E) → ℤˣ,
      (∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ v : Fin (Module.finrank ℝ E + 1) → E,
        AffineIndependent ℝ v → convexHull ℝ (range v) ⊆ I '' e.target →
        ∀ π : Equiv.Perm (Fin (Module.finrank ℝ E + 1)),
          o e (v ∘ π) = Equiv.Perm.sign π * o e v) ∧
      (∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ e' ∈ (plGroupoid I).maximalAtlas M,
        ∀ v : Fin (Module.finrank ℝ E + 1) → E,
        AffineIndependent ℝ v → convexHull ℝ (range v) ⊆ I '' e.target →
        ∀ T : E →ᵃ[ℝ] E,
        (∀ p ∈ convexHull ℝ (range v),
          e.symm (I.symm p) ∈ e'.source ∧ I (e' (e.symm (I.symm p))) = T p) →
        o e' (T ∘ v) = o e v) ∧
      ∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ v w : Fin (Module.finrank ℝ E + 1) → E,
        AffineIndependent ℝ v → AffineIndependent ℝ w →
        convexHull ℝ (range v) ⊆ I '' e.target → convexHull ℝ (range w) ⊆ I '' e.target →
        (∀ i : Fin (Module.finrank ℝ E), v i.castSucc = w i.castSucc) →
        (affineSpan ℝ (range fun i : Fin (Module.finrank ℝ E) => v i.castSucc)).SOppSide
          (v (Fin.last (Module.finrank ℝ E))) (w (Fin.last (Module.finrank ℝ E))) →
        o e w = -o e v :=
  isOrientable_iff_exists_isSimplexOrientation I

end Simplices

end OrientableSanity

end PL
