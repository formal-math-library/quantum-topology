import Canon.PL.Subsurface
import Canon.PL.Map.Witnesses.HalfSpace
import Canon.Lemmas.PL.HalfSpaceAffine
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.HomotopyGroup.Sphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# An annulus in the boundary of the half-space and a disc spanning its core

Support for the tests of `PL.IsBoundarySubsurface` and of the loop theorem, in the closed
half-space `EuclideanHalfSpace 3`, a piecewise-linear 3-manifold whose boundary is the plane
`x₀ = 0`.

* `PL.boundaryAnnulus`: the open square annulus `1/2 < max |x₁| |x₂| < 2` of the boundary plane;
  it is a subsurface of the boundary (`PL.isBoundarySubsurface_boundaryAnnulus`).
* `PL.pyramidBoundary`: the boundary curve of the pyramid `PL.pyramid` over the square, as a map
  of the frontier of the square into the annulus; it is not null-homotopic in the annulus
  (`PL.not_nullhomotopic_pyramidBoundary`), because its angular coordinate is a homeomorphism
  onto the circle.
* `PL.exists_not_injective_fundamentalGroup_map_boundaryAnnulus`: the fundamental group of the
  annulus does not inject into that of the half-space.
* `PL.image_roundDisc_ne_halfPlane`: no piecewise-linear local homeomorphism of the half-space
  flattens the round unit disc of the boundary plane at a point of its rim.
-/

namespace PL

open Set Filter Topology Metric
open scoped Manifold

section Annulus

/-- The open square annulus `1/2 < max |x₁| |x₂| < 2` in the boundary plane `x₀ = 0` of the closed
half-space. -/
def boundaryAnnulus : Set (EuclideanHalfSpace 3) :=
  {x | x.1 0 = 0 ∧ 1 / 2 < max |x.1 1| |x.1 2| ∧ max |x.1 1| |x.1 2| < 2}

/-- The annulus lies in the boundary of the half-space. -/
theorem boundaryAnnulus_subset_boundary :
    boundaryAnnulus ⊆ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) :=
  fun x hx => (mem_boundary_halfSpace_iff x).mpr hx.1

/-- A coordinate is a continuous function on the closed half-space. -/
theorem continuous_halfSpace_coord (i : Fin 3) :
    Continuous fun x : EuclideanHalfSpace 3 => x.1 i :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

/-- The region `1/2 < max |x₁| |x₂| < 2` of the closed half-space is open. -/
theorem isOpen_annulusRegion :
    IsOpen {x : EuclideanHalfSpace 3 | 1 / 2 < max |x.1 1| |x.1 2| ∧ max |x.1 1| |x.1 2| < 2} := by
  have h : Continuous fun x : EuclideanHalfSpace 3 => max |x.1 1| |x.1 2| :=
    (continuous_halfSpace_coord 1).abs.max (continuous_halfSpace_coord 2).abs
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

/-- The annulus is a subsurface of the boundary of the half-space: the translation by three
units along the second coordinate axis, restricted to the region `1/2 < max |x₁| |x₂| < 2`, is a
flattening chart at each of its points. -/
theorem isBoundarySubsurface_boundaryAnnulus : IsBoundarySubsurface boundaryAnnulus := by
  intro p hp
  have hUo := isOpen_annulusRegion
  set U : Set (EuclideanHalfSpace 3) :=
    {x | 1 / 2 < max |x.1 1| |x.1 2| ∧ max |x.1 1| |x.1 2| < 2} with hU
  set φ : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 :=
    halfSpaceDiag (fun _ => 1) (EuclideanSpace.single 1 3) rfl (by simp) (by simp) with hφ
  have hφ0 : ∀ x, (φ x).1 0 = x.1 0 := fun x => by
    rw [hφ, halfSpaceDiag_apply]
    simp
  have hφ1 : ∀ x, (φ x).1 1 = x.1 1 + 3 := fun x => by
    rw [hφ, halfSpaceDiag_apply]
    simp
  refine ⟨φ.toOpenPartialHomeomorph.restr U,
    (plGroupoid (𝓡∂ 3)).mem_maximalAtlas_of_mem_groupoid
      (closedUnderRestriction' (halfSpaceDiag_mem_plGroupoid _ _ _ _ _) hUo),
    by
      rw [OpenPartialHomeomorph.restr_source, hUo.interior_eq]
      exact ⟨mem_univ _, hp.2⟩, ?_⟩
  ext y
  simp only [OpenPartialHomeomorph.restr_source, Homeomorph.toOpenPartialHomeomorph_source,
    univ_inter, hUo.interior_eq, OpenPartialHomeomorph.restr_target,
    Homeomorph.toOpenPartialHomeomorph_target, mem_image, mem_inter_iff, mem_preimage,
    mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hxF, hxU⟩, rfl⟩
    refine ⟨by simpa using hxU, ?_, ?_⟩
    · change (φ x).1 0 = 0
      rw [hφ0]
      exact hxF.1
    · change 0 ≤ (φ x).1 1
      rw [hφ1]
      have h1 : |x.1 1| < 2 := lt_of_le_of_lt (le_max_left _ _) hxU.2
      linarith [(abs_lt.mp h1).1]
  · rintro ⟨hyU, hy0, -⟩
    have hyU' : φ.symm y ∈ U := by simpa using hyU
    refine ⟨φ.symm y, ⟨⟨?_, hyU'⟩, hyU'⟩, by simp⟩
    have h := hφ0 (φ.symm y)
    rw [φ.apply_symm_apply] at h
    rw [← h]
    exact hy0

/-- On the frontier of the square the larger of the two absolute values of the coordinates is
one. -/
theorem max_abs_eq_one_of_mem_frontier {p : Fin 2 → ℝ}
    (hp : p ∈ frontier (Icc (-1 : Fin 2 → ℝ) 1)) : max |p 0| |p 1| = 1 := by
  obtain ⟨hc, i, hi⟩ := mem_frontier_cube_iff.mp hp
  apply le_antisymm (max_le (abs_le_one_of_mem_cube hc 0) (abs_le_one_of_mem_cube hc 1))
  fin_cases i
  · exact hi ▸ le_max_left _ _
  · exact hi ▸ le_max_right _ _

/-- The pyramid sends the frontier of the square into the annulus. -/
theorem pyramid_mem_boundaryAnnulus (p : Icc (-1 : Fin 2 → ℝ) 1)
    (hp : (p : Fin 2 → ℝ) ∈ frontier (Icc (-1 : Fin 2 → ℝ) 1)) : pyramid p ∈ boundaryAnnulus := by
  have hm := max_abs_eq_one_of_mem_frontier hp
  change (pyramid p).1 0 = 0 ∧ 1 / 2 < max |(pyramid p).1 1| |(pyramid p).1 2| ∧
    max |(pyramid p).1 1| |(pyramid p).1 2| < 2
  rw [pyramid_val, vec3_zero, vec3_one, vec3_two, hm]
  norm_num

/-- The boundary curve of the pyramid, as a map of the frontier of the square into the annulus. -/
noncomputable def pyramidBoundary :
    C({p : Icc (-1 : Fin 2 → ℝ) 1 // (p : Fin 2 → ℝ) ∈ frontier (Icc (-1 : Fin 2 → ℝ) 1)},
      boundaryAnnulus) where
  toFun p := ⟨pyramid p.1, pyramid_mem_boundaryAnnulus p.1 p.2⟩
  continuous_toFun := (pyramid.continuous.comp continuous_subtype_val).subtype_mk _

/-- As a point of the half-space, the value of `pyramidBoundary` is that of the pyramid. -/
theorem pyramidBoundary_val
    (p : {p : Icc (-1 : Fin 2 → ℝ) 1 // (p : Fin 2 → ℝ) ∈ frontier (Icc (-1 : Fin 2 → ℝ) 1)}) :
    (pyramidBoundary p : EuclideanHalfSpace 3) = pyramid p.1 := rfl

/-- The point `(a, b)` of the Euclidean plane. -/
noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

/-- The first coordinate of the point `(a, b)` is `a`. -/
theorem vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl

/-- The second coordinate of the point `(a, b)` is `b`. -/
theorem vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

/-- The point `(x₁, x₂)` of the plane read off a point `(0, x₁, x₂)` of the annulus is not zero. -/
theorem annulus_plane_ne_zero (x : boundaryAnnulus) :
    vec2 (x.1.1 1) (x.1.1 2) ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  have h0 : vec2 (x.1.1 1) (x.1.1 2) = 0 := h
  have h1 : x.1.1 1 = 0 := by
    simpa [vec2_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
  have h2 : x.1.1 2 = 0 := by
    simpa [vec2_one] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
  have h3 := x.2.2.1
  rw [h1, h2] at h3
  norm_num at h3

/-- The angular coordinate of the annulus: the projection `(0, x₁, x₂) ↦ (x₁, x₂) / |(x₁, x₂)|`
onto the unit circle. -/
noncomputable def annulusToCircle :
    C(boundaryAnnulus, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  Brouwer.complZeroToSphere.comp
    ⟨fun x => ⟨vec2 (x.1.1 1) (x.1.1 2), annulus_plane_ne_zero x⟩, by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
      fin_cases i
      · exact (continuous_halfSpace_coord 1).comp continuous_subtype_val
      · exact (continuous_halfSpace_coord 2).comp continuous_subtype_val⟩

/-- A point of the unit circle of the Euclidean plane is not zero. -/
theorem circle_ne_zero (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (v : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h
  have := mem_sphere_zero_iff_norm.mp v.2
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- The larger of the absolute values of the two coordinates of a point of the unit circle is
positive. -/
theorem circle_max_pos (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    0 < max |v.1 0| |v.1 1| := by
  by_contra h
  refine circle_ne_zero v ?_
  have h0 : |v.1 0| ≤ 0 := (le_max_left _ _).trans (not_lt.mp h)
  have h1 : |v.1 1| ≤ 0 := (le_max_right _ _).trans (not_lt.mp h)
  ext i
  fin_cases i
  · simpa using abs_nonpos_iff.mp h0
  · simpa using abs_nonpos_iff.mp h1

/-- A point `v` of the unit circle, divided by the larger of the absolute values of its two
coordinates, lies on the frontier of the square `[-1, 1]²`. -/
theorem circleToSquare_mem (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (fun i => (max |v.1 0| |v.1 1|)⁻¹ * v.1 i) ∈ frontier (Icc (-1 : Fin 2 → ℝ) 1) := by
  have hm := circle_max_pos v
  have habs : ∀ i, |(max |v.1 0| |v.1 1|)⁻¹ * v.1 i| = (max |v.1 0| |v.1 1|)⁻¹ * |v.1 i| :=
    fun i => by rw [abs_mul, abs_of_pos (inv_pos.mpr hm)]
  have hle : ∀ i, |v.1 i| ≤ max |v.1 0| |v.1 1| := fun i => by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [mem_frontier_cube_iff]
  constructor
  · have h : ∀ i, |(max |v.1 0| |v.1 1|)⁻¹ * v.1 i| ≤ 1 := fun i => by
      rw [habs, inv_mul_le_iff₀ hm, mul_one]
      exact hle i
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩
  · rcases max_choice |v.1 0| |v.1 1| with h | h
    · refine ⟨0, ?_⟩
      rw [habs]
      exact (congrArg (fun t => (max |v.1 0| |v.1 1|)⁻¹ * t) h.symm).trans
        (inv_mul_cancel₀ hm.ne')
    · refine ⟨1, ?_⟩
      rw [habs]
      exact (congrArg (fun t => (max |v.1 0| |v.1 1|)⁻¹ * t) h.symm).trans
        (inv_mul_cancel₀ hm.ne')

/-- Central projection of the unit circle onto the frontier of the square `[-1, 1]²`. -/
noncomputable def circleToSquare : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    {p : Icc (-1 : Fin 2 → ℝ) 1 // (p : Fin 2 → ℝ) ∈ frontier (Icc (-1 : Fin 2 → ℝ) 1)}) where
  toFun v := ⟨⟨fun i => (max |v.1 0| |v.1 1|)⁻¹ * v.1 i,
    frontier_subset_closure.trans isClosed_Icc.closure_subset (circleToSquare_mem v)⟩,
    circleToSquare_mem v⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    have hc : ∀ j : Fin 2, Continuous fun v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => v.1 j :=
      fun j => (EuclideanSpace.proj j).continuous.comp continuous_subtype_val
    exact (((hc 0).abs.max (hc 1).abs).inv₀ fun v => (circle_max_pos v).ne').mul (hc i)

/-- Going around the square and reading the angular coordinate of the boundary curve of the
pyramid gives back the point of the circle. -/
theorem annulusToCircle_pyramidBoundary_circleToSquare
    (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    annulusToCircle (pyramidBoundary (circleToSquare v)) = v := by
  have hm := circle_max_pos v
  have hv : ‖(v : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have h1 : vec2 ((pyramidBoundary (circleToSquare v)).1.1 1)
      ((pyramidBoundary (circleToSquare v)).1.1 2) =
      (max |v.1 0| |v.1 1|)⁻¹ • (v : EuclideanSpace ℝ (Fin 2)) := by
    rw [pyramidBoundary_val, pyramid_val, vec3_one, vec3_two]
    ext i
    fin_cases i <;> simp [circleToSquare, vec2]
  refine Subtype.ext ?_
  change ‖vec2 ((pyramidBoundary (circleToSquare v)).1.1 1)
      ((pyramidBoundary (circleToSquare v)).1.1 2)‖⁻¹ •
    vec2 ((pyramidBoundary (circleToSquare v)).1.1 1)
      ((pyramidBoundary (circleToSquare v)).1.1 2) = v
  rw [h1, norm_smul, hv, mul_one, norm_inv, Real.norm_of_nonneg hm.le, inv_inv, smul_smul,
    mul_inv_cancel₀ hm.ne', one_smul]

/-- The boundary curve of the pyramid, parametrised by the circle, is not null-homotopic in the
annulus. -/
theorem not_nullhomotopic_pyramidBoundary_comp :
    ¬ (pyramidBoundary.comp circleToSquare).Nullhomotopic :=
  Brouwer.not_nullhomotopic_of_leftInverse _ annulusToCircle
    annulusToCircle_pyramidBoundary_circleToSquare

/-- The boundary curve of the pyramid is not null-homotopic in the annulus. -/
theorem not_nullhomotopic_pyramidBoundary : ¬ pyramidBoundary.Nullhomotopic := fun h =>
  not_nullhomotopic_pyramidBoundary_comp (h.comp_left circleToSquare)

/-- The closed half-space is contractible. -/
theorem contractibleSpace_euclideanHalfSpace_three : ContractibleSpace (EuclideanHalfSpace 3) :=
  (EuclideanHalfSpace.convex (n := 3)).contractibleSpace ⟨0, by simp⟩

/-- The inclusion of the annulus into the half-space is not injective on fundamental groups, at
some base point: the fundamental group of the annulus is not trivial, that of the half-space
is. -/
theorem exists_not_injective_fundamentalGroup_map_boundaryAnnulus :
    ∃ x : boundaryAnnulus, ¬ Function.Injective
      (FundamentalGroup.map ((ContinuousMap.id (EuclideanHalfSpace 3)).restrict boundaryAnnulus)
        x) := by
  refine ⟨(pyramidBoundary.comp circleToSquare) (SphereCollapse.northPole 1), fun hinj => ?_⟩
  have h1 := EuclideanSpace.not_subsingleton_homotopyGroup_of_not_nullhomotopic (k := 1)
    one_pos (pyramidBoundary.comp circleToSquare) not_nullhomotopic_pyramidBoundary_comp
  apply h1
  have : ContractibleSpace (EuclideanHalfSpace 3) := contractibleSpace_euclideanHalfSpace_three
  have h2 : Subsingleton (FundamentalGroup boundaryAnnulus
      ((pyramidBoundary.comp circleToSquare) (SphereCollapse.northPole 1))) :=
    ⟨fun a b => hinj (Subsingleton.elim _ _)⟩
  exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton

end Annulus

section RoundDisc

/-- The point of the half-space obtained from `y` by the translation by the vector `(0, a, b)` of
the boundary plane. -/
noncomputable def slidePlane (y : EuclideanHalfSpace 3) (a b : ℝ) : EuclideanHalfSpace 3 :=
  ⟨y.1 + vec3 0 a b, by
    have := y.2
    simpa [vec3_zero] using this⟩

/-- The first coordinate of the translated point. -/
theorem slidePlane_apply_zero (y : EuclideanHalfSpace 3) (a b : ℝ) :
    (slidePlane y a b).1 0 = y.1 0 :=
  add_zero _

/-- The second coordinate of the translated point. -/
theorem slidePlane_apply_one (y : EuclideanHalfSpace 3) (a b : ℝ) :
    (slidePlane y a b).1 1 = y.1 1 + a :=
  rfl

/-- The third coordinate of the translated point. -/
theorem slidePlane_apply_two (y : EuclideanHalfSpace 3) (a b : ℝ) :
    (slidePlane y a b).1 2 = y.1 2 + b :=
  rfl

/-- The translation by the zero vector does nothing. -/
theorem slidePlane_zero (y : EuclideanHalfSpace 3) : slidePlane y 0 0 = y := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact slidePlane_apply_zero y 0 0
  · exact (slidePlane_apply_one y 0 0).trans (add_zero _)
  · exact (slidePlane_apply_two y 0 0).trans (add_zero _)

/-- The translated point depends continuously on the vector. -/
theorem continuous_slidePlane {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (y : EuclideanHalfSpace 3) :
    Continuous fun x => slidePlane y (a x) (b x) :=
  Continuous.subtype_mk (continuous_const.add (continuous_vec3 continuous_const ha hb)) _

/-- **No piecewise-linear chart flattens a round disc at its rim.**  Let `e` be a piecewise-linear
local homeomorphism of the closed half-space whose domain contains the point `(0, 1, 0)` of the
unit circle of the boundary plane.  Then `e` does not map the part of the round unit disc
`x 0 = 0`, `x 1 ^ 2 + x 2 ^ 2 ≤ 1` in its domain onto the part of its range in the closed
half-plane `x 0 = 0`, `0 ≤ x 1`.

The inverse of such a map would carry a segment of the line `x 0 = x 1 = 0` injectively into the
unit circle, and as a selection among finitely many affine maps it would carry infinitely many
points of the segment by one affine map; but the affine image of a line meets the circle in at
most two points, unless it is a single point. -/
theorem image_roundDisc_ne_halfPlane
    {e : OpenPartialHomeomorph (EuclideanHalfSpace 3) (EuclideanHalfSpace 3)}
    (he : e ∈ plGroupoid (𝓡∂ 3)) {p : EuclideanHalfSpace 3} (hp : p ∈ e.source)
    (hp0 : p.1 0 = 0) (hp1 : p.1 1 = 1) (hp2 : p.1 2 = 0) :
    e '' ({x | x.1 0 = 0 ∧ x.1 1 ^ 2 + x.1 2 ^ 2 ≤ 1} ∩ e.source) ≠
      e.target ∩ {y | y.1 0 = 0 ∧ 0 ≤ y.1 1} := by
  intro hFe
  -- membership in the disc is read in the chart
  have hiff : ∀ x ∈ e.source, (x.1 0 = 0 ∧ x.1 1 ^ 2 + x.1 2 ^ 2 ≤ 1) ↔
      ((e x).1 0 = 0 ∧ 0 ≤ (e x).1 1) := by
    intro x hx
    constructor
    · intro hxD
      have h : e x ∈ e.target ∩ {y | y.1 0 = 0 ∧ 0 ≤ y.1 1} :=
        hFe ▸ mem_image_of_mem e ⟨hxD, hx⟩
      exact h.2
    · intro hex
      have h : e x ∈ e '' ({x | x.1 0 = 0 ∧ x.1 1 ^ 2 + x.1 2 ^ 2 ≤ 1} ∩ e.source) :=
        hFe ▸ ⟨e.map_source hx, hex⟩
      obtain ⟨x', ⟨hx'D, hx's⟩, hx'⟩ := h
      rw [← e.injOn hx's hx hx']
      exact hx'D
  -- the chart preserves the boundary plane
  have hbd : ∀ x ∈ e.source, (e x).1 0 = 0 ↔ x.1 0 = 0 := by
    intro x hx
    have h := Brouwer.halfSpace_coord_eq_zero_iff e (OpenPartialHomeomorph.refl _) hx (mem_univ x)
    simpa using h
  have hcoord := continuous_halfSpace_coord
  have hslide : ∀ y : EuclideanHalfSpace 3, Continuous fun s : ℝ => slidePlane y s 0 :=
    fun y => continuous_slidePlane continuous_id continuous_const y
  -- the image of the rim point lies on the line `x 0 = x 1 = 0`
  have hqt : e p ∈ e.target := e.map_source hp
  have hqP := (hiff p hp).1 ⟨hp0, by rw [hp1, hp2]; norm_num⟩
  have hq1 : (e p).1 1 = 0 := by
    refine le_antisymm ?_ hqP.2
    have h1 : ContinuousAt (fun s : ℝ => e (slidePlane p s 0)) 0 := by
      refine ContinuousAt.comp ?_ (hslide p).continuousAt
      rw [slidePlane_zero]
      exact e.continuousAt hp
    have hcont : ContinuousAt (fun s : ℝ => (e (slidePlane p s 0)).1 1) 0 :=
      (hcoord 1).continuousAt.comp h1
    have hsrc : ∀ᶠ s in 𝓝 (0 : ℝ), slidePlane p s 0 ∈ e.source := by
      refine (hslide p).continuousAt.eventually ?_
      simp only [slidePlane_zero]
      exact e.open_source.mem_nhds hp
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (e (slidePlane p s 0)).1 1 ≤ 0 := by
      filter_upwards [hsrc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0
      have hs0' : 0 < s := hs0
      have h0 : (e (slidePlane p s 0)).1 0 = 0 :=
        (hbd _ hs).2 (by rw [slidePlane_apply_zero, hp0])
      by_contra hge
      have hD := ((hiff _ hs).2 ⟨h0, (not_le.1 hge).le⟩).2
      rw [slidePlane_apply_one, slidePlane_apply_two, hp1, hp2] at hD
      nlinarith
    have h2 := le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
    rwa [slidePlane_zero] at h2
  -- the inverse chart maps the line `x 0 = x 1 = 0` into the unit circle
  have hedge : ∀ y ∈ e.target, y.1 0 = 0 → y.1 1 = 0 →
      (e.symm y).1 0 = 0 ∧ (e.symm y).1 1 ^ 2 + (e.symm y).1 2 ^ 2 = 1 := by
    intro y hy hy0 hy1
    have hgy : e.symm y ∈ e.source := e.map_target hy
    have hgD := (hiff _ hgy).2 (by rw [e.right_inv hy]; exact ⟨hy0, hy1.ge⟩)
    refine ⟨hgD.1, le_antisymm hgD.2 ?_⟩
    have h1 : ContinuousAt (fun s : ℝ => e.symm (slidePlane y s 0)) 0 := by
      refine ContinuousAt.comp ?_ (hslide y).continuousAt
      rw [slidePlane_zero]
      exact e.symm.continuousAt hy
    have hcont : ContinuousAt (fun s : ℝ => (e.symm (slidePlane y s 0)).1 1 ^ 2 +
        (e.symm (slidePlane y s 0)).1 2 ^ 2) 0 :=
      (((hcoord 1).continuousAt.comp h1).pow 2).add (((hcoord 2).continuousAt.comp h1).pow 2)
    have htgt : ∀ᶠ s in 𝓝 (0 : ℝ), slidePlane y s 0 ∈ e.target := by
      refine (hslide y).continuousAt.eventually ?_
      simp only [slidePlane_zero]
      exact e.open_target.mem_nhds hy
    have hev : ∀ᶠ s in 𝓝[<] (0 : ℝ), 1 ≤ (e.symm (slidePlane y s 0)).1 1 ^ 2 +
        (e.symm (slidePlane y s 0)).1 2 ^ 2 := by
      filter_upwards [htgt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0
      have hs0' : s < 0 := hs0
      have hgz : e.symm (slidePlane y s 0) ∈ e.source := e.map_target hs
      have hg0 : (e.symm (slidePlane y s 0)).1 0 = 0 :=
        (hbd _ hgz).1 (by rw [e.right_inv hs, slidePlane_apply_zero, hy0])
      by_contra hlt
      have hP := ((hiff _ hgz).1 ⟨hg0, (not_le.1 hlt).le⟩).2
      rw [e.right_inv hs, slidePlane_apply_one, hy1] at hP
      linarith
    have h2 := ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
    rwa [slidePlane_zero] at h2
  -- near `e p` the inverse chart is a selection among finitely many affine maps
  obtain ⟨u, hu, A, hA⟩ := he.2 (e p) hqt
  have hline : ∀ᶠ t in 𝓝 (0 : ℝ), slidePlane (e p) 0 t ∈ e.target ∩ u := by
    refine (continuous_slidePlane continuous_const continuous_id (e p)).continuousAt.eventually ?_
    simp only [id_eq, slidePlane_zero]
    exact inter_mem (e.open_target.mem_nhds hqt) hu
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hline
  have hmemI : ∀ t ∈ Ioo (0 : ℝ) δ, slidePlane (e p) 0 t ∈ e.target ∩ u := by
    intro t ht
    exact hδ' (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2)
  -- one affine map serves infinitely many points of the line
  obtain ⟨a, -, hinf⟩ : ∃ a ∈ A, {t | t ∈ Ioo (0 : ℝ) δ ∧
      (e.symm (slidePlane (e p) 0 t)).1 = a (slidePlane (e p) 0 t).1}.Infinite := by
    by_contra hcon
    refine Ioo_infinite hδ (((A.finite_toSet).biUnion fun a ha =>
      Set.not_infinite.1 fun hi => hcon ⟨a, ha, hi⟩).subset ?_)
    intro t ht
    obtain ⟨a, ha, hfa⟩ := hA _ (hmemI t ht).2
    exact mem_iUnion₂.2 ⟨a, ha, ht, hfa⟩
  obtain ⟨T, hTsub, hTcard⟩ := hinf.exists_subset_card_eq 3
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.1 hTcard
  -- along the line this affine map is `t ↦ c + t • v`
  obtain ⟨c, hc⟩ : ∃ c, c = a (e p).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = a.linear (vec3 0 0 1) := ⟨_, rfl⟩
  have hval : ∀ t, a (slidePlane (e p) 0 t).1 = c + t • v := by
    intro t
    have h3 : vec3 0 0 t = t • vec3 0 0 1 := by
      ext i
      fin_cases i <;> simp [vec3]
    change a ((e p).1 + vec3 0 0 t) = _
    rw [h3, add_comm, ← vadd_eq_add, a.map_vadd, map_smul, vadd_eq_add, add_comm, hc, hv]
  have hpt : ∀ t ∈ ({t₁, t₂, t₃} : Finset ℝ), c 0 + t * v 0 = 0 ∧
      (c 1 + t * v 1) ^ 2 + (c 2 + t * v 2) ^ 2 = 1 := by
    intro t ht
    obtain ⟨htI, hta⟩ := hTsub ht
    have h := hedge _ (hmemI t htI).1 (by rw [slidePlane_apply_zero, hqP.1])
      (by rw [slidePlane_apply_one, hq1, add_zero])
    rw [hta, hval] at h
    simpa using h
  have e1 := hpt t₁ (by simp)
  have e2 := hpt t₂ (by simp)
  have e3 := hpt t₃ (by simp)
  -- three points of the line on the circle: the direction `v` vanishes
  have hv0 : v 0 = 0 := by
    have h : (t₁ - t₂) * v 0 = 0 := by linear_combination e1.1 - e2.1
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h12)
  have hv12 : v 1 ^ 2 + v 2 ^ 2 = 0 := by
    have r12 : (t₁ - t₂) * ((v 1 ^ 2 + v 2 ^ 2) * (t₁ + t₂) + 2 * (c 1 * v 1 + c 2 * v 2)) = 0 := by
      linear_combination e1.2 - e2.2
    have r13 : (t₁ - t₃) * ((v 1 ^ 2 + v 2 ^ 2) * (t₁ + t₃) + 2 * (c 1 * v 1 + c 2 * v 2)) = 0 := by
      linear_combination e1.2 - e3.2
    have s12 := (mul_eq_zero.1 r12).resolve_left (sub_ne_zero.2 h12)
    have s13 := (mul_eq_zero.1 r13).resolve_left (sub_ne_zero.2 h13)
    have h : (v 1 ^ 2 + v 2 ^ 2) * (t₂ - t₃) = 0 := by linear_combination s12 - s13
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 h23)
  have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  have hvz : v = 0 := by
    ext i
    fin_cases i
    · simpa using hv0
    · simpa using hv1
    · simpa using hv2
  -- two different points of the line with the same image
  obtain ⟨ht₁I, ht₁a⟩ := hTsub (show t₁ ∈ (({t₁, t₂, t₃} : Finset ℝ) : Set ℝ) by simp)
  obtain ⟨ht₂I, ht₂a⟩ := hTsub (show t₂ ∈ (({t₁, t₂, t₃} : Finset ℝ) : Set ℝ) by simp)
  have heq : e.symm (slidePlane (e p) 0 t₁) = e.symm (slidePlane (e p) 0 t₂) := by
    apply Subtype.ext
    rw [ht₁a, ht₂a, hval, hval, hvz]
    simp
  have h := e.symm.injOn (hmemI t₁ ht₁I).1 (hmemI t₂ ht₂I).1 heq
  have h' := congrArg (fun y : EuclideanHalfSpace 3 => y.1 2) h
  simp only [slidePlane_apply_two] at h'
  exact h12 (by linarith)

end RoundDisc

end PL
