/-
Tests for subsurfaces of the boundary of a piecewise-linear 3-manifold.
-/
import Canon.PL.Subsurface
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.PL.HalfSpaceAffine
import Canon.PL.Subsurface.Witnesses.Annulus
import Canon.PL.Subsurface.Witnesses.Square
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Tests for `PL.IsBoundarySubsurface`

In the closed half-space `EuclideanHalfSpace 3`, whose boundary is the plane `x 0 = 0`:

* the closed half-plane `x 0 = 0`, `0 ≤ x 1`, the whole boundary plane and the strip
  `0 ≤ x 1 ≤ 1` of the boundary plane are subsurfaces of the boundary;
* the closed square `|x 1| ≤ 1`, `|x 2| ≤ 1` of the boundary plane is a compact subsurface of the
  boundary with four corners;
* a single point is not, the half-space itself is not, and the round unit disc of the boundary
  plane is not: its rim is not piecewise linear;
* the part of a subsurface in an open set is a subsurface, a subsurface has empty interior in the
  3-manifold, and it lies in the boundary of the 3-manifold;
* the whole boundary of every piecewise-linear 3-manifold is a subsurface of the boundary, and so
  is each part of it cut out by an open set.
-/

namespace PL

namespace SubsurfaceSanity

open Set Filter Topology
open scoped Manifold

/-- A criterion with explicit charts on the half-space: `F` is a subsurface of the boundary as
soon as near each of its points some piecewise-linear homeomorphism `φ` of the half-space
carries `F` to the closed half-plane `x 0 = 0`, `0 ≤ x 1`. -/
theorem isBoundarySubsurface_of_forall_exists {F : Set (EuclideanHalfSpace 3)}
    (h : ∀ p ∈ F, ∃ (φ : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3)
      (U : Set (EuclideanHalfSpace 3)), φ.toOpenPartialHomeomorph ∈ plGroupoid (𝓡∂ 3) ∧
        IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, x ∈ F ↔ ((φ x).1 0 = 0 ∧ 0 ≤ (φ x).1 1)) :
    IsBoundarySubsurface F := by
  intro p hp
  obtain ⟨φ, U, hφ, hU, hpU, hF⟩ := h p hp
  refine ⟨φ.toOpenPartialHomeomorph.restr U,
    (plGroupoid (𝓡∂ 3)).mem_maximalAtlas_of_mem_groupoid (closedUnderRestriction' hφ hU),
    by simpa [hU.interior_eq] using hpU, ?_⟩
  ext y
  simp only [OpenPartialHomeomorph.restr_source, Homeomorph.toOpenPartialHomeomorph_source,
    univ_inter, hU.interior_eq, OpenPartialHomeomorph.restr_target,
    Homeomorph.toOpenPartialHomeomorph_target, mem_image, mem_inter_iff, mem_preimage,
    mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hxF, hxU⟩, rfl⟩
    refine ⟨?_, (hF x hxU).1 hxF⟩
    simpa using hxU
  · rintro ⟨hyU, hy⟩
    have hyU' : φ.symm y ∈ U := by simpa using hyU
    refine ⟨φ.symm y, ⟨(hF _ hyU').2 ?_, hyU'⟩, ?_⟩
    · simpa using hy
    · simp


/-- The translation of the half-space by `c` along the second coordinate axis, which lies in the
boundary plane. -/
noncomputable def shiftOne (c : ℝ) : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 :=
  halfSpaceDiag (fun _ => 1) (EuclideanSpace.single 1 c) rfl (by simp) (by simp)

/-- The coordinates of a translated point. -/
theorem shiftOne_apply (c : ℝ) (x : EuclideanHalfSpace 3) (i : Fin 3) :
    (shiftOne c x).1 i = x.1 i + if i = 1 then c else 0 := by
  rw [shiftOne, halfSpaceDiag_apply]
  by_cases h : i = 1 <;> simp [h]

/-- The reflection `x 1 ↦ 1 - x 1` of the half-space. -/
noncomputable def flipOne : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 :=
  halfSpaceDiag (fun i => if i = 1 then -1 else 1) (EuclideanSpace.single 1 1) (by simp)
    (by simp) (fun i => by by_cases h : i = 1 <;> simp [h])

/-- The coordinates of a reflected point. -/
theorem flipOne_apply_zero (x : EuclideanHalfSpace 3) : (flipOne x).1 0 = x.1 0 := by
  rw [flipOne, halfSpaceDiag_apply]
  simp

/-- The reflected coordinate. -/
theorem flipOne_apply_one (x : EuclideanHalfSpace 3) : (flipOne x).1 1 = 1 - x.1 1 := by
  rw [flipOne, halfSpaceDiag_apply]
  simp
  ring

/-- The closed half-plane `x 0 = 0`, `0 ≤ x 1` in the boundary of the half-space is a subsurface
of the boundary, with the line `x 0 = x 1 = 0` as its boundary. -/
theorem isBoundarySubsurface_halfPlane :
    IsBoundarySubsurface {x : EuclideanHalfSpace 3 | x.1 0 = 0 ∧ 0 ≤ x.1 1} :=
  isBoundarySubsurface_of_forall_exists fun p _ =>
    ⟨Homeomorph.refl _, univ, (plGroupoid (𝓡∂ 3)).id_mem, isOpen_univ, mem_univ p,
      fun _ _ => Iff.rfl⟩

/-- The whole boundary plane `x 0 = 0` of the half-space is a subsurface of the boundary: near a
point, a translation along the plane moves it into the open half-plane `0 < x 1`. -/
theorem isBoundarySubsurface_boundaryPlane :
    IsBoundarySubsurface {x : EuclideanHalfSpace 3 | x.1 0 = 0} := by
  refine isBoundarySubsurface_of_forall_exists fun p _ =>
    ⟨shiftOne (1 - p.1 1), {x | 0 < x.1 1 + (1 - p.1 1)}, halfSpaceDiag_mem_plGroupoid _ _ _ _ _,
      ?_, ?_, fun x hx => ?_⟩
  · exact isOpen_lt continuous_const (by fun_prop)
  · change 0 < p.1 1 + (1 - p.1 1)
    norm_num
  · have hx' : 0 < x.1 1 + (1 - p.1 1) := hx
    rw [shiftOne_apply, shiftOne_apply]
    simp only [if_true]
    constructor
    · intro h
      refine ⟨by simpa using h, hx'.le⟩
    · rintro ⟨h, -⟩
      simpa using h

/-- The boundary of the half-space, as a manifold with boundary, is the plane `x 0 = 0`. -/
theorem boundary_euclideanHalfSpace_three :
    (𝓡∂ 3).boundary (EuclideanHalfSpace 3) = {x : EuclideanHalfSpace 3 | x.1 0 = 0} := by
  ext x
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq, mem_ofPred_eq]
  have h1 : extChartAt (𝓡∂ 3) x x = x.1 := by
    simp [extChartAt]
    rfl
  rw [h1]
  exact eq_comm

/-- The whole boundary of the half-space is a subsurface of the boundary. -/
theorem isBoundarySubsurface_boundary :
    IsBoundarySubsurface ((𝓡∂ 3).boundary (EuclideanHalfSpace 3)) := by
  rw [boundary_euclideanHalfSpace_three]
  exact isBoundarySubsurface_boundaryPlane

/-- The strip `x 0 = 0`, `0 ≤ x 1 ≤ 1` in the boundary of the half-space is a subsurface of the
boundary with two boundary lines; near the line `x 1 = 1` it is flattened by the reflection
`x 1 ↦ 1 - x 1`. -/
theorem isBoundarySubsurface_strip :
    IsBoundarySubsurface {x : EuclideanHalfSpace 3 | x.1 0 = 0 ∧ 0 ≤ x.1 1 ∧ x.1 1 ≤ 1} := by
  refine isBoundarySubsurface_of_forall_exists fun p hp => ?_
  by_cases h1 : p.1 1 < 1
  · refine ⟨Homeomorph.refl _, {x | x.1 1 < 1}, (plGroupoid (𝓡∂ 3)).id_mem,
      isOpen_lt (by fun_prop) continuous_const, h1, fun x hx => ?_⟩
    have hx' : x.1 1 < 1 := hx
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hx'.le⟩⟩
  · refine ⟨flipOne, {x | 0 < x.1 1}, halfSpaceDiag_mem_plGroupoid _ _ _ _ _,
      isOpen_lt continuous_const (by fun_prop), ?_, fun x hx => ?_⟩
    · change 0 < p.1 1
      linarith
    · have hx' : 0 < x.1 1 := hx
      rw [flipOne_apply_zero, flipOne_apply_one]
      exact ⟨fun h => ⟨h.1, by linarith [h.2.2]⟩, fun h => ⟨h.1, hx'.le, by linarith [h.2]⟩⟩

/-- The closed square `x 0 = 0`, `|x 1| ≤ 1`, `|x 2| ≤ 1` of the boundary plane is a compact
subsurface of the boundary with four corners.  The chart used near a corner is piecewise linear
with two affine pieces: it folds the quadrant of the boundary plane at the corner onto a
half-plane. -/
theorem isBoundarySubsurface_square :
    IsCompact {x : EuclideanHalfSpace 3 | x.1 0 = 0 ∧ |x.1 1| ≤ 1 ∧ |x.1 2| ≤ 1} ∧
      IsBoundarySubsurface {x : EuclideanHalfSpace 3 | x.1 0 = 0 ∧ |x.1 1| ≤ 1 ∧ |x.1 2| ≤ 1} := by
  constructor
  · have hc : Continuous fun q : ℝ × ℝ =>
        (⟨vec3 0 q.1 q.2, le_of_eq (vec3_zero 0 q.1 q.2).symm⟩ : EuclideanHalfSpace 3) :=
      (continuous_vec3 continuous_const continuous_fst continuous_snd).subtype_mk _
    have hK := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image hc
    have hset : {x : EuclideanHalfSpace 3 | x.1 0 = 0 ∧ |x.1 1| ≤ 1 ∧ |x.1 2| ≤ 1} =
        (fun q : ℝ × ℝ =>
          (⟨vec3 0 q.1 q.2, le_of_eq (vec3_zero 0 q.1 q.2).symm⟩ : EuclideanHalfSpace 3)) ''
          Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      ext x
      simp only [mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Prod.exists]
      constructor
      · rintro ⟨h0, h1, h2⟩
        rw [abs_le] at h1 h2
        refine ⟨x.1 1, x.1 2, ⟨h1, h2⟩, Subtype.ext ?_⟩
        ext i
        fin_cases i
        · exact h0.symm
        · rfl
        · rfl
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
        exact ⟨vec3_zero 0 a b, abs_le.2 ha, abs_le.2 hb⟩
    rw [hset]
    exact hK
  · refine isBoundarySubsurface_of_forall_exists fun p _ => ?_
    obtain ⟨s, hs, hps⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * p.1 1 < 1 := by
      rcases le_or_gt (p.1 1) 0 with h | h
      · exact ⟨1, Or.inl rfl, by linarith⟩
      · exact ⟨-1, Or.inr rfl, by linarith⟩
    obtain ⟨t, ht, hpt⟩ : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ t * p.1 2 < 1 := by
      rcases le_or_gt (p.1 2) 0 with h | h
      · exact ⟨1, Or.inl rfl, by linarith⟩
      · exact ⟨-1, Or.inr rfl, by linarith⟩
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
    have hc : ∀ i : Fin 3, Continuous fun x : EuclideanHalfSpace 3 => x.1 i := fun i =>
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    refine ⟨cornerChart s t hs0 ht0, {x | s * x.1 1 < 1 ∧ t * x.1 2 < 1},
      cornerChart_mem_plGroupoid s t hs0 ht0, ?_, ⟨hps, hpt⟩, fun x hx => ?_⟩
    · exact (isOpen_lt (continuous_const.mul (hc 1)) continuous_const).inter
        (isOpen_lt (continuous_const.mul (hc 2)) continuous_const)
    · obtain ⟨hx1, hx2⟩ : s * x.1 1 < 1 ∧ t * x.1 2 < 1 := hx
      rw [cornerChart_apply_zero, cornerChart_apply_one, le_min_iff, mem_ofPred_eq, abs_le, abs_le]
      constructor
      · rintro ⟨h0, h1, h2⟩
        refine ⟨h0, ?_, ?_⟩
        · rcases hs with rfl | rfl <;> linarith [h1.1, h1.2]
        · rcases ht with rfl | rfl <;> linarith [h2.1, h2.2]
      · rintro ⟨h0, h1, h2⟩
        refine ⟨h0, ?_, ?_⟩
        · rcases hs with rfl | rfl <;> constructor <;> linarith
        · rcases ht with rfl | rfl <;> constructor <;> linarith

/-- The empty set is a subsurface of the boundary. -/
theorem isBoundarySubsurface_empty {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [HasGroupoid M (plGroupoid (𝓡∂ 3))] :
    IsBoundarySubsurface (∅ : Set M) :=
  fun _ hp => absurd hp (notMem_empty _)


section Properties

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [HasGroupoid M (plGroupoid (𝓡∂ 3))]

/-- The part of a subsurface of the boundary in an open subset of the manifold is a subsurface of
the boundary. -/
theorem isBoundarySubsurface_inter_of_isOpen {F U : Set M} (hF : IsBoundarySubsurface F)
    (hU : IsOpen U) : IsBoundarySubsurface (F ∩ U) := by
  rintro p ⟨hpF, hpU⟩
  obtain ⟨e, he, hpe, hFe⟩ := hF p hpF
  refine ⟨e.restr U, restr_mem_maximalAtlas _ he hU, ⟨hpe, by rwa [hU.interior_eq]⟩, ?_⟩
  rw [OpenPartialHomeomorph.restr_source, OpenPartialHomeomorph.restr_target, hU.interior_eq]
  ext y
  constructor
  · rintro ⟨x, ⟨⟨hxF, hxU⟩, hxs, -⟩, rfl⟩
    have hx : e x ∈ e.target ∩ {y | y.1 0 = 0 ∧ 0 ≤ y.1 1} := hFe ▸ mem_image_of_mem e ⟨hxF, hxs⟩
    refine ⟨⟨hx.1, ?_⟩, hx.2⟩
    change e.symm (e x) ∈ U
    rwa [e.left_inv hxs]
  · rintro ⟨⟨hyt, hyU⟩, hyP⟩
    have hy : y ∈ e '' (F ∩ e.source) := hFe ▸ ⟨hyt, hyP⟩
    obtain ⟨x, ⟨hxF, hxs⟩, rfl⟩ := hy
    have hxU : x ∈ U := by
      have : e.symm (e x) ∈ U := hyU
      rwa [e.left_inv hxs] at this
    exact ⟨x, ⟨⟨hxF, hxU⟩, hxs, hxU⟩, rfl⟩

/-- The point of the half-space obtained from `y` by moving the distance `|t|` into the interior,
along the coordinate `x 0`. -/
noncomputable def pushIn (y : EuclideanHalfSpace 3) (t : ℝ) : EuclideanHalfSpace 3 :=
  ⟨y.1 + |t| • EuclideanSpace.single 0 1, by
    have := y.2
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
      mul_one]
    positivity⟩

/-- The coordinate `x 0` of the pushed point. -/
theorem pushIn_apply_zero (y : EuclideanHalfSpace 3) (t : ℝ) : (pushIn y t).1 0 = y.1 0 + |t| := by
  simp [pushIn]

/-- Pushing by zero does nothing. -/
theorem pushIn_zero (y : EuclideanHalfSpace 3) : pushIn y 0 = y := by
  apply Subtype.ext
  simp [pushIn]

/-- The pushed point depends continuously on the distance. -/
theorem continuous_pushIn (y : EuclideanHalfSpace 3) : Continuous (pushIn y) :=
  Continuous.subtype_mk (by fun_prop) _

/-- A subsurface of the boundary has no interior point in the manifold: it is two-dimensional. -/
theorem interior_eq_empty_of_isBoundarySubsurface {F : Set M} (hF : IsBoundarySubsurface F) :
    interior F = ∅ := by
  by_contra hne
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨e, -, hpe, hFe⟩ := hF p (interior_subset hp)
  have hV : IsOpen (e '' (interior F ∩ e.source)) :=
    e.isOpen_image_of_subset_source (isOpen_interior.inter e.open_source) inter_subset_right
  have hVP : e '' (interior F ∩ e.source) ⊆ {y | y.1 0 = 0} := by
    intro y hy
    have : y ∈ e '' (F ∩ e.source) :=
      image_mono (inter_subset_inter_left _ interior_subset) hy
    rw [hFe] at this
    exact this.2.1
  have hy : e p ∈ e '' (interior F ∩ e.source) := mem_image_of_mem e ⟨hp, hpe⟩
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), pushIn (e p) t ∈ e '' (interior F ∩ e.source) := by
    refine (continuous_pushIn (e p)).continuousAt.eventually ?_
    rw [pushIn_zero]
    exact hV.mem_nhds hy
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
  have h1 : (pushIn (e p) t).1 0 = 0 := hVP ht
  have h2 : (e p).1 0 = 0 := hVP hy
  rw [pushIn_apply_zero, h2, zero_add] at h1
  exact ht0 (abs_eq_zero.1 h1)

/-- A subsurface of the boundary lies in the boundary of the manifold: a flattening chart sends
each of its points to the plane `x 0 = 0`, and whether a point is a boundary point can be read in
any chart. -/
theorem isBoundarySubsurface_subset_boundary {F : Set M} (hF : IsBoundarySubsurface F) :
    F ⊆ (𝓡∂ 3).boundary M := by
  intro p hp
  obtain ⟨e, -, hpe, hFe⟩ := hF p hp
  have h : e p ∈ e.target ∩ {y | y.1 0 = 0 ∧ 0 ≤ y.1 1} := hFe ▸ mem_image_of_mem e ⟨hp, hpe⟩
  exact (Brouwer.isBoundaryPoint_halfSpace_iff e hpe).2 h.2.1

/-- The whole boundary of a piecewise-linear 3-manifold is a subsurface of the boundary: near a
boundary point, a chart followed by a translation along the boundary plane has its range in
`0 < x 1`, and it sends exactly the boundary points to the plane `x 0 = 0`. -/
theorem isBoundarySubsurface_boundary_of_hasGroupoid :
    IsBoundarySubsurface ((𝓡∂ 3).boundary M) := by
  intro p hp
  obtain ⟨e, he, hpe, hpos⟩ : ∃ e ∈ (plGroupoid (𝓡∂ 3)).maximalAtlas M, p ∈ e.source ∧
      ∀ x ∈ e.source, 0 < (e x).1 1 := by
    have he₀ := (plGroupoid (𝓡∂ 3)).chart_mem_maximalAtlas (M := M) p
    have hps : p ∈ (chartAt (EuclideanHalfSpace 3) p).source := mem_chart_source _ p
    generalize chartAt (EuclideanHalfSpace 3) p = e₀ at he₀ hps
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 - (e₀ p).1 1 := ⟨_, rfl⟩
    have hU : IsOpen {y : EuclideanHalfSpace 3 | 0 < y.1 1 + c} :=
      isOpen_lt continuous_const (by fun_prop)
    have hφG : (shiftOne c).toOpenPartialHomeomorph.restr {y | 0 < y.1 1 + c} ∈
        plGroupoid (𝓡∂ 3) :=
      closedUnderRestriction' (halfSpaceDiag_mem_plGroupoid _ _ _ _ _) hU
    refine ⟨_, trans_mem_maximalAtlas he₀ hφG, ?_, fun x hx => ?_⟩
    · have h1 : (0 : ℝ) < (e₀ p).1 1 + c := by rw [hc]; norm_num
      simpa [hU.interior_eq, hps] using h1
    · have hx' : 0 < (e₀ x).1 1 + c := by
        simpa [hU.interior_eq] using hx.2
      simpa [shiftOne_apply] using hx'
  refine ⟨e, he, hpe, ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨hxb, hxs⟩, rfl⟩
    exact ⟨e.map_source hxs, (Brouwer.isBoundaryPoint_halfSpace_iff e hxs).1 hxb,
      (hpos x hxs).le⟩
  · rintro ⟨hyt, hy0, -⟩
    refine ⟨e.symm y, ⟨?_, e.map_target hyt⟩, e.right_inv hyt⟩
    refine (Brouwer.isBoundaryPoint_halfSpace_iff e (e.map_target hyt)).2 ?_
    rw [e.right_inv hyt]
    exact hy0

/-- So is every part of the boundary of a piecewise-linear 3-manifold cut out by an open set,
such as a component of the boundary that is open in it. -/
theorem isBoundarySubsurface_boundary_inter_of_isOpen {U : Set M} (hU : IsOpen U) :
    IsBoundarySubsurface ((𝓡∂ 3).boundary M ∩ U) :=
  isBoundarySubsurface_inter_of_isOpen isBoundarySubsurface_boundary_of_hasGroupoid hU

end Properties

/-- The half-space itself is not a subsurface of its boundary. -/
theorem not_isBoundarySubsurface_univ :
    ¬ IsBoundarySubsurface (univ : Set (EuclideanHalfSpace 3)) := fun h => by
  have := interior_eq_empty_of_isBoundarySubsurface h
  rw [interior_univ] at this
  exact (univ_nonempty (α := EuclideanHalfSpace 3)).ne_empty this

/-- The point of the half-space obtained from `y` by moving the distance `t` along the third
coordinate axis, which lies in the boundary plane. -/
noncomputable def slideTwo (y : EuclideanHalfSpace 3) (t : ℝ) : EuclideanHalfSpace 3 :=
  ⟨y.1 + t • EuclideanSpace.single 2 1, by
    have := y.2
    simpa using this⟩

/-- The coordinates of the moved point. -/
theorem slideTwo_apply (y : EuclideanHalfSpace 3) (t : ℝ) (i : Fin 3) :
    (slideTwo y t).1 i = y.1 i + if i = 2 then t else 0 := by
  by_cases h : i = 2 <;> simp [slideTwo, h]

/-- Moving by zero does nothing. -/
theorem slideTwo_zero (y : EuclideanHalfSpace 3) : slideTwo y 0 = y := by
  apply Subtype.ext
  simp [slideTwo]

/-- The moved point depends continuously on the distance. -/
theorem continuous_slideTwo (y : EuclideanHalfSpace 3) : Continuous (slideTwo y) :=
  Continuous.subtype_mk (by fun_prop) _

/-- A single point is not a subsurface of the boundary. -/
theorem not_isBoundarySubsurface_singleton :
    ∀ p : EuclideanHalfSpace 3, ¬ IsBoundarySubsurface ({p} : Set (EuclideanHalfSpace 3)) := by
  intro p h
  obtain ⟨e, -, hpe, hFe⟩ := h p rfl
  have himg : e '' ({p} ∩ e.source) = {e p} := by
    rw [inter_eq_left.2 (singleton_subset_iff.2 hpe), image_singleton]
  rw [himg] at hFe
  have hy : e p ∈ e.target ∩ {y | y.1 0 = 0 ∧ 0 ≤ y.1 1} := hFe ▸ mem_singleton _
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), slideTwo (e p) t ∈ e.target := by
    refine (continuous_slideTwo (e p)).continuousAt.eventually ?_
    rw [slideTwo_zero]
    exact e.open_target.mem_nhds hy.1
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
  have hmem : slideTwo (e p) t ∈ e.target ∩ {y | y.1 0 = 0 ∧ 0 ≤ y.1 1} := by
    refine ⟨ht, ?_, ?_⟩
    · rw [slideTwo_apply]
      simpa using hy.2.1
    · rw [slideTwo_apply]
      simpa using hy.2.2
  rw [← hFe] at hmem
  have h2 := congrArg (fun y : EuclideanHalfSpace 3 => y.1 2) (mem_singleton_iff.1 hmem)
  simp only [slideTwo_apply, if_true] at h2
  exact ht0 (mem_singleton_iff.2 (by linarith))

/-- The round unit disc `x 0 = 0`, `x 1 ^ 2 + x 2 ^ 2 ≤ 1` of the boundary plane is not a
piecewise-linear subsurface of the boundary: no piecewise-linear chart flattens it at the point
`(0, 1, 0)` of its rim, since the inverse of such a chart would carry a straight segment into the
unit circle. -/
theorem not_isBoundarySubsurface_roundDisc :
    ¬ IsBoundarySubsurface
      {x : EuclideanHalfSpace 3 | x.1 0 = 0 ∧ x.1 1 ^ 2 + x.1 2 ^ 2 ≤ 1} := by
  intro h
  obtain ⟨e, he, hpe, hFe⟩ := h ⟨vec3 0 1 0, le_of_eq (vec3_zero 0 1 0).symm⟩
    ⟨vec3_zero 0 1 0, by rw [vec3_one, vec3_two]; norm_num⟩
  have hmem : e ∈ plGroupoid (𝓡∂ 3) := by
    have h1 := (plGroupoid (𝓡∂ 3)).compatible_of_mem_maximalAtlas
      (plGroupoid (𝓡∂ 3)).id_mem_maximalAtlas he
    simpa using h1
  exact image_roundDisc_ne_halfPlane hmem hpe (vec3_zero 0 1 0) (vec3_one 0 1 0)
    (vec3_two 0 1 0) hFe

section LoopExample

/-- A subsurface with non-trivial topology, and the loop theorem in an example.  In the closed
half-space, the open square annulus `1/2 < max |x 1| |x 2| < 2` of the boundary plane is a
subsurface of the boundary whose fundamental group does not inject into that of the half-space.
The pyramid over the square is an injective piecewise-linear map of the square that meets the
boundary exactly along the frontier of the square, and its boundary curve lies in the annulus and
is not null-homotopic there. -/
theorem isBoundarySubsurface_annulus_loop :
    IsBoundarySubsurface boundaryAnnulus ∧
      boundaryAnnulus ⊆ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ∧
      (∃ x : boundaryAnnulus, ¬ Function.Injective (FundamentalGroup.map
        ((ContinuousMap.id (EuclideanHalfSpace 3)).restrict boundaryAnnulus) x)) ∧
      IsPLMap (𝓡∂ 3) pyramid ∧ Function.Injective pyramid ∧
      (∀ p, pyramid p ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ↔
        (p : Fin 2 → ℝ) ∈ frontier (Icc (-1 : Fin 2 → ℝ) 1)) ∧
      (∀ p, (pyramidBoundary p : EuclideanHalfSpace 3) = pyramid p.1) ∧
      ¬ pyramidBoundary.Nullhomotopic :=
  ⟨isBoundarySubsurface_boundaryAnnulus, boundaryAnnulus_subset_boundary,
    exists_not_injective_fundamentalGroup_map_boundaryAnnulus, isPLMap_pyramid,
    injective_pyramid, pyramid_mem_boundary_iff, pyramidBoundary_val,
    not_nullhomotopic_pyramidBoundary⟩

end LoopExample

end SubsurfaceSanity

end PL
