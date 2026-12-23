/-
Tests for cutting a surface along a curve and capping.
-/
import Canon.Published2.Surface.CutAndCap
import Canon.Published2.Surface.Capping.Sanity
import Canon.Surface.Curve
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Surface.PeripheralAroundChart
import Canon.Manifold.CutAlong
import Canon.Virtual.StableEquivalence
import Mathlib.Topology.Maps.Strict.Basic

/-!
# Tests for cut and cap

* Examples: a torus cut along a circle and capped is a sphere, a cylinder cut along its middle
  circle and capped is a pair of planes.
* What fails: cutting along a point, a surface that is not cut open, a cut surface that is not
  glued back to the surface, discs that wrap the circles twice.
* Values: the curve is a simple closed curve, its complement is the new surface without the two
  marked points, and two compact surfaces obtained by cutting along one curve and capping are
  homeomorphic.
* Links: the smooth cut `Manifold.IsCutAlong`, and the destabilisation of links in thickened
  surfaces, `Virtual.SurfaceLink.IsCutAlong`.
-/

namespace Published2.Surface.CutAndCapSanity

open Metric Set Topology

section Cone

/-- Two exterior regions, capped to two planes. -/
private theorem isCapping_exteriors :
    IsCapping (fun p : Fin 2 × {z : ℂ | 1 ≤ ‖z‖} => (p.1, (p.2 : ℂ))) Prod.mk := by
  refine ⟨IsClosedEmbedding.prodMap .id
    (isClosed_le continuous_const continuous_norm).isClosedEmbedding_subtypeVal,
    fun i => ?_, fun i j hij => ?_, locallyFinite_of_finite _, ?_⟩
  · refine .of_continuous_injective_isOpenMap (by fun_prop) (Prod.mk_right_injective i)
      fun U hU => ?_
    rw [← singleton_prod]
    exact (isOpen_discrete _).prod hU
  · exact disjoint_left.2 fun p ⟨_, _, h⟩ ⟨_, _, h'⟩ => hij (congrArg Prod.fst (h.trans h'.symm))
  · ext ⟨i, z⟩
    simp

private theorem mem_cappedCircle_exteriors (p : Fin 2 × {z : ℂ | 1 ≤ ‖z‖}) (i : Fin 2) :
    p ∈ cappedCircle (fun p : Fin 2 × {z : ℂ | 1 ≤ ‖z‖} => (p.1, (p.2 : ℂ))) Prod.mk i ↔
      p.1 = i ∧ ‖p.2.1‖ = 1 := by
  simp [cappedCircle, and_comm, eq_comm]

/-- Example.  A plane and a cone in space with a common hole, glued along the boundary circle of the
hole: cutting along this circle and capping gives two planes. -/
theorem isCutAndCap_cone :
    IsCutAndCap {x | ‖x.1.1‖ = 1}
      (rangeFactorization fun p : Fin 2 × {z : ℂ | 1 ≤ ‖z‖} => ((p.2 : ℂ), p.1 * (‖p.2.1‖ - 1)))
      (fun p => (p.1, (p.2 : ℂ))) Prod.mk := by
  refine ⟨?_, isCapping_exteriors, fun i => ⟨fun p hp => ?_, fun p hp q hq h => ?_, ?_⟩,
    ⟨fun p hp => ?_, fun p hp q hq h => ?_, ?_⟩⟩
  · have hc : Continuous fun p : Fin 2 × {z : ℂ | 1 ≤ ‖z‖} =>
      ((p.2 : ℂ), (p.1 : ℝ) * (‖p.2.1‖ - 1)) := by fun_prop
    exact IsClosedMap.isStrictMap (isProperMap_of_comp_of_t2 hc continuous_fst
      ((isClosed_le continuous_const continuous_norm).isClosedEmbedding_subtypeVal.isProperMap.comp
        isProperMap_snd_of_compactSpace)).isClosedMap hc
  · exact ((mem_cappedCircle_exteriors p i).1 hp).2
  · rw [mem_cappedCircle_exteriors] at hp hq
    exact Prod.ext (hp.1.trans hq.1.symm) (Subtype.ext (congrArg (fun x => x.1.1) h))
  · rintro ⟨_, p, rfl⟩ hp
    refine ⟨(i, p.2), (mem_cappedCircle_exteriors _ i).2 ⟨rfl, hp⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    have : ‖p.2.1‖ = 1 := hp
    simp [rangeFactorization, this]
  · exact fun h => hp (mem_iUnion.2 ⟨p.1, (mem_cappedCircle_exteriors p _).2 ⟨rfl, h⟩⟩)
  · have hz : p.2 = q.2 := Subtype.ext (congrArg (fun x => x.1.1) h)
    have hi : (p.1 : ℝ) * (‖p.2.1‖ - 1) = q.1 * (‖q.2.1‖ - 1) := congrArg (fun x => x.1.2) h
    have hr : ‖p.2.1‖ - 1 ≠ 0 := fun h => hp (mem_iUnion.2 ⟨p.1,
      (mem_cappedCircle_exteriors p _).2 ⟨rfl, sub_eq_zero.1 h⟩⟩)
    rw [← hz, mul_left_inj' hr, Nat.cast_inj] at hi
    exact Prod.ext (Fin.ext hi) hz
  · rintro ⟨_, p, rfl⟩ hp
    refine ⟨p, fun h => hp ?_, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact ((mem_cappedCircle_exteriors p i).1 hi).2

/-- Non-example.  The second region must be attached to the curve, not lifted off by a step. -/
theorem not_isCutAndCap_ceil :
    ¬ IsCutAndCap {x | ‖x.1.1‖ = 1}
      (rangeFactorization fun p : Fin 2 × {z : ℂ | 1 ≤ ‖z‖} =>
        ((p.2 : ℂ), p.1 * (⌈‖p.2.1‖⌉ - 1 : ℝ)))
      (fun p => (p.1, (p.2 : ℂ))) Prod.mk := fun h => by
  have hn : ∀ t : ℝ, ‖((1 + |t| : ℝ) : ℂ)‖ = 1 + |t| := fun t => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hg : Continuous fun t : ℝ => ((1 : Fin 2),
      (⟨(1 + |t| : ℝ), by rw [mem_ofPred_eq, hn]; simp⟩ : {z : ℂ | 1 ≤ ‖z‖})) :=
    continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _)
  have hc := (continuous_snd.comp continuous_subtype_val).comp (h.isQuotientMap.continuous.comp hg)
  refine not_isOpen_singleton (0 : ℝ) ?_
  convert (isOpen_Iio (a := (1 : ℝ))).preimage hc using 1
  ext t
  change t = 0 ↔ ((1 : Fin 2) : ℕ) * (⌈‖((1 + |t| : ℝ) : ℂ)‖⌉ - 1 : ℝ) < 1
  rw [hn, ← abs_nonpos_iff, ← Int.ceil_nonpos, Int.ceil_one_add, ← Int.lt_add_one_iff, zero_add,
    ← Int.cast_lt (R := ℝ)]
  simp

/-- Non-example.  The new discs must not wrap the circles twice. -/
theorem not_isCutAndCap_sq :
    ¬ IsCutAndCap {x | ‖x.1.1‖ = 1}
      (rangeFactorization fun p : Fin 2 × {z : ℂ | 1 ≤ ‖z‖} => ((p.2 : ℂ), p.1 * (‖p.2.1‖ - 1)))
      (fun p => (p.1, (p.2 : ℂ))) fun i z => (i, z ^ 2) := fun h => by
  have := (h.isCapping.isOpenEmbedding 0).injective (a₁ := 1) (a₂ := -1) (by norm_num)
  norm_num at this

end Cone

section General

variable {S X Y : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
  {c : Set X} {π : S → X} {e : S → Y} {D : Fin 2 → ℂ → Y}

/-- Only the two capped circles lie over the curve. -/
theorem preimage_curve (h : IsCutAndCap c π e D) : π ⁻¹' c = ⋃ i, cappedCircle e D i := by
  ext x
  refine ⟨fun hx => by_contra fun hn => h.bijOn_compl.mapsTo hn hx, fun hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact (h.bijOn_circle i).mapsTo hi

/-- The curve is a simple closed curve. -/
theorem isSimpleClosedCurve [T2Space X] (h : IsCutAndCap c π e D) :
    _root_.Surface.IsSimpleClosedCurve c := by
  choose γ hγ using fun z : Circle => CappingSanity.mem_range_of_mem_sphere h.isCapping (i := 0)
    (z := z) (mem_sphere_zero_iff_norm.2 z.norm_coe)
  have hc : Continuous γ := by
    refine h.isCapping.isClosedEmbedding.isInducing.continuous_iff.2 ?_
    rw [show e ∘ γ = fun z : Circle => D 0 z from funext hγ]
    exact (h.isCapping.isOpenEmbedding 0).continuous.comp continuous_subtype_val
  have hm : ∀ z, γ z ∈ cappedCircle e D 0 := fun z =>
    ⟨z, mem_sphere_zero_iff_norm.2 z.norm_coe, (hγ z).symm⟩
  refine ⟨π ∘ γ, ((h.isQuotientMap.continuous.comp hc).isClosedEmbedding
    fun z w hzw => ?_).isEmbedding, subset_antisymm ?_ ?_⟩
  · have := (h.bijOn_circle 0).injOn (hm z) (hm w) hzw
    exact Subtype.ext ((h.isCapping.isOpenEmbedding 0).injective
      ((hγ z).symm.trans ((congrArg e this).trans (hγ w))))
  · rintro _ ⟨z, rfl⟩
    exact (h.bijOn_circle 0).mapsTo (hm z)
  · intro x hx
    obtain ⟨s, ⟨z, hz, hzs⟩, rfl⟩ := (h.bijOn_circle 0).surjOn hx
    exact ⟨⟨z, hz⟩, congrArg π (h.isCapping.isClosedEmbedding.injective ((hγ _).trans hzs))⟩

/-- The complement of the curve is the new surface without the two discs. -/
theorem nonempty_homeomorph_compl_discs [T2Space Y] (h : IsCutAndCap c π e D) :
    Nonempty (↥cᶜ ≃ₜ ↥(⋃ i, D i '' closedBall 0 1)ᶜ) := by
  have hc : IsClosed c := by
    refine h.isQuotientMap.isClosed_preimage.1 (preimage_curve h ▸ isClosed_iUnion_of_finite
      fun i => IsClosed.preimage h.isCapping.isClosedEmbedding.continuous ?_)
    exact ((isCompact_sphere 0 1).image (h.isCapping.isOpenEmbedding i).continuous).isClosed
  have hpre : π ⁻¹' cᶜ = (⋃ i, cappedCircle e D i)ᶜ := by rw [preimage_compl, preimage_curve h]
  have hq : IsHomeomorph (cᶜ.restrictPreimage π) := isHomeomorph_iff_isQuotientMap_injective.2
    ⟨h.isQuotientMap.restrictPreimage_isOpen hc.isOpen_compl, fun x y hxy => Subtype.ext
      (h.bijOn_compl.injOn (hpre ▸ x.2) (hpre ▸ y.2) (congrArg Subtype.val hxy))⟩
  have he : e '' (π ⁻¹' cᶜ) = (⋃ i, D i '' closedBall 0 1)ᶜ := by
    rw [hpre]
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩ hex
      obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 hex
      exact hx (mem_iUnion.2 ⟨i, z, CappingSanity.mem_sphere_of_mem_range h.isCapping hz
        ⟨x, hzx.symm⟩, hzx⟩)
    · obtain ⟨x, rfl⟩ : y ∈ range e := by
        rw [h.isCapping.range_eq]
        exact fun hb => hy (iUnion_mono (fun i => image_mono ball_subset_closedBall) hb)
      refine mem_image_of_mem e fun hx => hy ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i, image_mono sphere_subset_closedBall hi⟩
  exact ⟨(hq.homeomorph _).symm.trans
    ((h.isCapping.isClosedEmbedding.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr he))⟩

/-- The complement of the curve is the new surface without the two marked points. -/
theorem nonempty_homeomorph_compl_centres [T2Space Y] (h : IsCutAndCap c π e D) :
    Nonempty (↥cᶜ ≃ₜ ↥(range fun i => D i 0)ᶜ) := by
  let p := Complex.orthonormalBasisOneI.repr.symm
  have hp : ∀ i, (D i ∘ p) '' closedBall 0 1 = D i '' closedBall 0 1 := fun i => by
    rw [image_comp, p.image_closedBall, map_zero]
  obtain ⟨Φ⟩ := nonempty_homeomorph_compl_discs h
  obtain ⟨Ψ⟩ := _root_.Surface.nonempty_homeomorph_compl_closedDiscs (fun i => D i ∘ p) ∅
    (fun i => (h.isCapping.isOpenEmbedding i).comp p.toHomeomorph.isOpenEmbedding)
    (fun i j hij => by simpa only [hp] using h.isCapping.disjoint hij) finite_empty
    fun i => disjoint_empty _
  exact ⟨Φ.trans ((Homeomorph.setCongr (by simp only [hp, union_empty])).trans
    (Ψ.trans (Homeomorph.setCongr (by simp))))⟩

/-- Cutting along the curve and capping has one result: two compact surfaces obtained in this way
are homeomorphic, and the marked points correspond. -/
theorem exists_homeomorph {S' Y' : Type*} [TopologicalSpace S'] [TopologicalSpace Y']
    [CompactSpace Y] [T2Space Y] [CompactSpace Y'] [T2Space Y'] {π' : S' → X} {e' : S' → Y'}
    {D' : Fin 2 → ℂ → Y'} (h : IsCutAndCap c π e D) (h' : IsCutAndCap c π' e' D') :
    ∃ F : Y ≃ₜ Y', F '' range (fun i => D i 0) = range fun i => D' i 0 := by
  obtain ⟨Φ⟩ := nonempty_homeomorph_compl_centres h
  obtain ⟨Φ'⟩ := nonempty_homeomorph_compl_centres h'
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  obtain ⟨F, -, hF⟩ := PunctureExtension.exists_homeomorph_extending_of_charts hr hr
    (finite_range fun i => D i 0) (finite_range fun i => D' i 0)
    (fun _ ⟨i, hi⟩ => ⟨((h.isCapping.isOpenEmbedding i).toOpenPartialHomeomorph (D i)).symm,
      hi ▸ by simp⟩)
    (fun _ ⟨i, hi⟩ => ⟨((h'.isCapping.isOpenEmbedding i).toOpenPartialHomeomorph (D' i)).symm,
      hi ▸ by simp⟩) (Φ.symm.trans Φ')
  exact ⟨F, hF⟩

/-- Non-example.  A point of a surface is no curve to cut along. -/
theorem not_isCutAndCap_singleton (x : X) : ¬ IsCutAndCap {x} π e D := fun h => by
  obtain ⟨a, ha⟩ := CappingSanity.mem_range_of_mem_sphere h.isCapping (i := 0) (z := 1) (by simp)
  obtain ⟨b, hb⟩ := CappingSanity.mem_range_of_mem_sphere h.isCapping (i := 0) (z := -1) (by simp)
  have ha' : a ∈ cappedCircle e D 0 := ⟨1, by simp, ha.symm⟩
  have hb' : b ∈ cappedCircle e D 0 := ⟨-1, by simp, hb.symm⟩
  have hab : a = b := (h.bijOn_circle 0).injOn ha' hb'
    (((h.bijOn_circle 0).mapsTo ha').trans ((h.bijOn_circle 0).mapsTo hb').symm)
  have := (h.isCapping.isOpenEmbedding 0).injective (ha.symm.trans ((congrArg e hab).trans hb))
  norm_num at this

/-- Non-example.  The surface has to be cut open along the curve. -/
theorem not_isCutAndCap_of_injective (hπ : Function.Injective π) : ¬ IsCutAndCap c π e D :=
  fun h => by
  obtain ⟨a, ha⟩ := CappingSanity.mem_range_of_mem_sphere h.isCapping (i := 0) (z := 1) (by simp)
  have ha' : a ∈ cappedCircle e D 0 := ⟨1, by simp, ha.symm⟩
  obtain ⟨b, hb, hab⟩ := (h.bijOn_circle 1).surjOn ((h.bijOn_circle 0).mapsTo ha')
  rw [hπ hab] at hb
  exact disjoint_left.1 (h.isCapping.disjoint zero_ne_one)
    (image_mono sphere_subset_closedBall ha') (image_mono sphere_subset_closedBall hb)

end General

section Torus

open Real
open _root_.Surface
open scoped Manifold

/-- The boundary of a cylinder consists of its two ends. -/
private theorem not_isPlanarAt_cylinder_iff (p : Circle × unitInterval) :
    ¬ IsPlanarAt p ↔ p.2 = 0 ∨ p.2 = 1 := by
  have hb := boundary_eq_setOf_not_isPlanarAt (S := Circle × unitInterval) ((𝓡 1).prod (𝓡∂ 1))
    (by simp)
  refine (Set.ext_iff.1 (hb.symm.trans (boundary_product (x := 0) (y := 1) (𝓡 1))) p).trans
    ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- A circle that caps an end of a cylinder is this end. -/
private theorem cappedCircle_cylinder {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {e : Circle × unitInterval → Y} {D : Fin 2 → ℂ → Y} (h : IsCapping e D)
    (hY : ∀ y : Y, IsPlanarAt y) (i : Fin 2) :
    ∃ s : unitInterval, (s = 0 ∨ s = 1) ∧ cappedCircle e D i = univ ×ˢ {s} := by
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  have hA : ∀ j, IsClosed (cappedCircle e D j) := fun j => IsClosed.preimage
    h.isClosedEmbedding.continuous
    ((isCompact_sphere 0 1).image (h.isOpenEmbedding j).continuous).isClosed
  have hU : ⋃ j, cappedCircle e D j = univ ×ˢ {0} ∪ univ ×ˢ {1} := by
    ext p
    rw [CappingSanity.mem_iUnion_cappedCircle_iff h, not_isPlanarAt_cylinder_iff]
    simp [hY]
  have hAi : IsPreconnected (cappedCircle e D i) := by
    rw [← h.isClosedEmbedding.isInducing.isPreconnected_image, cappedCircle,
      image_preimage_eq_of_subset (by
        rintro _ ⟨z, hz, rfl⟩
        exact CappingSanity.mem_range_of_mem_sphere h hz)]
    exact (isPreconnected_sphere hr 0 1).image _ (h.isOpenEmbedding i).continuous.continuousOn
  obtain ⟨s, hs, hAs⟩ : ∃ s : unitInterval, (s = 0 ∨ s = 1) ∧
      cappedCircle e D i ⊆ univ ×ˢ {s} := by
    have := isPreconnected_iff_subset_of_disjoint_closed.1 hAi (univ ×ˢ {0}) (univ ×ˢ {1})
      (isClosed_univ.prod isClosed_singleton) (isClosed_univ.prod isClosed_singleton)
      (hU ▸ subset_iUnion _ i)
      (eq_empty_of_forall_notMem fun p hp => zero_ne_one (hp.2.1.2.symm.trans hp.2.2.2))
    exact this.elim (fun h => ⟨0, .inl rfl, h⟩) fun h => ⟨1, .inr rfl, h⟩
  refine ⟨s, hs, hAs.antisymm ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, univ ×ˢ {s} ⊆ cappedCircle e D j := by
    have := isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_univ.prod (isPreconnected_singleton (x := s))) _ _ (hA 0) (hA 1)
      (fun p hp => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hU ▸ hs.elim (fun h => .inl (h ▸ hp))
          (fun h => .inr (h ▸ hp)) : p ∈ ⋃ k, cappedCircle e D k)
        fin_cases k
        exacts [.inl hk, .inr hk])
      (eq_empty_of_forall_notMem fun p hp => disjoint_left.1 (h.disjoint zero_ne_one)
        (image_mono sphere_subset_closedBall hp.2.1) (image_mono sphere_subset_closedBall hp.2.2))
    exact this.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  obtain ⟨a, ha⟩ := CappingSanity.mem_range_of_mem_sphere h (i := i) (z := 1) (by simp)
  have ha' : a ∈ cappedCircle e D i := ⟨1, by simp, ha.symm⟩
  obtain rfl | hij := eq_or_ne i j
  · exact hj
  · exact absurd (hj (hAs ha')) fun hb => disjoint_left.1 (h.disjoint hij)
      (image_mono sphere_subset_closedBall ha') (image_mono sphere_subset_closedBall hb)

/-- Example.  Cutting a torus along a circle gives a cylinder, and capping its two ends gives a
sphere. -/
theorem exists_isCutAndCap_torus :
    ∃ (e : Circle × unitInterval → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (D : Fin 2 → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsCutAndCap (univ ×ˢ {(1 : Circle)})
        (fun p : Circle × unitInterval => (p.1, Circle.exp (2 * π * p.2))) e D := by
  obtain ⟨e, D, h⟩ : ∃ (e : Circle × unitInterval → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (D : Fin 2 → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), IsCapping e D :=
    standard_zero ▸ CappingSanity.exists_isCapping isOfType_cylinder
  have hY : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsPlanarAt y :=
    standard_zero ▸ StandardModel.exists_chart 0
  have hc : Continuous fun p : Circle × unitInterval => (p.1, Circle.exp (2 * π * p.2)) := by
    fun_prop
  have hs : ∀ w : Circle, ∃ t : unitInterval, t ≠ 1 ∧ Circle.exp (2 * π * t) = w := fun w => by
    obtain ⟨x, rfl⟩ : ∃ x, Circle.exp x = w := ⟨_, Circle.exp_arg w⟩
    refine ⟨⟨Int.fract (x / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      fun h => (Int.fract_lt_one _).ne (congrArg Subtype.val h),
      Circle.exp_eq_exp.2 ⟨-⌊x / (2 * π)⌋, ?_⟩⟩
    change 2 * π * Int.fract (x / (2 * π)) = _
    rw [← Int.self_sub_floor]
    push_cast
    field_simp
    ring
  have hi : ∀ t t' : unitInterval, t ≠ 1 → t' ≠ 1 →
      Circle.exp (2 * π * t) = Circle.exp (2 * π * t') → t = t' := by
    have hm : ∀ t : unitInterval, t ≠ 1 → 2 * π * t ∈ Ico 0 (2 * π) := fun t ht =>
      ⟨by have := t.2.1; positivity, by
        have : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 ht
        nlinarith [pi_pos]⟩
    exact fun t t' ht ht' h => Subtype.ext (mul_left_cancel₀ two_pi_pos.ne'
      (Circle.exp_injOn_Ico (by simp) (hm t ht) (hm t' ht') h))
  have h1 : ∀ t : unitInterval, Circle.exp (2 * π * t) = 1 ↔ t = 0 ∨ t = 1 := fun t =>
    ⟨fun h => or_iff_not_imp_right.2 fun ht => hi t 0 ht zero_ne_one (by simpa using h),
      by rintro (rfl | rfl) <;> simp⟩
  refine ⟨e, D, hc.isClosedMap.isQuotientMap hc fun q => ?_, h, fun i => ?_, ?_⟩
  · obtain ⟨t, -, ht⟩ := hs q.2
    exact ⟨(q.1, t), Prod.ext rfl ht⟩
  · obtain ⟨s, hs, hi⟩ := cappedCircle_cylinder h hY i
    rw [hi]
    refine ⟨fun p hp => ⟨trivial, ?_⟩, fun p hp q hq hpq => Prod.ext ((Prod.ext_iff.1 hpq).1)
      (hp.2.trans hq.2.symm), fun q hq => ⟨(q.1, s), ⟨trivial, rfl⟩, Prod.ext rfl ?_⟩⟩
    · exact (h1 _).2 (hp.2 ▸ hs)
    · exact ((h1 _).2 hs).trans hq.2.symm
  · have hU : ∀ p, p ∈ ⋃ i, cappedCircle e D i ↔ p.2 = 0 ∨ p.2 = 1 := fun p => by
      rw [CappingSanity.mem_iUnion_cappedCircle_iff h, not_isPlanarAt_cylinder_iff]
      exact and_iff_left (hY _)
    refine ⟨fun p hp hq => hp ((hU p).2 ((h1 _).1 hq.2)), fun p hp q hq hpq => ?_, fun q hq => ?_⟩
    · exact Prod.ext ((Prod.ext_iff.1 hpq).1) (hi _ _ (fun h => hp ((hU p).2 (.inr h)))
        (fun h => hq ((hU q).2 (.inr h))) ((Prod.ext_iff.1 hpq).2))
    · obtain ⟨t, -, ht⟩ := hs q.2
      exact ⟨(q.1, t), fun hp => hq ⟨trivial, ht.symm.trans ((h1 t).2 ((hU _).1 hp))⟩,
        Prod.ext rfl ht⟩

end Torus

section Links

open _root_.Surface Function
open scoped Manifold ContDiff

/-- Link.  If a manifold is cut along a circle in the smooth sense of `Manifold.IsCutAlong` and the
two copies of the circle are capped, then the result is a cut and cap. -/
theorem isCutAndCap_of_isCutAlong {E H E' H' EC HC : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {J : ModelWithCorners ℝ EC HC} {C X S Y : Type*} [TopologicalSpace C] [ChartedSpace HC C]
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace S] [ChartedSpace H' S]
    [TopologicalSpace Y] {γ : C → X} {π : S → X} {jp jm : C → S} {e : S → Y} {D : Fin 2 → ℂ → Y}
    (hcut : Manifold.IsCutAlong I I' J γ π jp jm) (hcap : IsCapping e D)
    (h0 : cappedCircle e D 0 = range jp) (h1 : cappedCircle e D 1 = range jm) :
    IsCutAndCap (range γ) π e D := by
  obtain ⟨-, ⟨-, hγ, -, -⟩, -, -, -, ⟨-, hπ, hπs, -⟩, ⟨hp, hm, hpre, hinj⟩, -⟩ := hcut
  have hbij : ∀ j : C → S, π ∘ j = γ → BijOn π (range j) (range γ) := fun j hj => by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨z, (congrFun hj z).symm⟩
    · rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ hzw
      exact congrArg j (hγ.injective ((congrFun hj z).symm.trans (hzw.trans (congrFun hj w))))
    · rintro _ ⟨z, rfl⟩
      exact ⟨j z, mem_range_self z, congrFun hj z⟩
  have hU : (⋃ i, cappedCircle e D i) = π ⁻¹' range γ := by
    rw [hpre, ← h0, ← h1]
    ext x
    simp [Fin.exists_fin_two]
  refine ⟨hπ.isClosedMap.isQuotientMap hπ.continuous hπs, hcap, fun i => ?_, ?_⟩
  · fin_cases i
    exacts [h0 ▸ hbij jp hp, h1 ▸ hbij jm hm]
  · rw [hU]
    refine ⟨fun x hx => hx, hinj, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := hπs y
    exact ⟨x, hy, rfl⟩

/-- Link.  In a destabilisation of a link in a thickened surface the new surface is the one obtained
by cutting along the curve and capping. -/
theorem nonempty_homeomorph_of_surfaceLink {P Q : Virtual.SurfaceLink}
    {c : Knot.Link P.model P.S 1} {g : PartialDiffeomorph P.model Q.model P.S Q.S ∞}
    (hg : P.IsCutAlong Q c g) {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {π : S → P.S} {e : S → Y} {D : Fin 2 → ℂ → Y}
    (h : IsCutAndCap c.carrier π e D) : Nonempty (Y ≃ₜ Q.S) := by
  obtain ⟨hs, ⟨D₁, D₂, ⟨d₁, hc₁, hi₁, -, rfl⟩, ⟨d₂, hc₂, hi₂, -, rfl⟩, hdis, ht⟩, -⟩ := hg
  let p := Complex.orthonormalBasisOneI.repr
  have hQ : ∀ x : Q.S, IsPlanarAt x := fun x =>
    isPlanarAt_of_isInteriorPoint Q.model Q.finrank_eq BoundarylessManifold.isInteriorPoint
  have hop : ∀ d : EuclideanSpace ℝ (Fin 2) → Q.S, Continuous d → Injective d → IsOpenEmbedding d :=
    fun d hd hi => by
    have := (isOpenEmbedding_of_injective_of_isPlanarAt hQ (hd.comp p.continuous)
      (hi.comp p.injective)).comp p.symm.toHomeomorph.isOpenEmbedding
    simpa [Function.comp_def] using this
  obtain ⟨Φ⟩ := nonempty_homeomorph_compl_centres h
  obtain ⟨Ψ⟩ := nonempty_homeomorph_compl_closedDiscs ![d₁, d₂] ∅
    (Fin.forall_fin_two.2 ⟨hop _ hc₁.continuous hi₁, hop _ hc₂.continuous hi₂⟩)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hdis, hdis.symm, absurd rfl hij])
    finite_empty fun i => disjoint_empty _
  have hU : (d₁ '' closedBall 0 1 ∪ d₂ '' closedBall 0 1)ᶜ =
      ((⋃ j, ![d₁, d₂] j '' closedBall 0 1) ∪ ∅)ᶜ := by
    ext y
    simp
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  obtain ⟨F, -⟩ := PunctureExtension.exists_homeomorph_extending_of_charts hr
    (F := EuclideanSpace ℝ (Fin 2)) (by rw [← Module.finrank_eq_rank]; simp)
    (finite_range fun i => D i 0) (finite_empty.union (finite_range _))
    (fun _ ⟨i, hi⟩ => ⟨((h.isCapping.isOpenEmbedding i).toOpenPartialHomeomorph (D i)).symm,
      hi ▸ by simp⟩) (fun y _ => hQ y)
    (Φ.symm.trans ((Homeomorph.setCongr hs.symm).trans
      (g.toOpenPartialHomeomorph.toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (ht.trans hU)).trans Ψ))))
  exact ⟨F⟩

end Links

end Published2.Surface.CutAndCapSanity
