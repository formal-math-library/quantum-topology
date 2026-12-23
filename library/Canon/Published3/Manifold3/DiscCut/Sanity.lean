import Canon.Lemmas.Links3.Manifold.HalfBallPush
import Canon.Lemmas.Links3.Manifold3.HemisphereCut
import Canon.Lemmas.Links3.Topology.ExtendEmbedding
import Canon.Published3.Manifold.GluedIn.Sanity
import Canon.Published3.Manifold3.DiscCut

/-!
# Tests of cutting a 3-manifold along a disc

* Example: the half-space without its origin is cut along the unit hemisphere into two half-spaces.
* Non-examples: the two half-spaces are not exchanged; the disc is not turned against the discs
  parallel to it; a manifold without boundary contains no properly embedded disc.
* Direction and distance are coordinates of the half-space without its origin.
* The result is homeomorphic to the complement of an open thickened disc.
* The boundary of the result consists of the boundary off the disc and of two new discs.
-/

namespace Published3.Manifold3

open Function HalfSpace Manifold Metric Set Topology UniversalPairing
open scoped ContDiff

/-- The direction is the first of the coordinates of the half-space that the library has. -/
theorem direction_eq (b : Bool) (x : EuclideanHalfSpace 3) : direction x = (halfPolar b x).1 :=
  Subtype.ext (coe_halfPolar_fst b x).symm

/-- Property. **The half-space in polar coordinates**: every direction occurs at every distance from
the origin, for exactly one point. -/
theorem existsUnique_direction (z : closedBall (0 : ℂ) 1) {r : ℝ} (hr : 0 < r) :
    ∃! x : EuclideanHalfSpace 3, direction x = z ∧ ‖x.1‖ = r := by
  have h1 : ∀ y : punctured, thickHemisphere.symm y = (direction y.1, Real.log ‖y.1.1‖) :=
    fun y => by rw [direction_eq true]; rfl
  have h2 := h1 (thickHemisphere (z, Real.log r))
  rw [thickHemisphere.symm_apply_apply] at h2
  refine ⟨(thickHemisphere (z, Real.log r)).1, ⟨(congrArg Prod.fst h2).symm, ?_⟩, ?_⟩
  · rw [norm_thickHemisphere, Real.exp_log hr]
  · rintro y ⟨rfl, rfl⟩
    have h3 := h1 ⟨y, norm_pos_iff.1 hr⟩
    exact congrArg Subtype.val (thickHemisphere.symm_apply_eq.1 h3)

section Examples

/-- Example. **The half-space without its origin is cut into two half-spaces**, along the upper half
of the unit sphere. -/
theorem isCutAlongDisc_hemisphere : IsCutAlongDisc thickHemisphere halves id where
  isProductNeighbourhood :=
    { isOpenEmbedding := thickHemisphere.isOpenEmbedding
      apply_zero := fun _ => rfl
      preimage_eq := by
        ext q
        exact (thickHemisphere_mem_boundary_iff q).trans (and_iff_left trivial).symm }
  isGluedIn := isGluedIn_halves (fun _ => rfl) (fun _ _ => rfl) rfl

/-- Non-example. The first half-space is on the positive side of the disc: the two are not
exchanged. -/
theorem not_isCutAlongDisc_swap : ¬ IsCutAlongDisc thickHemisphere halves Sum.swap := fun h => by
  let x : EuclideanHalfSpace 3 := ⟨!₂[1, 0, 0], by simp⟩
  have hx : x ≠ 0 := fun h => one_ne_zero (congrArg (fun x : EuclideanHalfSpace 3 => x.1 0) h)
  have h1 := isCutAlongDisc_hemisphere.isGluedIn.apply_apply (z := .inl x) (by simpa using hx)
  have h2 := h.isGluedIn.apply_apply (z := .inl x) (by simpa using hx)
  exact Sum.inl_ne_inr (h1.symm.trans h2)

/-- Non-example. The neighbourhood has to be continuous at the disc: the disc is not turned against
the parallel discs. -/
theorem not_isCutAlongDisc_turned :
    ¬ IsCutAlongDisc (fun q => if q.2 = 0 then thickHemisphere (-q.1, 0) else thickHemisphere q)
      halves id := fun h => by
  let z : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hc : Continuous fun t : ℝ => (thickHemisphere.symm
      (if t = 0 then thickHemisphere (-z, 0) else thickHemisphere (z, t))).1 :=
    (continuous_fst.comp thickHemisphere.symm.continuous).comp
      (h.isProductNeighbourhood.isOpenEmbedding.continuous.comp (Continuous.prodMk_right z))
  have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [if_pos rfl, thickHemisphere.symm_apply_apply] at h1
  have h2 : -z = z := tendsto_nhds_unique h1 <| tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [if_neg (show t ≠ 0 from ht), thickHemisphere.symm_apply_apply]
  have h3 := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ).re) h2
  norm_num [z] at h3

end Examples

section Properties

variable {P Q : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 3) P]
  [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 3) Q] {d : closedBall (0 : ℂ) 1 × ℝ → P}
  {f : P → Q} {j : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 → Q} (h : IsCutAlongDisc d f j)
include h

/-- Property. The images of the two half-spaces meet the complement of the disc in the two sides of
its neighbourhood. -/
theorem IsCutAlongDisc.apply_neighbourhood {x : EuclideanHalfSpace 3} (hx : x ≠ 0) :
    f (d (direction x, ‖x.1‖)) = j (.inl x) ∧ f (d (direction x, -‖x.1‖)) = j (.inr x) :=
  ⟨h.isGluedIn.apply_apply (z := .inl x) (by simpa using hx),
    h.isGluedIn.apply_apply (z := .inr x) (by simpa using hx)⟩

/-- Property. The complement of the disc keeps its boundary. -/
theorem IsCutAlongDisc.apply_mem_boundary_iff [IsManifold (𝓡∂ 3) ∞ P] [IsManifold (𝓡∂ 3) ∞ Q]
    {x : P} (hx : x ∉ range fun z => d (z, 0)) :
    f x ∈ (𝓡∂ 3).boundary Q ↔ x ∈ (𝓡∂ 3).boundary P :=
  ((h.isGluedIn.isLocalDiffeomorphOn ⟨x, hx⟩).isBoundaryPoint_iff (by simp)).symm

/-- Property. The two copies of the disc are on the boundary of the result. -/
theorem IsCutAlongDisc.apply_zero_mem_boundary [IsManifold (𝓡∂ 3) ∞ Q] :
    j (.inl 0) ∈ (𝓡∂ 3).boundary Q ∧ j (.inr 0) ∈ (𝓡∂ 3).boundary Q := by
  have h0 : (𝓡∂ 3).IsBoundaryPoint (0 : EuclideanHalfSpace 3) := HalfSpace.mem_boundary_iff.2 rfl
  exact ⟨((isLocalDiffeomorphAt_comp_inl_iff.2 (h.isGluedIn.isLocalDiffeomorph
    (.inl 0))).isBoundaryPoint_iff (by simp)).1 h0, ((isLocalDiffeomorphAt_comp_inr_iff.2
    (h.isGluedIn.isLocalDiffeomorph (.inr 0))).isBoundaryPoint_iff (by simp)).1 h0⟩

/-- Property. **The result is the complement of an open thickened disc**, up to a homeomorphism.  So
it is the manifold that is cut along the disc in the usual sense. -/
theorem IsCutAlongDisc.nonempty_homeomorph [T2Space Q] :
    Nonempty (Q ≃ₜ ((d '' (univ ×ˢ Ioo (-1) 1))ᶜ : Set P)) := by
  have hg := h.isGluedIn
  have hd := h.isProductNeighbourhood.isOpenEmbedding
  have hj : IsOpenEmbedding j := .of_continuous_injective_isOpenMap
    hg.isLocalDiffeomorph.contMDiff.continuous hg.injective hg.isLocalDiffeomorph.isOpenMap
  -- the two half-spaces are pushed out of their unit half-balls
  obtain ⟨L, hL, hoff⟩ := exists_isCompact_pushUp
  obtain ⟨Φ, hΦ, hr⟩ := exists_isClosedEmbedding_extend hj
    (continuous_pushUp.sumMap continuous_pushUp)
    (pushUp_injective.sumMap pushUp_injective) (L := Sum.inl '' L ∪ Sum.inr '' L)
    ((hL.image continuous_inl).union (hL.image continuous_inr)) (by
      rintro (x | x) hx
      · exact congrArg Sum.inl (hoff x fun h => hx (.inl ⟨x, h, rfl⟩))
      · exact congrArg Sum.inr (hoff x fun h => hx (.inr ⟨x, h, rfl⟩)))
  have hB : ∀ z, z ∈ (range (Sum.map pushUp pushUp))ᶜ ↔
      Sum.elim (fun x : EuclideanHalfSpace 3 => ‖x.1‖) (fun x => ‖x.1‖) z < 1 := by
    have hp : ∀ x, x ∈ range pushUp ↔ 1 ≤ ‖x.1‖ := fun x => by rw [range_pushUp, mem_ofPred_eq]
    rintro (x | x)
    · rw [Sum.elim_inl, ← not_le, ← hp, mem_compl_iff, not_iff_not]
      exact ⟨fun ⟨w, hw⟩ => by rcases w with w | w <;> simp_all,
        fun ⟨w, hw⟩ => ⟨.inl w, by simp [hw]⟩⟩
    · rw [Sum.elim_inr, ← not_le, ← hp, mem_compl_iff, not_iff_not]
      exact ⟨fun ⟨w, hw⟩ => by rcases w with w | w <;> simp_all,
        fun ⟨w, hw⟩ => ⟨.inr w, by simp [hw]⟩⟩
  have hsub : (d '' (univ ×ˢ Ioo (-1) 1))ᶜ ⊆ (range fun z => d (z, 0))ᶜ := by
    rw [compl_subset_compl]
    rintro _ ⟨z, rfl⟩
    exact ⟨(z, 0), ⟨trivial, by simp⟩, rfl⟩
  -- the complement of the open neighbourhood is the part of the result outside the half-balls
  have himg : f '' (d '' (univ ×ˢ Ioo (-1) 1))ᶜ = range Φ := by
    rw [hr]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
      obtain ⟨-, rfl⟩ := (hg.apply_eq_iff x (hsub hx) z).1 he.symm
      have hz := (hB z).1 hz
      rcases z with z | z
      · exact hx ⟨_, ⟨trivial, by linarith [norm_nonneg z.1], hz⟩, rfl⟩
      · exact hx ⟨_, ⟨trivial, neg_lt_neg hz, by linarith [norm_nonneg z.1]⟩, rfl⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ : y ∈ f '' (range fun z => d (z, 0))ᶜ := by
        rw [hg.image_compl]
        rintro ⟨z, hz, rfl⟩
        refine hy ⟨z, (hB z).2 ?_, rfl⟩
        rcases hz with rfl | rfl <;> exact norm_zero.trans_lt one_pos
      refine ⟨x, ?_, rfl⟩
      rintro ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact hx ⟨z, rfl⟩
      obtain ⟨w, ⟨rfl, hw⟩, -⟩ := existsUnique_direction z (abs_pos.2 ht0)
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact ht0 (abs_eq_zero.1 (hw.symm.trans norm_zero))
      have hw1 : ‖w.1‖ < 1 := hw ▸ abs_lt.2 ht
      have h1 := h.apply_neighbourhood hw0
      rcases lt_or_gt_of_ne ht0 with h2 | h2
      · rw [hw, abs_of_neg h2, neg_neg] at h1
        exact hy ⟨.inr w, (hB _).2 hw1, h1.2.symm⟩
      · rw [hw, abs_of_pos h2] at h1
        exact hy ⟨.inl w, (hB _).2 hw1, h1.1.symm⟩
  have hf : IsOpenEmbedding ((range fun z => d (z, 0))ᶜ.domRestrict f) := by
    refine .of_continuous_injective_isOpenMap ?_ (injOn_iff_injective.1 hg.injOn) ?_
    · exact continuousOn_iff_continuous_domRestrict.1 fun x hx =>
        (hg.isLocalDiffeomorphOn ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
    · refine isOpenMap_iff_nhds_le.2 fun x => ?_
      have h1 := (hg.isLocalDiffeomorphOn x).map_nhds_eq'
      rw [← hg.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.map_nhds_eq, Filter.map_map] at h1
      exact h1.ge
  have he := hf.isEmbedding.comp (IsEmbedding.inclusion hsub)
  refine ⟨hΦ.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr ?_).trans he.toHomeomorph.symm)⟩
  rw [← himg]
  ext y
  exact ⟨fun ⟨x, hx, hy⟩ => ⟨⟨x, hx⟩, hy⟩, fun ⟨x, hy⟩ => ⟨x, x.2, hy⟩⟩

/-- Non-example. A manifold without boundary contains no properly embedded disc. -/
theorem IsCutAlongDisc.boundary_nonempty : ((𝓡∂ 3).boundary P).Nonempty :=
  ⟨d (⟨1, by simp⟩, 0), (Set.ext_iff.1 h.isProductNeighbourhood.preimage_eq _).2 ⟨by simp, trivial⟩⟩

end Properties

end Published3.Manifold3
