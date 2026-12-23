import Canon.Other.Proofs.Lemmas.Topology.CircleEulerRegions
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Closing up the outside of a convex set at infinity

A closed subset of a compact convex set that contains the boundary and leaves out an inner point
retracts onto the boundary. So with the outside and the point at infinity added its characteristic
grows by one.

## Main results

* `Canon.CircleMaps.hasCircleEuler_capped`
-/

noncomputable section

open Set Function Filter
open scoped Topology

namespace Canon.CircleMaps

/-- A retraction makes the restriction of classes of circle maps surjective. -/
theorem surjective_classesPullback_of_leftInverse {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {i : C(Y, X)} {r : C(X, Y)} (h : ∀ y, r (i y) = y) :
    Surjective (classesPullback i) := fun w => by
  obtain ⟨f, rfl⟩ := circleClass_surjective w
  refine ⟨circleClass (f.comp r), ?_⟩
  rw [classesPullback_circleClass]
  congr 1
  ext y
  simp [h]

variable {K A : Set ℂ}

/-- Radial projection from the origin to the boundary of a convex set round it. -/
def radialProjection (K : Set ℂ) (z : ℂ) : ℂ :=
  (gauge K z)⁻¹ • z

/-- The gauge of a bounded convex set round the origin is positive off the origin. -/
theorem gauge_pos_of_ne_zero (hKc : IsCompact K) (h0 : K ∈ 𝓝 0) {z : ℂ} (hz : z ≠ 0) :
    0 < gauge K z :=
  (gauge_pos (absorbent_nhds_zero h0) (NormedSpace.isVonNBounded_of_isBounded _ hKc.isBounded)).2
    hz

/-- Radial projection is continuous off the origin. -/
theorem continuousOn_radialProjection (hK : Convex ℝ K) (hKc : IsCompact K) (h0 : K ∈ 𝓝 0) :
    ContinuousOn (radialProjection K) {0}ᶜ :=
  ((continuous_gauge hK h0).continuousOn.inv₀ fun _ hz =>
    (gauge_pos_of_ne_zero hKc h0 hz).ne').smul continuousOn_id

/-- Radial projection lands on the boundary. -/
theorem radialProjection_mem (hK : Convex ℝ K) (hKc : IsCompact K) (h0 : K ∈ 𝓝 0) {z : ℂ}
    (hz : z ≠ 0) : radialProjection K z ∈ frontier K := by
  have hp := gauge_pos_of_ne_zero hKc h0 hz
  rw [← gauge_eq_one_iff_mem_frontier hK h0, radialProjection,
    gauge_smul_of_nonneg (inv_nonneg.2 hp.le), smul_eq_mul, inv_mul_cancel₀ hp.ne']

/-- Radial projection fixes the boundary. -/
theorem radialProjection_of_mem (hK : Convex ℝ K) (h0 : K ∈ 𝓝 0) {z : ℂ}
    (hz : z ∈ frontier K) : radialProjection K z = z := by
  rw [radialProjection, (gauge_eq_one_iff_mem_frontier hK h0).2 hz, inv_one, one_smul]

/-- The boundary of a compact convex set round the origin misses the origin. -/
theorem zero_notMem_frontier (h0 : K ∈ 𝓝 0) : (0 : ℂ) ∉ frontier K := fun h =>
  h.2 (mem_interior_iff_mem_nhds.2 h0)

/-- The boundary of a compact convex set round the origin is a circle. -/
theorem hasCircleEuler_frontier (hK : Convex ℝ K) (hKc : IsCompact K) (h0 : K ∈ 𝓝 0) :
    HasCircleEuler (frontier K) 0 := by
  let θ : C(Circle, frontier K) := ⟨fun z => ⟨radialProjection K z,
    radialProjection_mem hK hKc h0 (Circle.coe_ne_zero z)⟩,
    ((continuousOn_radialProjection hK hKc h0).comp_continuous continuous_subtype_val
      fun z => (Circle.coe_ne_zero z)).subtype_mk _⟩
  have hinj : Injective θ := fun z w h => by
    have e : (gauge K (z : ℂ))⁻¹ • (z : ℂ) = (gauge K (w : ℂ))⁻¹ • (w : ℂ) :=
      congrArg Subtype.val h
    have hn := congrArg (‖·‖) e
    simp only [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs] at hn
    rw [abs_of_pos (inv_pos.2 (gauge_pos_of_ne_zero hKc h0 (Circle.coe_ne_zero z))),
      abs_of_pos (inv_pos.2 (gauge_pos_of_ne_zero hKc h0 (Circle.coe_ne_zero w)))] at hn
    rw [hn] at e
    exact Circle.ext (smul_right_injective ℂ
      (inv_ne_zero (gauge_pos_of_ne_zero hKc h0 (Circle.coe_ne_zero w)).ne') e)
  have hsurj : Surjective θ := fun ⟨x, hx⟩ => by
    have hx0 : x ≠ 0 := fun e => zero_notMem_frontier h0 (e ▸ hx)
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    refine ⟨⟨‖x‖⁻¹ • x, ?_⟩, Subtype.ext ?_⟩
    · exact mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    · show (gauge K (‖x‖⁻¹ • x))⁻¹ • (‖x‖⁻¹ • x) = x
      rw [gauge_smul_of_nonneg (inv_nonneg.2 hn.le), (gauge_eq_one_iff_mem_frontier hK h0).2 hx,
        smul_eq_mul, mul_one, inv_inv, smul_inv_smul₀ hn.ne']
  exact hasCircleEuler_circle.of_homeomorph
    (θ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ ⟨hinj, hsurj⟩))

/-- Inversion, with the origin sent to infinity. -/
def invertToInfty (z : ℂ) : OnePoint ℂ :=
  if z = 0 then OnePoint.infty else (z⁻¹ : ℂ)

/-- Inversion with the origin sent to infinity is continuous. -/
theorem continuous_invertToInfty : Continuous invertToInfty := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · have hc : Tendsto (fun z : ℂ => (z⁻¹ : ℂ)) (𝓝[≠] 0) (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_nhdsNE_zero
    have h : Tendsto invertToInfty (𝓝[≠] 0) (𝓝 OnePoint.infty) := by
      refine Tendsto.congr' ?_ (OnePoint.tendsto_coe_infty.comp hc)
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (if_neg hw).symm
    unfold ContinuousAt
    rw [← nhdsNE_sup_pure, show invertToInfty 0 = OnePoint.infty from if_pos rfl]
    exact tendsto_sup.2 ⟨h, tendsto_pure_left.2 fun s hs => by
      rw [show invertToInfty 0 = OnePoint.infty from if_pos rfl]
      exact mem_of_mem_nhds hs⟩
  · refine ((OnePoint.continuous_coe.continuousAt).comp (continuousAt_inv₀ hz)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (if_neg hw).symm

/-- With the outside and the point at infinity added, the characteristic of a closed subset of a
compact convex set that contains the boundary and not the origin grows by one. -/
theorem hasCircleEuler_capped (hK : Convex ℝ K) (hKc : IsCompact K) (h0 : K ∈ 𝓝 0)
    (hA : IsClosed A) (hfr : frontier K ⊆ A) (hAK : A ⊆ K) (h0A : (0 : ℂ) ∉ A) {a : ℤ}
    (ha : HasCircleEuler A a) :
    HasCircleEuler ((↑) '' (A ∪ (interior K)ᶜ) ∪ {OnePoint.infty} : Set (OnePoint ℂ)) (a + 1) := by
  have hAc : IsCompact A := hKc.of_isClosed_subset hA hAK
  have hne : ∀ z ∈ A, z ≠ 0 := fun z hz e => h0A (e ▸ hz)
  have hinv : ContinuousOn (fun z : ℂ => z⁻¹) A := fun z hz =>
    (continuousAt_inv₀ (hne z hz)).continuousWithinAt
  let B : Set ℂ := (fun z => z⁻¹) '' A
  let D : Set ℂ := {u | u = 0 ∨ u⁻¹ ∉ interior K}
  have hBc : IsCompact B := hAc.image_of_continuousOn hinv
  have hDc : IsCompact D := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 (mem_interior_iff_mem_nhds.2 h0)
    refine (Metric.isCompact_iff_isClosed_bounded).2 ⟨?_, ?_⟩
    · have hD : D = invertToInfty ⁻¹'
          ((↑) '' interior K : Set (OnePoint ℂ))ᶜ := by
        ext u
        by_cases hu : u = 0
        · simp [D, invertToInfty, hu]
        · simp [D, invertToInfty, hu, OnePoint.coe_injective.mem_set_image]
      rw [hD]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior).isClosed_compl.preimage
        continuous_invertToInfty
    · refine Metric.isBounded_closedBall.subset (s := D) (t := Metric.closedBall 0 ε⁻¹) ?_
      intro u hu
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      rw [not_le] at hlt
      have hu0 : u ≠ 0 := fun e => by
        rw [e, norm_zero] at hlt
        exact absurd hlt (inv_pos.2 hε).le.not_gt
      refine (hu.resolve_left hu0) (hball ?_)
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_of_inv_lt₀ hε hlt
  have hD1 : HasCircleEuler D 1 := by
    have hstar : StarConvex ℝ (0 : ℂ) D := by
      refine starConvex_zero_iff.2 fun u hu t ht0 ht1 => ?_
      rcases eq_or_ne u 0 with rfl | hu0
      · exact Or.inl (smul_zero t)
      rcases ht0.eq_or_lt with rfl | ht
      · exact Or.inl (zero_smul ℝ u)
      refine Or.inr fun h => (hu.resolve_left hu0) ?_
      rw [← gauge_lt_one_iff_mem_interior hK h0] at h ⊢
      rw [show (t • u)⁻¹ = t⁻¹ • u⁻¹ by
        rw [Complex.real_smul, Complex.real_smul, mul_inv, Complex.ofReal_inv],
        gauge_smul_of_nonneg (inv_nonneg.2 ht0), smul_eq_mul] at h
      have hge : gauge K u⁻¹ ≤ t⁻¹ * gauge K u⁻¹ :=
        le_mul_of_one_le_left (gauge_nonneg _) (one_le_inv_iff₀.2 ⟨ht, ht1⟩)
      exact hge.trans_lt h
    have : ContractibleSpace D := hstar.contractibleSpace ⟨0, Or.inl rfl⟩
    exact hasCircleEuler_of_contractibleSpace
  let eB : A ≃ₜ B := by
    have : CompactSpace A := isCompact_iff_compactSpace.1 hAc
    exact Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.image (fun z : ℂ => z⁻¹) A inv_injective)
      ((hinv.domRestrict).subtype_mk _)
  have hmem : ∀ z ∈ A, (z⁻¹ ∈ D ↔ z ∈ frontier K) := fun z hz => by
    simp only [D, mem_ofPred_eq, inv_eq_zero, inv_inv, hne z hz, false_or]
    exact ⟨fun h => ⟨subset_closure (hAK hz), h⟩, fun h => h.2⟩
  have hBD : B ∩ D = (fun z => z⁻¹) '' frontier K := by
    ext u
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hu⟩
      exact ⟨z, (hmem z hz).1 hu, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hfr hz, rfl⟩, (hmem z (hfr hz)).2 hz⟩
  have hne' : ∀ z ∈ frontier K, z ≠ 0 := fun z hz e => zero_notMem_frontier h0 (e ▸ hz)
  have hfc : IsCompact (frontier K) :=
    hKc.of_isClosed_subset isClosed_frontier hKc.isClosed.frontier_subset
  have hC0 : HasCircleEuler (B ∩ D : Set ℂ) 0 := by
    rw [hBD]
    have : CompactSpace (frontier K) := isCompact_iff_compactSpace.1 hfc
    exact (hasCircleEuler_frontier hK hKc h0).of_homeomorph (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.image (fun z : ℂ => z⁻¹) (frontier K) inv_injective)
      ((ContinuousOn.domRestrict fun z hz =>
        (continuousAt_inv₀ (hne' z hz)).continuousWithinAt).subtype_mk _))
  have hr : Surjective (classesPullback
      (⟨inclusion inter_subset_left, continuous_inclusion _⟩ : C((B ∩ D : Set ℂ), B))) := by
    have hz : ∀ x : B, (x : ℂ)⁻¹ ∈ A := by
      rintro ⟨_, z, hz, rfl⟩
      simpa using hz
    refine surjective_classesPullback_of_leftInverse (r := ⟨fun x =>
      ⟨(radialProjection K (x : ℂ)⁻¹)⁻¹, hBD.symm.subset ⟨_,
        radialProjection_mem hK hKc h0 (hne _ (hz x)), rfl⟩⟩, ?_⟩) fun y => Subtype.ext ?_
    · refine Continuous.subtype_mk (Continuous.inv₀ ?_ fun x => hne' _
        (radialProjection_mem hK hKc h0 (hne _ (hz x)))) _
      exact (continuousOn_radialProjection hK hKc h0).comp_continuous
        (Continuous.inv₀ continuous_subtype_val fun x e => hne _ (hz x) (by simp [e]))
        fun x => hne _ (hz x)
    · obtain ⟨z, hz', e⟩ := hBD.subset y.2
      show (radialProjection K (y : ℂ)⁻¹)⁻¹ = y
      rw [← e, inv_inv, radialProjection_of_mem hK h0 hz']
  have hu := HasCircleEuler.union_of_surjective hBc.isClosed hDc.isClosed hC0 hr
    (ha.of_homeomorph eB) hD1
  rw [sub_zero] at hu
  have himg : invertToInfty '' (B ∪ D) =
      (↑) '' (A ∪ (interior K)ᶜ) ∪ {OnePoint.infty} := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      exact iff_of_true ⟨0, Or.inr (Or.inl rfl), if_pos rfl⟩ (Or.inr rfl)
    | coe w =>
      simp only [mem_image, mem_union, OnePoint.coe_eq_coe, exists_eq_right, mem_singleton_iff,
        OnePoint.coe_ne_infty, or_false, mem_compl_iff]
      constructor
      · rintro ⟨u, hu, e⟩
        have hu0 : u ≠ 0 := fun h => by simp [invertToInfty, h] at e
        rw [invertToInfty, if_neg hu0, OnePoint.coe_eq_coe] at e
        subst e
        rcases hu with ⟨z, hz, rfl⟩ | hu
        · exact Or.inl (by simpa using hz)
        · exact Or.inr (hu.resolve_left hu0)
      · intro hw
        have hw0 : w ≠ 0 := by
          rintro rfl
          rcases hw with h | h
          exacts [h0A h, h (mem_interior_iff_mem_nhds.2 h0)]
        refine ⟨w⁻¹, hw.imp (fun h => ⟨w, h, rfl⟩) (fun h => Or.inr (by simpa using h)), ?_⟩
        simp [invertToInfty, hw0]
  rw [← himg]
  have hinj : Injective invertToInfty := fun u v h => by
    rcases eq_or_ne u 0 with rfl | hu <;> rcases eq_or_ne v 0 with rfl | hv
    · rfl
    · simp [invertToInfty, hv] at h
    · simp [invertToInfty, hu] at h
    · simpa [invertToInfty, hu, hv] using h
  have : CompactSpace (B ∪ D : Set ℂ) := isCompact_iff_compactSpace.1 (hBc.union hDc)
  exact hu.of_homeomorph (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.image invertToInfty (B ∪ D) hinj)
    ((continuous_invertToInfty.comp continuous_subtype_val).subtype_mk _))

end Canon.CircleMaps
