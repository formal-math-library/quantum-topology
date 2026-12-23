import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Slot
import Canon.Other.Proofs.Lemmas.Skein.Stated.SkeinMap
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.EndSlide
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.PositivePosition

/-!
# Charts along a boundary edge

On a boundary edge in a circle with a marked point any compact set lies in one positive half plane
chart, in whose coordinate the order along the edge is the reverse of the order of the line. A
diffeomorphism isotopic to the identity translates the middle of that coordinate and fixes all
other edges.

## Main results

* `Canon.Skein.IsPositiveHalfPlaneChart.boundaryPrecedes_iff`
* `Canon.Skein.exists_edgeChart_compact`
* `Canon.Skein.exists_edgeShift`
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

section Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}

lemma edgePoint_zero : edgePoint 0 = halfPlanePoint 0 := Subtype.ext <| by
  rw [edgePoint_val, val_halfPlanePoint (by simp)]
  simp

lemma continuous_edgePoint : Continuous edgePoint :=
  Topology.IsInducing.subtypeVal.continuous_iff.2
    ((by fun_prop : Continuous fun a : ℝ => !₂[0, a]).congr fun a => (edgePoint_val a).symm)

lemma IsPositiveHalfPlaneChart.eq_edgePoint {ψ : EuclideanHalfSpace 2 → F}
    (hψ : IsPositiveHalfPlaneChart o ψ) {y : F} (hy : (𝓡∂ 2).IsBoundaryPoint y)
    (hr : y ∈ range ψ) : ∃ v, ψ (edgePoint v) = y := by
  obtain ⟨p, rfl⟩ := hr
  refine ⟨p.1 1, congrArg ψ (Subtype.ext ?_)⟩
  rw [edgePoint_val]
  ext i
  fin_cases i
  · simpa using (hψ.zero_of_isBoundaryPoint hy).symm
  · simp

lemma IsPositiveHalfPlaneChart.sameBoundaryEdge_edgePoint {ψ : EuclideanHalfSpace 2 → F}
    (hψ : IsPositiveHalfPlaneChart o ψ) (v w : ℝ) :
    SameBoundaryEdge (ψ (edgePoint v)) (ψ (edgePoint w)) :=
  hψ.sameBoundaryEdge (by simp [edgePoint_val]) (by simp [edgePoint_val])

lemma IsPositiveHalfPlaneChart.isBoundaryPoint_edgePoint {ψ : EuclideanHalfSpace 2 → F}
    (hψ : IsPositiveHalfPlaneChart o ψ) (v : ℝ) : (𝓡∂ 2).IsBoundaryPoint (ψ (edgePoint v)) :=
  hψ.isBoundaryPoint (by simp [edgePoint_val])

/-- A chart can be rescaled about any point of its edge. -/
lemma IsPositiveHalfPlaneChart.exists_rescale {ψ : EuclideanHalfSpace 2 → F}
    (hψ : IsPositiveHalfPlaneChart o ψ) (c : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ ψ', IsPositiveHalfPlaneChart o ψ' ∧ range ψ' ⊆ range ψ ∧
      ∀ v, ψ' (edgePoint v) = ψ (edgePoint (c + s * v)) := by
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v => c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) + s • v with hf
  have hfd : ∀ v, fderiv ℝ f v = s • ContinuousLinearMap.id ℝ _ := fun v =>
    (((hasFDerivAt_id v).const_smul s).const_add _).fderiv
  have h := isPositiveHalfPlaneChart_planeCoords
    (contDiff_const.add (contDiff_id.const_smul s) : ContDiff ℝ ∞ f)
    (fun v w e => smul_right_injective _ hs.ne' (add_left_cancel e))
    (fun v => by simp [mul_nonneg_iff_of_pos_left hs])
    fun v => by
      show 0 < SmoothDisc.cross (fderiv ℝ f v _) (fderiv ℝ f v _)
      simp [hfd, SmoothDisc.cross, mul_pos hs hs]
  refine ⟨_, hψ.comp h, range_comp_subset_range _ _, fun v => congrArg ψ ?_⟩
  simp [edgePoint, planeCoords_zero, planeCoords_one]

variable [T2Space F]

/-- The middle of a chart of the boundary is translated along the edge by a family of
diffeomorphisms that starts at the identity and moves only a compact part of the chart. -/
theorem exists_chartShift : ∃ δ > 0, δ ≤ 1 ∧ ∀ {ψ : EuclideanHalfSpace 2 → F},
    IsPositiveHalfPlaneChart o ψ → ∃ Φ : ℝ → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × F => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∃ C, IsCompact C ∧ C ⊆ range ψ ∧ ∀ a, ∀ x ∉ C, Φ a x = x) ∧
      ∀ v w, |v| < δ → |w| < δ → Φ (w - v) (ψ (edgePoint v)) = ψ (edgePoint w) := by
  obtain ⟨δ₀, hδ₀, hδ₁, hbij⟩ := exists_slideMap_bijective
  refine ⟨δ₀ / 2, by linarith, by linarith, fun {ψ} hψ => ?_⟩
  set χ : ContDiffBump (0 : ℝ) := ⟨δ₀, 2 * δ₀, hδ₀, by linarith⟩ with hχdef
  set c : ℝ → ℝ := fun a => a * χ a with hc
  have hc2 : ∀ a, |c a| ≤ 2 * δ₀ := fun a => by
    rw [hc, abs_mul, abs_of_nonneg χ.nonneg]
    rcases le_or_gt |a| (2 * δ₀) with h | h
    · exact (mul_le_of_le_one_right (abs_nonneg a) χ.le_one).trans h
    · rw [χ.zero_of_le_dist (by simpa [hχdef, Real.dist_eq] using h.le), mul_zero]
      linarith
  have hcs : ContDiff ℝ ∞ c := contDiff_id.mul χ.contDiff
  have hgs : ∀ a, ContDiff ℝ ∞ (slideMap (c a)) := fun a =>
    contDiff_slideMap.comp ((contDiff_const (c := c a)).prodMk contDiff_id)
  set g : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 :=
    fun a => halfPlaneMap (slideMap (c a)) with hg
  have hgv : ∀ a p, (𝓡∂ 2) (g a p) = slideMap (c a) ((𝓡∂ 2) p) := fun a p =>
    coe_halfPlaneMap (mapsTo_slideMap _) p
  have hgbij : ∀ a, Bijective (g a) := fun a => by
    refine ⟨fun x y e => (𝓡∂ 2).injective ((hbij _ (hc2 a)).1.1 ?_), fun y => ?_⟩
    · rw [← hgv, e, hgv]
    · obtain ⟨v, hv⟩ := (hbij _ (hc2 a)).1.2 ((𝓡∂ 2) y)
      have hv0 : 0 ≤ v 0 := by
        rw [(slideMap_apply_zero (c a) v).symm.trans (congrArg (fun u => u 0) hv)]
        exact y.2
      exact ⟨⟨v, hv0⟩, (𝓡∂ 2).injective ((hgv a _).trans hv)⟩
  set C : Set (EuclideanHalfSpace 2) := (𝓡∂ 2) ⁻¹' Metric.closedBall 0 4
  have hgC : ∀ a p, p ∉ C → g a p = p := fun a p hp => by
    refine (𝓡∂ 2).injective ((hgv a p).trans (slideMap_eq_self _ ?_))
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right, not_le] at hp
    by_contra hn
    push Not at hn
    have := EuclideanSpace.norm_sq_eq ((𝓡∂ 2) p)
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at this
    nlinarith [abs_lt.1 hn.1, abs_lt.1 hn.2]
  have : Nonempty (EuclideanHalfSpace 2) := ⟨edgePoint 0⟩
  obtain ⟨Φ, hΦ, hΦψ, hΦid, hΦout⟩ := exists_diffeomorph_extend hψ.1 hψ.2.1
    hψ.bijective_differential (g := g)
    (contMDiff_halfPlaneMap (γ := fun a => slideMap (c a))
      (contDiff_slideMap.comp ((hcs.comp contDiff_fst).prodMk contDiff_snd))
      fun a => mapsTo_slideMap _) hgbij
    (fun a x => by
      rw [hg, mfderiv_halfPlaneMap (hgs a) (mapsTo_slideMap _)]
      exact (hbij _ (hc2 a)).2 _)
    ((𝓡∂ 2).isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 4)) hgC
  refine ⟨Φ, hΦ, hΦid 0 ?_, ⟨ψ '' C,
    ((𝓡∂ 2).isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 4)).image
      hψ.1.continuous, image_subset_range _ _, hΦout⟩, fun v w hv hw => ?_⟩
  · funext p
    refine (𝓡∂ 2).injective ((hgv 0 p).trans ?_)
    simp [hc, slideMap_zero]
  · rw [hΦψ]
    refine congrArg ψ ((𝓡∂ 2).injective ((hgv _ _).trans ?_))
    show slideMap (c (w - v)) (edgePoint v).1 = (edgePoint w).1
    have h1 : χ (w - v) = 1 := χ.one_of_mem_closedBall (by
      simp only [hχdef, Metric.mem_closedBall, Real.dist_eq, sub_zero]
      linarith [abs_sub w v])
    have h2 : slideBump v = 1 := slideBump.one_of_mem_closedBall (by
      simp only [slideBump, Metric.mem_closedBall, Real.dist_eq, sub_zero]
      linarith)
    have h3 : slideBump (0 : ℝ) = 1 := slideBump.one_of_mem_closedBall (by simp [slideBump])
    ext i
    fin_cases i <;> simp [edgePoint_val, hc, h1, h2, h3]

omit [T2Space F] in
/-- A chart moved by such a family stays a positive chart. -/
lemma IsPositiveHalfPlaneChart.map_family {ψ : EuclideanHalfSpace 2 → F}
    (hψ : IsPositiveHalfPlaneChart o ψ) {Φ : ℝ → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × F => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) (a : ℝ) : IsPositiveHalfPlaneChart o (Φ a ∘ ψ) := by
  refine IsPositiveHalfPlaneChart.map (fun x => ?_) hψ
  have key := preservesOrientation_family (x := x) (f := fun z : ℝ × F => Φ (a * z.1) z.2)
    (fun t => ((hΦ.comp ((((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd))).of_le (by simp)).contMDiffAt)
    (fun t => bijective_differential_of_leftInverse
      ((Φ (a * t)).contMDiff.mdifferentiableAt (by simp))
      ((Φ (a * t)).symm.contMDiff.mdifferentiableAt (by simp)) (Φ (a * t)).symm_apply_apply)
    (o.orient x) o ?_
  · simp only [mul_one] at key
    exact key
  · simp only [mul_zero]
    rw [show (fun v => Φ 0 v) = id from funext h0, h0]
    exact isOrientationPreserving_id o x

/-- Finitely many points of a boundary edge lie in one chart. -/
theorem exists_edgeChart_finite {x : F} (hx : (𝓡∂ 2).IsBoundaryPoint x) {A : Set F}
    (hA : A.Finite) (hAx : ∀ y ∈ A, SameBoundaryEdge x y) :
    ∃ ψ, IsPositiveHalfPlaneChart o ψ ∧ insert x A ⊆ range ψ := by
  induction A, hA using Set.Finite.induction_on with
  | empty =>
    obtain ⟨ψ, hψ, hψx, -⟩ := exists_isPositiveHalfPlaneChart (o := o) hx univ_mem
    exact ⟨ψ, hψ, by simpa using ⟨_, hψx⟩⟩
  | @insert y A _ hA ih =>
    obtain ⟨ψ₀, hψ₀, hA₀⟩ := ih fun z hz => hAx z (mem_insert_of_mem _ hz)
    set B := insert x A
    set P : F → Prop := fun z => ∃ ψ, IsPositiveHalfPlaneChart o ψ ∧ insert z B ⊆ range ψ
    set E := connectedComponentIn ((𝓡∂ 2).boundary F) x
    obtain ⟨δ, hδ, -, hshift⟩ := exists_chartShift (F := F) (o := o)
    have hloc : ∀ w ∈ E, ∀ᶠ w' in 𝓝[E] w, P w ↔ P w' := by
      intro w hw
      by_cases hP : P w
      · obtain ⟨ψ, hψ, hs⟩ := hP
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (hψ.1.isOpen_range.mem_nhds (hs (mem_insert _ _)))] with w' hw'
        exact iff_of_true ⟨ψ, hψ, hs⟩
          ⟨ψ, hψ, insert_subset hw' ((subset_insert _ _).trans hs)⟩
      · have hwB : w ∉ B := fun h => hP ⟨ψ₀, hψ₀, insert_subset (hA₀ h) hA₀⟩
        have hwb := connectedComponentIn_subset _ _ hw
        obtain ⟨χ, hχ, hχw, hχB⟩ := exists_isPositiveHalfPlaneChart (o := o) hwb
          ((hA.insert x).isClosed.isOpen_compl.mem_nhds hwB)
        obtain ⟨Φ, hΦ, hΦ0, ⟨C, -, hC, hΦout⟩, hΦv⟩ := hshift hχ
        rw [← edgePoint_zero] at hχw
        have hU : χ '' {p | |p.1 1| < δ} ∈ 𝓝 w := hχw ▸ hχ.1.isOpenMap.image_mem_nhds
          ((isOpen_lt ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).abs
            continuous_const).mem_nhds (by simpa [edgePoint_val] using hδ))
        filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with w' ⟨p, hp, hpw⟩ hw'
        refine iff_of_false hP fun ⟨ψ, hψ, hs⟩ => hP ?_
        have hp0 := hχ.zero_of_isBoundaryPoint
          (hpw ▸ connectedComponentIn_subset ((𝓡∂ 2).boundary F) x hw')
        have hp' : p = edgePoint (p.1 1) := Subtype.ext <| by
          rw [edgePoint_val]
          ext i
          fin_cases i <;> simp [hp0]
        refine ⟨Φ (0 - p.1 1) ∘ ψ, hψ.map_family hΦ hΦ0 _, insert_subset ?_ fun z hz => ?_⟩
        · obtain ⟨q, hq⟩ := hs (mem_insert _ _)
          refine ⟨q, ?_⟩
          rw [comp_apply, hq, ← hpw, ← hχw]
          conv_lhs => rw [hp']
          exact hΦv _ _ hp (by simpa using hδ)
        · obtain ⟨q, hq⟩ := hs (mem_insert_of_mem _ hz)
          refine ⟨q, ?_⟩
          rw [comp_apply, hq]
          exact hΦout _ _ fun h => let ⟨r, hr⟩ := hC h; hχB r (hr ▸ hz)
    have hy := hAx y (mem_insert _ _)
    obtain ⟨ψ, hψ, hs⟩ := ((isPreconnected_connectedComponentIn (x := x)).induction₂'
      (fun u v => P u → P v) (fun w hw => (hloc w hw).mono fun w' h => ⟨h.1, h.2⟩)
      (fun u v w _ _ _ h h' hu => h' (h hu)) (mem_connectedComponentIn hx) hy)
      ⟨ψ₀, hψ₀, insert_subset (hA₀ (mem_insert _ _)) hA₀⟩
    exact ⟨ψ, hψ, (insert_comm x y A).trans_subset hs⟩

end Surface

section Marked

variable {S : MarkedSurface}

/-- The circle of a boundary point of the punctured surface has a marked point. -/
def HasMarkedCircle (x : S.punctured) : Prop :=
  ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary (x : S.carrier)

lemma HasMarkedCircle.of_sameBoundaryEdge {x y : S.punctured} (hx : HasMarkedCircle x)
    (h : SameBoundaryEdge x y) : HasMarkedCircle y := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p, hp, ?_⟩
  set E := connectedComponentIn ((𝓡∂ 2).boundary S.punctured) x
  have hsub : Subtype.val '' E ⊆ S.boundary := image_subset_iff.2 fun z hz =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1
      (connectedComponentIn_subset ((𝓡∂ 2).boundary S.punctured) x hz)
  have hy := (isPreconnected_connectedComponentIn.image _
    continuous_subtype_val.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (mem_connectedComponentIn h.mem_boundary)) hsub (mem_image_of_mem _ h)
  rwa [← connectedComponentIn_eq hy]

variable {ψ : EuclideanHalfSpace 2 → S.punctured}

/-- In a chart the order along the boundary is the reverse of the order of the edge coordinate. -/
theorem IsPositiveHalfPlaneChart.boundaryPrecedes_iff
    (hψ : IsPositiveHalfPlaneChart S.puncturedOrientation ψ) {v w : ℝ}
    (hv : HasMarkedCircle (ψ (edgePoint v))) :
    S.BoundaryPrecedes (ψ (edgePoint v)).1 (ψ (edgePoint w)).1 ↔ w < v := by
  refine ⟨fun h => ?_, hψ.boundaryPrecedes⟩
  rcases lt_trichotomy w v with e | e | e
  · exact e
  · exact absurd (e ▸ h) (MarkedSurface.not_boundaryPrecedes_self hv)
  · exact absurd (hψ.boundaryPrecedes e) (MarkedSurface.not_boundaryPrecedes_symm hv h)

/-- Of two points of a boundary edge one comes before the other. -/
theorem boundaryPrecedes_or {x y : S.punctured} (h : SameBoundaryEdge x y) (hne : x ≠ y) :
    S.BoundaryPrecedes x.1 y.1 ∨ S.BoundaryPrecedes y.1 x.1 := by
  obtain ⟨ψ, hψ, hs⟩ := exists_edgeChart_finite (o := S.puncturedOrientation) h.mem_boundary
    (finite_singleton y) (by simpa)
  obtain ⟨v, hv⟩ := hψ.eq_edgePoint h.mem_boundary (hs (mem_insert _ _))
  obtain ⟨w, hw⟩ := hψ.eq_edgePoint h.symm.mem_boundary (hs (mem_insert_of_mem _ rfl))
  subst hv hw
  rcases lt_or_gt_of_ne (fun e : v = w => hne (by rw [e])) with e | e
  exacts [.inr (hψ.boundaryPrecedes e), .inl (hψ.boundaryPrecedes e)]

/-- A compact part of a boundary edge lies in one chart. -/
theorem exists_edgeChart_compact {x : S.punctured} (hx : (𝓡∂ 2).IsBoundaryPoint x)
    (hm : HasMarkedCircle x) {K : Set S.punctured} (hK : IsCompact K)
    (hKx : ∀ y ∈ K, SameBoundaryEdge x y) :
    ∃ ψ, IsPositiveHalfPlaneChart S.puncturedOrientation ψ ∧ insert x K ⊆ range ψ := by
  choose χ hχ hχy _ using fun y : K =>
    exists_isPositiveHalfPlaneChart (o := S.puncturedOrientation) (hKx _ y.2).symm.mem_boundary
      univ_mem
  have hU : ∀ y : K, χ y '' {p | |p.1 1| < 1} ∈ 𝓝 (y : S.punctured) := fun y => by
    have h := (hχ y).1.isOpenMap.image_mem_nhds (x := edgePoint 0)
      ((isOpen_lt ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).abs
        continuous_const).mem_nhds (show |(edgePoint 0).1 1| < (1 : ℝ) by simp [edgePoint_val]))
    rwa [edgePoint_zero, hχy] at h
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun y hy => χ ⟨y, hy⟩ '' {p | |p.1 1| < 1})
    fun y hy => hU ⟨y, hy⟩
  have hedge : ∀ (y : K) v, SameBoundaryEdge x (χ y (edgePoint v)) := fun y v =>
    (hKx _ y.2).trans (by
      conv_lhs => rw [← hχy y, ← edgePoint_zero]
      exact (hχ y).sameBoundaryEdge_edgePoint 0 v)
  obtain ⟨ψ, hψ, hs⟩ := exists_edgeChart_finite (o := S.puncturedOrientation) hx
    (A := ⋃ y ∈ t, {χ y (edgePoint (-1)), χ y (edgePoint 1)})
    (t.finite_toSet.biUnion fun y _ => toFinite _) (by
      simp only [mem_iUnion₂, mem_insert_iff, mem_singleton_iff]
      rintro z ⟨y, -, rfl | rfl⟩ <;> exact hedge y _)
  refine ⟨ψ, hψ, insert_subset (hs (mem_insert _ _)) fun z hz => ?_⟩
  obtain ⟨y, hyt, p, hp, hpz⟩ := mem_iUnion₂.1 (ht hz)
  set χ' : EuclideanHalfSpace 2 → S.punctured := χ y with hχ'
  have hc := hχ y
  obtain ⟨v₀, hv₀⟩ := hc.eq_edgePoint (hKx z hz).symm.mem_boundary ⟨p, hpz⟩
  have hv₀1 : v₀ ∈ Icc (-1 : ℝ) 1 := by
    have : p = edgePoint v₀ := hc.1.injective (hpz.trans hv₀.symm)
    rw [this] at hp
    simpa [edgePoint_val, abs_le] using le_of_lt (α := ℝ) hp
  have hmem : ∀ b ∈ ({-1, 1} : Set ℝ), χ' (edgePoint b) ∈ range ψ := fun b hb =>
    hs (mem_insert_of_mem _ (mem_iUnion₂.2 ⟨y, hyt, by
      rcases hb with rfl | rfl <;> simp [hχ']⟩))
  obtain ⟨a, ha⟩ := hψ.eq_edgePoint (hc.isBoundaryPoint_edgePoint (-1)) (hmem _ (by simp))
  obtain ⟨b, hb⟩ := hψ.eq_edgePoint (hc.isBoundaryPoint_edgePoint 1) (hmem _ (by simp))
  have hcont : Continuous fun v => χ' (edgePoint v) := hc.1.continuous.comp continuous_edgePoint
  set T := (fun v => χ' (edgePoint v)) ⁻¹' range ψ
  set L := (fun v => χ' (edgePoint v)) ⁻¹' ((fun v => ψ (edgePoint v)) '' uIcc a b)
  have hTo : IsOpen T := hψ.1.isOpen_range.preimage hcont
  have hLc : IsClosed L := (isCompact_uIcc.image
    (hψ.1.continuous.comp continuous_edgePoint)).isClosed.preimage hcont
  have hLT : L ⊆ T := fun v ⟨w, _, hw⟩ => ⟨_, hw⟩
  have hTL : T ∩ Icc (-1) 1 ⊆ L := by
    rintro v ⟨hv, hv1⟩
    obtain ⟨w, hw⟩ := hψ.eq_edgePoint (hc.isBoundaryPoint_edgePoint v) hv
    refine ⟨w, ?_, hw⟩
    have hle : ∀ {s t u r}, ψ (edgePoint s) = χ' (edgePoint u) →
        ψ (edgePoint t) = χ' (edgePoint r) → u ≤ r → s ≤ t := fun {s t u r} hs' ht' hur => by
      rcases hur.eq_or_lt with rfl | hlt
      · have e := congrArg (fun q : EuclideanHalfSpace 2 => q.1 1)
          (hψ.1.injective (hs'.trans ht'.symm))
        simp [edgePoint_val] at e
        exact e.le
      · refine le_of_lt ((hψ.boundaryPrecedes_iff ?_).1 ?_)
        · rw [ht']
          exact hm.of_sameBoundaryEdge (hedge y r)
        · rw [ht', hs']
          exact hc.boundaryPrecedes hlt
    exact Icc_subset_uIcc ⟨hle ha hw hv1.1, hle hw hb hv1.2⟩
  refine hv₀ ▸ (show v₀ ∈ T from by_contra fun hvT => ?_)
  obtain ⟨u, hu, huT, huL⟩ := isPreconnected_Icc T Lᶜ hTo hLc.isOpen_compl
    (fun u _ => (em (u ∈ T)).imp id fun h hL => h (hLT hL))
    ⟨-1, left_mem_Icc.2 (by norm_num), edgePoint a, ha⟩ ⟨v₀, hv₀1, fun h => hvT (hLT h)⟩
  exact huL (hTL ⟨huT, hu⟩)

/-- A compact part of a boundary edge is translated in one coordinate by diffeomorphisms that fix
a neighbourhood of the boundary off the edge. -/
theorem exists_edgeShift {x : S.punctured} (hx : (𝓡∂ 2).IsBoundaryPoint x)
    (hm : HasMarkedCircle x) {K : Set S.punctured} (hK : IsCompact K)
    (hKx : ∀ y ∈ K, SameBoundaryEdge x y) :
    ∃ (ψ : EuclideanHalfSpace 2 → S.punctured) (δ : ℝ)
      (Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured),
      IsPositiveHalfPlaneChart S.puncturedOrientation ψ ∧
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.punctured => Φ p.1 p.2) ∧
      (∀ y, Φ 0 y = y) ∧ (∀ y ∈ insert x K, ∃ v, |v| < δ ∧ ψ (edgePoint v) = y) ∧
      (∀ v w, |v| < δ → |w| < δ → Φ (w - v) (ψ (edgePoint v)) = ψ (edgePoint w)) ∧
      ∀ y, (𝓡∂ 2).IsBoundaryPoint y → ¬SameBoundaryEdge x y →
        ∀ᶠ z in 𝓝 y, ∀ a, Φ a z = z := by
  obtain ⟨ψ₀, hψ₀, hs⟩ := exists_edgeChart_compact hx hm hK hKx
  obtain ⟨δ, hδ, -, hshift⟩ := exists_chartShift (F := S.punctured) (o := S.puncturedOrientation)
  have : Nonempty (EuclideanHalfSpace 2) := ⟨edgePoint 0⟩
  have hco : ∀ y ∈ insert x K, ∃ v, ψ₀ (edgePoint v) = y ∧ (invFun ψ₀ y).1 1 = v := fun y hy => by
    obtain ⟨v, rfl⟩ := hψ₀.eq_edgePoint (by
      rcases hy with rfl | hy
      exacts [hx, (hKx y hy).symm.mem_boundary]) (hs hy)
    exact ⟨v, rfl, by rw [leftInverse_invFun hψ₀.1.injective]; simp [edgePoint_val]⟩
  obtain ⟨R, hR⟩ := (hK.insert x).exists_bound_of_continuousOn
    (f := fun y => (invFun ψ₀ y).1 1) fun y hy => by
    obtain ⟨v, hv, -⟩ := hco y hy
    exact ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).continuousAt.comp
      (hv ▸ (IsPositiveHalfPlaneChart.contMDiffAt_invFun hψ₀ (edgePoint v)).continuousAt)
      |>.continuousWithinAt
  set s := (|R| + 1) / δ
  have hs0 : 0 < s := by positivity
  obtain ⟨ψ, hψ, hrange, hψv⟩ := hψ₀.exists_rescale 0 hs0
  obtain ⟨Φ, hΦ, hΦ0, ⟨C, hC, hCψ, hΦout⟩, hΦv⟩ := hshift hψ
  refine ⟨ψ, δ, Φ, hψ, hΦ, hΦ0, fun y hy => ?_, hΦv, fun y hy hne => ?_⟩
  · obtain ⟨v, hv, hv'⟩ := hco y hy
    refine ⟨v / s, ?_, by rw [hψv, zero_add, mul_div_cancel₀ _ hs0.ne', hv]⟩
    have := hR y hy
    rw [hv', Real.norm_eq_abs] at this
    rw [abs_div, abs_of_pos hs0, div_lt_iff₀ hs0, show δ * s = |R| + 1 by
      rw [mul_div_cancel₀ _ hδ.ne']]
    linarith [le_abs_self R]
  · have hyC : y ∉ C := fun h => hne <| by
      obtain ⟨v, hv⟩ := hψ₀.eq_edgePoint hx (hs (mem_insert _ _))
      obtain ⟨w, hw⟩ := hψ₀.eq_edgePoint hy (hrange (hCψ h))
      exact hv ▸ hw ▸ hψ₀.sameBoundaryEdge_edgePoint v w
    exact eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hyC) fun z hz a => hΦout a z hz

end Marked

end Canon.Skein

end
