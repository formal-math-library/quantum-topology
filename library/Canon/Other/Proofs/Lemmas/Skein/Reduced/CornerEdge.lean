import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerWindows
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.PositivePosition

/-!
# The edge after a corner begins at the corner

When the edges before and after a marked point are one edge, its points after the marked point
come first on it, so a point after the marked point comes before each point before it. And every
boundary edge of a circle with marked points begins after a marked point.

## Main results

* `Canon.Skein.IsCornerChart.boundaryPrecedes_after_before`
* `Canon.Skein.exists_cornerChart_sameBoundaryEdge`
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {S : MarkedSurface}

/-- Two charts with a common point on their edges: as far as the edge of the first does not pass a
given point of the second, it stays between the common point and that one. -/
lemma mem_image_edgePoint_uIcc {χ φ : EuclideanHalfSpace 2 → S.punctured}
    (hχ : IsPositiveHalfPlaneChart S.puncturedOrientation χ)
    (hφ : IsPositiveHalfPlaneChart S.puncturedOrientation φ) {s s' a b : ℝ}
    (e : χ (edgePoint s) = φ (edgePoint a)) (hm : HasMarkedCircle (φ (edgePoint a)))
    (hdir : (s < s' ∧ a < b) ∨ (s' < s ∧ b < a))
    (hne : ∀ v ∈ uIcc s s', χ (edgePoint v) ≠ φ (edgePoint b)) :
    χ (edgePoint s') ∈ (fun v => φ (edgePoint v)) '' uIcc a b := by
  have hK : IsCompact ((fun v => φ (edgePoint v)) '' uIcc a b) :=
    isCompact_uIcc.image (hφ.1.continuous.comp continuous_edgePoint)
  have hL : IsCompact ((fun v => χ (edgePoint v)) '' uIcc s s') :=
    isCompact_uIcc.image (hχ.1.continuous.comp continuous_edgePoint)
  have hsφ : ∀ v, SameBoundaryEdge (φ (edgePoint a)) (φ (edgePoint v)) :=
    hφ.sameBoundaryEdge_edgePoint a
  have hsχ : ∀ v, SameBoundaryEdge (φ (edgePoint a)) (χ (edgePoint v)) := fun v => by
    rw [← e]
    exact hχ.sameBoundaryEdge_edgePoint s v
  obtain ⟨θ, hθ, hr⟩ := exists_edgeChart_compact (hφ.isBoundaryPoint_edgePoint a) hm
    (hK.union hL) (by rintro _ (⟨v, -, rfl⟩ | ⟨v, -, rfl⟩); exacts [hsφ v, hsχ v])
  set A : ℝ → ℝ := fun v => (Function.invFun θ (φ (edgePoint v))).1 1
  set B : ℝ → ℝ := fun v => (Function.invFun θ (χ (edgePoint v))).1 1
  have hin : ∀ {x : S.punctured}, x ∈ range θ → (𝓡∂ 2).IsBoundaryPoint x →
      θ (edgePoint ((Function.invFun θ x).1 1)) = x := fun {x} hx hxb => by
    obtain ⟨v, rfl⟩ := hθ.eq_edgePoint hxb hx
    rw [Function.leftInverse_invFun hθ.1.injective, edgePoint_val]
    simp
  have hAr : ∀ v ∈ uIcc a b, φ (edgePoint v) ∈ range θ := fun v hv =>
    hr (mem_insert_of_mem _ (.inl ⟨v, hv, rfl⟩))
  have hBr : ∀ v ∈ uIcc s s', χ (edgePoint v) ∈ range θ := fun v hv =>
    hr (mem_insert_of_mem _ (.inr ⟨v, hv, rfl⟩))
  have hA : ∀ v ∈ uIcc a b, θ (edgePoint (A v)) = φ (edgePoint v) := fun v hv =>
    hin (hAr v hv) (hφ.isBoundaryPoint_edgePoint v)
  have hB : ∀ v ∈ uIcc s s', θ (edgePoint (B v)) = χ (edgePoint v) := fun v hv =>
    hin (hBr v hv) (hχ.isBoundaryPoint_edgePoint v)
  have hcont : ∀ {g : ℝ → S.punctured}, Continuous g → ∀ {I : Set ℝ},
      (∀ v ∈ I, g v ∈ range θ) → ContinuousOn (fun v => (Function.invFun θ (g v)).1 1) I :=
    fun {g} hg {I} hgs v hv => by
      obtain ⟨x, hx⟩ := hgs v hv
      have h1 : ContinuousAt (Function.invFun θ) (g v) := by
        have := (hθ.contMDiffAt_invFun x).continuousAt
        rwa [hx] at this
      exact (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).continuousAt.comp
        (h1.comp hg.continuousAt)).continuousWithinAt
  have hlt : ∀ {g : EuclideanHalfSpace 2 → S.punctured},
      IsPositiveHalfPlaneChart S.puncturedOrientation g → ∀ {C : ℝ → ℝ} {v w : ℝ},
      θ (edgePoint (C v)) = g (edgePoint v) → θ (edgePoint (C w)) = g (edgePoint w) →
      SameBoundaryEdge (φ (edgePoint a)) (g (edgePoint w)) → v < w → C v < C w :=
    fun {g} hg {C v w} hv hw hs hvw => (hθ.boundaryPrecedes_iff (hw ▸ hm.of_sameBoundaryEdge hs)).1
      (by rw [hv, hw]; exact hg.boundaryPrecedes hvw)
  have eA : A a = B s := congrArg (fun x => (Function.invFun θ x).1 1) e.symm
  -- both arcs leave the common point in one direction
  have hor : B s' ∈ uIcc (A a) (A b) ∨ A b ∈ uIcc (B s) (B s') := by
    rcases hdir with ⟨hs, hab⟩ | ⟨hs, hab⟩
    · have h₁ := hlt hχ (hB _ left_mem_uIcc) (hB _ right_mem_uIcc) (hsχ s') hs
      have h₂ := hlt hφ (hA _ left_mem_uIcc) (hA _ right_mem_uIcc) (hsφ b) hab
      rcases le_total (B s') (A b) with h | h
      exacts [.inl (mem_uIcc.2 (.inl ⟨eA.le.trans h₁.le, h⟩)),
        .inr (mem_uIcc.2 (.inl ⟨eA.ge.trans h₂.le, h⟩))]
    · have h₁ := hlt hχ (hB _ right_mem_uIcc) (hB _ left_mem_uIcc) (hsχ s) hs
      have h₂ := hlt hφ (hA _ right_mem_uIcc) (hA _ left_mem_uIcc) (hsφ a) hab
      rcases le_total (A b) (B s') with h | h
      exacts [.inl (mem_uIcc.2 (.inr ⟨h, h₁.le.trans eA.ge⟩)),
        .inr (mem_uIcc.2 (.inr ⟨h, h₂.le.trans eA.le⟩))]
  rcases hor with h | h
  · obtain ⟨v, hv, e'⟩ := intermediate_value_uIcc
      (hcont (hφ.1.continuous.comp continuous_edgePoint) hAr) h
    replace e' : A v = B s' := e'
    refine ⟨v, hv, ?_⟩
    show φ (edgePoint v) = _
    rw [← hA v hv, e', hB _ right_mem_uIcc]
  · obtain ⟨v, hv, e'⟩ := intermediate_value_uIcc
      (hcont (hχ.1.continuous.comp continuous_edgePoint) hBr) h
    replace e' : B v = A b := e'
    exact absurd (by rw [← hB v hv, e', hA _ right_mem_uIcc]) (hne v hv)

namespace IsCornerChart

variable {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}
  (hψ : IsCornerChart S p ψ)

/-- The points after the marked point form a half line in the chart off the edge before it. -/
lemma exists_offEdgeChart_edgePoint (y : ℝ) :
    hψ.offEdgeChart (edgePoint (-y)) = hψ.wedgePoint 1 y := by
  obtain ⟨v, hv, e⟩ := hψ.exists_offEdgeChart_eq (right_mem_Ioc.2 zero_lt_one) y
  have hb : (𝓡∂ 2).IsBoundaryPoint (hψ.wedgePoint 1 y) := by
    rw [(𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val, hψ.val_wedgePoint (right_mem_Icc.2
      zero_le_one), hψ.chart.isBoundaryPoint_iff, isBoundaryPoint_halfPlane,
      planeCoords_zero (wedgeX_nonneg (right_mem_Icc.2 zero_le_one) _)]
    exact wedgeX_of_edge (.inr rfl) y
  have h0 := hψ.isPositiveHalfPlaneChart_offEdgeChart.zero_of_isBoundaryPoint (e ▸ hb)
  rw [← e]
  congr 1
  refine Subtype.ext ?_
  rw [edgePoint_val]
  ext i
  fin_cases i
  · simpa using h0.symm
  · simpa using hv.symm

/-- The boundary circle of a point next to a marked point has that marked point. -/
lemma hasMarkedCircle_wedgePoint (y : ℝ) : HasMarkedCircle (hψ.wedgePoint 1 y) := by
  refine ⟨p, hψ.mem, ?_⟩
  refine (isPreconnected_range (hψ.chart.1.continuous.comp
    continuous_edgePoint)).subset_connectedComponentIn ⟨-exp y, ?_⟩
      (range_subset_iff.2 fun t => ?_) ⟨0, ?_⟩
  · show ψ (edgePoint _) = _
    rw [hψ.val_wedgePoint (right_mem_Icc.2 zero_le_one)]
    congr 1
    refine Subtype.ext ?_
    rw [edgePoint_val]
    have hx := wedgeX_of_edge (x := 1) (.inr rfl) y
    ext i
    fin_cases i
    · simp [hx, planeCoords_zero (le_refl (0 : ℝ))]
    · simp [planeCoords_one hx.ge, wedgeY]
  · exact hψ.chart.isBoundaryPoint_iff.2 ((isBoundaryPoint_halfPlane _).2 (by simp [edgePoint_val]))
  · show ψ (edgePoint 0) = p
    rw [edgePoint_zero]
    exact hψ.origin

/-- The point of the edge of the chart at a coordinate, as a point about the marked point. -/
lemma val_wedgePoint_edge (y : ℝ) :
    (hψ.wedgePoint 1 y).1 = ψ (edgePoint (-exp y)) ∧ (hψ.wedgePoint 0 y).1 = ψ (edgePoint (exp y))
        := by
  constructor <;>
  · rw [hψ.val_wedgePoint (by simp)]
    congr 1
    refine Subtype.ext ?_
    rw [edgePoint_val, wedgeX_of_edge (by simp)]
    ext i
    fin_cases i
    · simp [planeCoords_zero (le_refl (0 : ℝ))]
    · simp [planeCoords_one (le_refl (0 : ℝ)), wedgeY]

/-- The points before the marked point form a line in the window at their edge. -/
lemma cornerWindow_edgePoint (y : ℝ) : hψ.cornerWindow (edgePoint y) = hψ.wedgePoint 0 y := by
  rw [hψ.cornerWindow_eq]
  congr 1 <;> simp [edgePoint_val, windowX, Bigon.wideRamp_of_abs_le]

include hψ in
/-- The marked point is the limit of the edge of the chart at coordinates of either sign. -/
lemma tendsto_edgePoint {c : ℝ} : Tendsto (fun y => ψ (edgePoint (c * exp y))) atBot (𝓝 p) := by
  have h0 : ψ (edgePoint 0) = p := by rw [edgePoint_zero]; exact hψ.origin
  refine h0 ▸ ((hψ.chart.1.continuous.comp continuous_edgePoint).tendsto 0).comp ?_
  simpa using tendsto_exp_atBot.const_mul c

/-- If one edge lies on both sides of a marked point, a point after it comes before each point
before it. -/
theorem boundaryPrecedes_after_before (y z : ℝ)
    (h : SameBoundaryEdge (hψ.wedgePoint 1 y) (hψ.wedgePoint 0 z)) :
    S.BoundaryPrecedes (hψ.wedgePoint 1 y).1 (hψ.wedgePoint 0 z).1 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hoff := hψ.isPositiveHalfPlaneChart_offEdgeChart
  have hmy : ∀ y', HasMarkedCircle (hψ.wedgePoint 1 y') := hψ.hasMarkedCircle_wedgePoint
  have hne : ∀ y', hψ.wedgePoint 1 y' ≠ hψ.wedgePoint 0 z := fun y' e =>
    one_ne_zero (hψ.wedgePoint_inj h11 h01 e).1
  rcases boundaryPrecedes_or h (hne y) with hlt | hlt
  · exact hlt
  exfalso
  -- a chart with the two points on its edge, and all of the edge between them
  obtain ⟨φ₀, hφ₀, hr₀⟩ := exists_edgeChart_finite (o := S.puncturedOrientation) h.mem_boundary
    (finite_singleton (hψ.wedgePoint 0 z)) (by simpa)
  obtain ⟨a, ha⟩ := hφ₀.eq_edgePoint h.mem_boundary (hr₀ (mem_insert _ _))
  obtain ⟨b, hb⟩ := hφ₀.eq_edgePoint h.symm.mem_boundary (hr₀ (mem_insert_of_mem _ rfl))
  have hab : a < b := (hφ₀.boundaryPrecedes_iff (hb ▸ (hmy y).of_sameBoundaryEdge h)).1
    (by rw [ha, hb]; exact hlt)
  set K := (fun v => φ₀ (edgePoint v)) '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image (hφ₀.1.continuous.comp continuous_edgePoint)
  -- all points after the marked point and nearer to it lie between the two
  have key : ∀ y' < y, hψ.wedgePoint 1 y' ∈ K := by
    intro y' hy'
    obtain ⟨v, hv, e⟩ := mem_image_edgePoint_uIcc hoff hφ₀ (s := -y) (s' := -y') (a := a) (b := b)
      (by rw [ha, hψ.exists_offEdgeChart_edgePoint]) (ha ▸ hmy y)
      (.inl ⟨by linarith, hab⟩) fun v _ => by
        rw [← neg_neg v, hψ.exists_offEdgeChart_edgePoint, hb]
        exact hne (-v)
    exact ⟨v, uIcc_of_le hab.le ▸ hv, e.trans (hψ.exists_offEdgeChart_edgePoint y')⟩
  -- the marked point is their limit
  have hlim : Tendsto (fun y' => (hψ.wedgePoint 1 y').1) atBot (𝓝 p) := by
    simpa [(hψ.val_wedgePoint_edge _).1] using hψ.tendsto_edgePoint (c := -1)
  have hmem : p ∈ Subtype.val '' K := by
    refine (hK.image continuous_subtype_val).isClosed.mem_of_tendsto hlim ?_
    filter_upwards [Iio_mem_atBot y] with y' hy' using ⟨_, key y' hy', rfl⟩
  obtain ⟨x, -, hx⟩ := hmem
  exact x.2 (hx ▸ hψ.mem)

end IsCornerChart

/-- The edge of a boundary point whose circle has a marked point begins after a marked point. -/
theorem exists_cornerChart_sameBoundaryEdge {z : S.punctured} (hz : (𝓡∂ 2).IsBoundaryPoint z)
    (hm : HasMarkedCircle z) :
    ∃ (p : S.carrier) (ψ : EuclideanHalfSpace 2 → S.carrier) (hψ : IsCornerChart S p ψ),
      SameBoundaryEdge (hψ.wedgePoint 1 0) z := by
  set B : Set S.punctured := {w | S.BoundaryPrecedes w.1 z.1}
  have hBE : ∀ w ∈ B, SameBoundaryEdge z w := fun w hw =>
    (sameBoundaryEdge_of_boundaryPrecedes hw).symm
  -- the part of the edge before the point reaches a marked point
  obtain ⟨p, hpm, hpB⟩ : ∃ p ∈ S.marked, p ∈ closure (Subtype.val '' B) := by
    by_contra hno
    push Not at hno
    set K : Set S.punctured := Subtype.val ⁻¹' closure (Subtype.val '' B)
    have hK : IsCompact K := by
      refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
      erw [image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_left.2 fun x hx hm' => hno x hm' hx]
      exact isClosed_closure.isCompact
    have hKE : ∀ w ∈ K, SameBoundaryEdge z w := fun w hw => by
      have hcl : closure (connectedComponentIn ((𝓡∂ 2).boundary S.punctured) z) ⊆
          connectedComponentIn ((𝓡∂ 2).boundary S.punctured) z :=
        isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure (mem_connectedComponentIn hz)) (closure_minimal
            (connectedComponentIn_subset _ _) ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)))
      refine hcl (closure_mono hBE ?_)
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      exact hw
    obtain ⟨θ, hθ, hr⟩ := exists_edgeChart_compact hz hm hK hKE
    obtain ⟨a, ha⟩ := hθ.eq_edgePoint hz (hr (mem_insert _ _))
    have hc : IsCompact (θ ⁻¹' K) :=
      hθ.1.isInducing.isCompact_preimage' hK fun w hw => hr (mem_insert_of_mem _ hw)
    obtain ⟨M, hM⟩ := (hc.image ((PiLp.continuous_apply 2 _ 1).comp
      continuous_subtype_val)).bddAbove
    have hmem : edgePoint (max a M + 1) ∈ θ ⁻¹' K := by
      refine subset_closure ⟨_, ?_, rfl⟩
      show S.BoundaryPrecedes _ z.1
      rw [← ha]
      exact hθ.boundaryPrecedes (by linarith [le_max_left a M])
    have := hM ⟨_, hmem, rfl⟩
    simp [edgePoint_val] at this
    linarith [le_max_right a M]
  have hpb : p ∈ S.boundary := by
    refine closure_minimal (image_subset_iff.2 fun w hw => ?_) ?_ hpB
    · exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (hBE w hw).symm.mem_boundary
    · exact (𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)
  obtain ⟨ψ, hψ⟩ := exists_isCornerChart hpm hpb
  refine ⟨p, ψ, hψ, ?_⟩
  have hoff := hψ.isPositiveHalfPlaneChart_offEdgeChart
  have hafter : ∀ w : S.punctured, ∀ t < 0, w.1 = ψ (edgePoint t) →
      SameBoundaryEdge (hψ.wedgePoint 1 0) w := fun w t ht e => by
    have he : hψ.wedgePoint 1 (log (-t)) = w :=
      Subtype.ext (by rw [(hψ.val_wedgePoint_edge _).1, exp_log (neg_pos.2 ht), neg_neg, e])
    rw [← he, ← hψ.exists_offEdgeChart_edgePoint, ← hψ.exists_offEdgeChart_edgePoint]
    exact hoff.sameBoundaryEdge_edgePoint _ _
  -- a bound below the coordinate of the point, if it is before the marked point
  obtain ⟨d, hd, hdz⟩ : ∃ d : ℝ, 0 < d ∧ ∀ t, 0 < t → z.1 = ψ (edgePoint t) → d ≤ t := by
    by_cases hex : ∃ t, 0 < t ∧ z.1 = ψ (edgePoint t)
    · obtain ⟨t, ht, e⟩ := hex
      refine ⟨t, ht, fun t' _ e' => le_of_eq ?_⟩
      simpa [edgePoint_val] using
        congrArg (fun v : EuclideanHalfSpace 2 => v.1 1) (hψ.chart.1.injective (e.symm.trans e'))
    · exact ⟨1, one_pos, fun t ht e => absurd ⟨t, ht, e⟩ hex⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, w, hw, hwv⟩ := mem_closure_iff_nhds.1 hpB
    (ψ '' {v | |v.1 1| < d}) (by
      rw [← hψ.origin, ← edgePoint_zero]
      refine hψ.chart.1.isOpenMap.image_mem_nhds ((isOpen_lt ((PiLp.continuous_apply 2 _ 1).comp
        continuous_subtype_val).abs continuous_const).mem_nhds ?_)
      simpa [edgePoint_val] using hd)
  obtain ⟨t, ht⟩ := hψ.chart.eq_edgePoint
    ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (hBE w hw).symm.mem_boundary)
    ⟨v, hwv.symm⟩
  have htd : |t| < d := by
    have := hψ.chart.1.injective (ht.trans hwv)
    rw [← this] at hv
    simpa [edgePoint_val] using hv
  rcases lt_trichotomy t 0 with h | h | h
  · exact (hafter w t h ht.symm).trans (hBE w hw).symm
  · rw [h, edgePoint_zero, hψ.origin] at ht
    exact absurd (ht ▸ hψ.mem) w.2
  exfalso
  -- otherwise the edge before the marked point would not get past the point
  obtain ⟨φ, hφ, hr⟩ := exists_edgeChart_finite (o := S.puncturedOrientation)
    (hBE w hw).symm.mem_boundary (finite_singleton z) (by simpa using (hBE w hw).symm)
  obtain ⟨a, ha⟩ := hφ.eq_edgePoint (hBE w hw).symm.mem_boundary (hr (mem_insert _ _))
  obtain ⟨b, hb⟩ := hφ.eq_edgePoint hz (hr (mem_insert_of_mem _ rfl))
  have hmw : HasMarkedCircle w := hm.of_sameBoundaryEdge (hBE w hw)
  have hab : b < a := (hφ.boundaryPrecedes_iff (ha ▸ hmw)).1 (by rw [ha, hb]; exact hw)
  have hew : hψ.wedgePoint 0 (log t) = w :=
    Subtype.ext (by rw [(hψ.val_wedgePoint_edge _).2, exp_log h, ht])
  have hK : IsCompact ((fun v => φ (edgePoint v)) '' uIcc a b) :=
    isCompact_uIcc.image (hφ.1.continuous.comp continuous_edgePoint)
  have hmem : p ∈ Subtype.val '' ((fun v => φ (edgePoint v)) '' uIcc a b) := by
    refine (hK.image continuous_subtype_val).isClosed.mem_of_tendsto
      (hψ.tendsto_edgePoint (c := 1)) ?_
    filter_upwards [Iio_mem_atBot (log t)] with y hy
    refine ⟨_, mem_image_edgePoint_uIcc hψ.isPositiveHalfPlaneChart_cornerWindow hφ
      (s := log t) (s' := y) (a := a) (b := b) (by rw [hψ.cornerWindow_edgePoint, hew, ha])
      (ha ▸ hmw) (.inr ⟨hy, hab⟩) fun v hv e => ?_, ?_⟩
    · rw [hψ.cornerWindow_edgePoint, hb] at e
      have h1 := hdz _ (exp_pos v) (by rw [← e, (hψ.val_wedgePoint_edge _).2])
      rw [uIcc_of_ge (le_of_lt hy)] at hv
      have h2 := (exp_le_exp.2 hv.2).trans_eq (exp_log h)
      linarith [(abs_lt.1 htd).2]
    · rw [hψ.cornerWindow_edgePoint, (hψ.val_wedgePoint_edge _).2, one_mul]
  obtain ⟨x, -, hx⟩ := hmem
  exact x.2 (hx ▸ hψ.mem)

end Canon.Skein

end
