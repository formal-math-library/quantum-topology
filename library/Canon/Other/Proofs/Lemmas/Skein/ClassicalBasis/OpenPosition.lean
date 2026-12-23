import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Invariance
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SectionVariant

/-!
# General position is open

Curves close enough to a diagram in general position with a diagram without crossings stay in
general position with it: in every window of parameters they avoid the places where they would lie
on a strand with the slope of the strand. Hence one perturbation is in general position with two
diagrams.

## Main results

* `Canon.MarkedSurface.CurveDiagram.BoxSystem.eventually_isInGeneralPosition`: openness.
* `Canon.MarkedSurface.CurveDiagram.exists_isotopic_isInGeneralPosition₂`: general position with
  two diagrams at once.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B : CurveDiagram S}

/-- A diagram without crossings runs through a box along any strand of it. -/
lemma Box.image_inter_carrier_eq_graph (X : Box A B) (hA : A.IsCrossingless)
    (l : Fin X.numGraphs) : A.image ∩ X.region.carrier = X.region.graph (X.strand l) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hp, hcar⟩
    obtain ⟨j, s, hs, rfl⟩ := mem_image.1 hp
    have hsi : s ∈ innerDomain (A.isArc j) :=
      (mem_innerDomain_or_eq_endParam hs).resolve_right fun hb =>
        (X.region.carrier_subset_freePoints hcar).2 ((A.isTransverse.mem_marked_iff hs).2 hb)
    obtain ⟨l', hl, -⟩ := X.exists_strand j s hsi
      (image_mono (GraphRegion.bandRegion_subset_closedBand _) hcar)
    have := X.numGraphs_le hA
    obtain rfl : l' = l := Fin.ext (by have := l.isLt; have := l'.isLt; omega)
    rw [GraphRegion.carrier_eq] at hcar
    refine ⟨_, hcar.2.1, ?_⟩
    simp only [← hl, GraphRegion.planePoint_eta]
    exact X.region.coords.left_inv hcar.1
  · rintro p hp
    obtain ⟨u, hu, rfl⟩ := id hp
    exact ⟨X.strand_mem l hp, _, (X.isSection l).mem_band hu, rfl⟩

/-- Where a good inner point of the core lies on a strand, the slope is not that of the strand. -/
lemma Box.velocity_ne_of_isGoodAt (X : Box A B) (hA : A.IsCrossingless) {t : ℝ} (ht : t ∈ X.core)
    (hti : t ∈ innerDomain (B.isArc X.curve)) (hg : IsGoodAt A B B.curve X.curve t)
    (l : Fin X.numGraphs) (he : X.point B.curve t 1 = X.strand l (X.point B.curve t 0)) :
    X.velocity B.curve t 1 ≠ derivWithin (X.strand l) (Icc X.region.a X.region.b)
      (X.point B.curve t 0) * X.velocity B.curve t 0 := by
  obtain ⟨⟨htI, htp⟩, hu⟩ := ht
  have hs : B.curve X.curve t ∈ X.region.coords.source :=
    X.source t ⟨Ioo_subset_Icc_self htI, htp⟩
  have hgr : B.curve X.curve t ∈ X.region.graph (X.strand l) := ⟨_, hu, by
    change X.region.coords.invFun (planePoint (X.point B.curve t 0)
      (X.strand l (X.point B.curve t 0))) = _
    rw [← he, GraphRegion.planePoint_eta]
    exact X.region.coords.left_inv hs⟩
  rw [← X.image_inter_carrier_eq_graph hA l] at hgr
  obtain ⟨hp, hcar⟩ := hgr
  obtain ⟨j, s, hsd, hst⟩ := mem_image.1 hp
  have hsi : s ∈ innerDomain (A.isArc j) :=
    (mem_innerDomain_or_eq_endParam hsd).resolve_right fun hb =>
      (X.region.carrier_subset_freePoints hcar).2 (hst ▸ (A.isTransverse.mem_marked_iff hsd).2 hb)
  obtain ⟨l', -, ρ, hρ⟩ := X.exists_strand j s hsi
    (hst ▸ image_mono (GraphRegion.bandRegion_subset_closedBand _) hcar)
  have := X.numGraphs_le hA
  obtain rfl : l' = l := Fin.ext (by have := l.isLt; have := l'.isLt; omega)
  intro hv
  have hli := hg.transverse hti j s hsi hst
  rw [PlaneCoords.linearIndependent_iff hs] at hli
  rw [hst] at hρ
  rw [hρ, LinearIndependent.pair_iff] at hli
  have := hli (-X.velocity B.curve t 0) ρ (by
    ext m; fin_cases m
    · simp [Box.velocity, mul_comm]
    · simp [Box.velocity, Box.point] at hv ⊢
      rw [hv]; ring)
  exact X.monotone t ⟨Ioo_subset_Icc_self htI, htp⟩ (neg_eq_zero.1 this.1)

/-- A good end does not leave with the slope of a strand. -/
lemma Box.IsAtEnd.velocity_ne_of_isGoodAt {X : Box A B} {e : Fin B.numCurves × Bool}
    (hX : X.IsAtEnd e) (hi : B.isArc e.1 = true) (hA : A.IsCrossingless)
    (hg : IsGoodAt A B B.curve e.1 (endParam e.2)) (l : Fin X.numGraphs) :
    X.velocity B.curve (endParam e.2) 1 ≠ derivWithin (X.strand l) (Icc X.region.a X.region.b)
      X.region.a * X.velocity B.curve (endParam e.2) 0 := by
  obtain ⟨j, γ, hj, hjv, hsrc, k, hk, hw⟩ :=
    GraphRegion.exists_end_along (X.isSection l) (X.image_inter_carrier_eq_graph hA l) hX.closes
  set w := X.region.coords.differential X.region.vertex (endVelocity S (B.curve e.1) e.2)
  set σ : ℝ := bif e.2 then -1 else 1
  have hV : w = σ • X.velocity B.curve (endParam e.2) := by
    show X.region.coords.differential _ (σ • _) = _
    rw [map_smul, Box.velocity, hX.curve_eq, hX.vertex_eq, hi]
  intro hv
  have hw1 : w 1 = derivWithin (X.strand l) (Icc X.region.a X.region.b) X.region.a * w 0 := by
    simp only [hV, PiLp.smul_apply, smul_eq_mul, hv]
    ring
  have hw0 : 0 < w 0 := hX.increasing
  refine hg.endDirection hi e.2 rfl j γ hj (hjv.trans hX.vertex_eq.symm) (w 0 / k)
    (div_pos hw0 hk) ?_
  rw [← one_smul ℝ (endVelocity S (B.curve e.1) e.2), X.region.coords.eq_smul_iff hsrc, hw,
    one_smul, smul_smul, div_mul_cancel₀ _ hk.ne']
  refine plane_ext ?_ ?_
  · simp [w]
  · simpa [w, mul_comm] using hw1

namespace BoxSystem

variable (W : BoxSystem A B)

/-- On a piece of a curve in one box close curves are good when the diagram is. -/
private lemma eventually_isGoodAt_piece (hA : A.IsCrossingless)
    (hgood : ∀ i t, IsGoodAt A B B.curve i t) (x : B.ends ⊕ Fin W.numInner) {l : ℤ}
    (hl : IsShift (B.isArc (W.box x).curve) l) {a b : ℝ}
    (hmem : ∀ t ∈ Icc a b, t + l ∈ Ioo (W.box x).left (W.box x).right ∧
      (t ∈ innerDomain (B.isArc (W.box x).curve) → t + l ∈ (W.box x).core)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, B.IsShapedCurves c → W.IsClose η c → W.IsControlled c →
      (∀ t ∈ Icc a b ∩ innerDomain (B.isArc (W.box x).curve),
        c (W.box x).curve (t + l) ∈ (W.box x).region.carrier) →
      ∀ t ∈ Icc a b ∩ paramDomain (B.isArc (W.box x).curve),
        IsGoodAt A B c (W.box x).curve t := by
  set X := W.box x
  set T := Icc a b ∩ paramDomain (B.isArc X.curve)
  have hd : ∀ t ∈ T, t + l ∈ X.domain := fun t ht =>
    ⟨Ioo_subset_Icc_self (hmem t ht.1).1, add_mem_paramDomain hl ht.2⟩
  have hT : IsCompact T :=
    isCompact_Icc.inter_right (by cases B.isArc X.curve <;> simp [paramDomain, isClosed_Icc])
  -- a parameter in the window which is not inner is the end of its box
  have hend : ∀ t ∈ T, t ∉ innerDomain (B.isArc X.curve) → ∃ e : B.ends, x = .inl e ∧ l = 0 ∧
      X.IsAtEnd e.1 ∧ B.isArc e.1.1 = true ∧ t = endParam e.1.2 := by
    intro t ht hti
    obtain ⟨he, β, rfl⟩ := (mem_innerDomain_or_eq_endParam ht.2).resolve_left hti
    have hm := (hmem _ ht.1).1
    have hl0 : l = 0 := hl he
    rw [hl0, Int.cast_zero, add_zero] at hm
    have hx := W.eq_endBox he rfl hm
    refine ⟨_, hx, hl0, ?_, he, rfl⟩
    show (W.box x).IsAtEnd _
    rw [hx]
    exact W.endBox_isAtEnd _
  -- pairs of a point and a velocity on a strand with its slope
  let bad : Fin X.numGraphs → Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := fun j =>
    {p | p.1 0 ∈ Icc X.region.a X.region.b} ∩
      (fun p => (p.1 1 - X.strand j (p.1 0),
        p.2 1 - derivWithin (X.strand j) (Icc X.region.a X.region.b) (p.1 0) * p.2 0)) ⁻¹' {0}
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => p.1 0 :=
    (GraphRegion.continuous_apply 0).comp continuous_fst
  have hbad : ∀ j, IsClosed (bad j) := fun j => by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ (isClosed_Icc.preimage h0)
      isClosed_singleton
    exact (((GraphRegion.continuous_apply 1).comp continuous_fst).continuousOn.sub
      ((X.isSection j).1.continuousOn.comp h0.continuousOn fun p hp => hp)).prodMk
      (((GraphRegion.continuous_apply 1).comp continuous_snd).continuousOn.sub
        ((((X.isSection j).1.continuousOn_derivWithin (uniqueDiffOn_Icc X.region.lt)
          (by simp)).comp h0.continuousOn fun p hp => hp).mul
          ((GraphRegion.continuous_apply 0).comp continuous_snd).continuousOn))
  let P := fun t => (X.point B.curve (t + l), X.velocity B.curve (t + l))
  have hP : ContinuousOn P T :=
    ((X.continuousOn_point B.isShapedCurves X.source).comp
      (continuous_add_const _).continuousOn hd).prodMk
      ((X.continuousOn_velocity B.isShapedCurves (W.uniqueDiffOn_domain x) X.source).comp
        (continuous_add_const _).continuousOn hd)
  obtain ⟨η₀, hη₀, hmar⟩ := (hT.image_of_continuousOn hP).exists_cthickening_subset_open
    (isClosed_iUnion_of_finite hbad).isOpen_compl (by
      rintro _ ⟨t, ht, rfl⟩
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      intro j hj
      simp only [bad, P, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff,
        Prod.mk_eq_zero, sub_eq_zero] at hj
      by_cases hti : t ∈ innerDomain (B.isArc X.curve)
      · exact X.velocity_ne_of_isGoodAt hA ((hmem t ht.1).2 hti)
          (innerDomain_add hl hti) (hgood _ _) j hj.2.1 hj.2.2
      · obtain ⟨e, -, hl0, hX, he, rfl⟩ := hend t ht hti
        simp only [hl0, Int.cast_zero, add_zero] at hj
        rw [show X.point B.curve (endParam e.1.2) 0 = X.region.a by
          rw [Box.point, hX.curve_eq, hX.vertex_eq, hX.apply_vertex]; simp [planePoint]] at hj
        exact hX.velocity_ne_of_isGoodAt he hA (hgood _ _) j hj.2.2)
  filter_upwards [eventually_le_of_pos hη₀] with η hη c hc hcl hctl hcar t ht
  obtain ⟨-, hp, hv⟩ := hcl.isCloseOn x _ (hd t ht)
  have hout : ∀ j, (X.point c (t + l), X.velocity c (t + l)) ∉ bad j := fun j hj =>
    hmar (mem_cthickening_of_dist_le _ (P t) η₀ _ (mem_image_of_mem P ht) (by
      rw [dist_eq_norm, Prod.norm_def, max_le_iff]
      exact ⟨hp.trans hη, hv.trans hη⟩)) (mem_iUnion.2 ⟨j, hj⟩)
  by_cases hti : t ∈ innerDomain (B.isArc X.curve)
  · have hcar' := hcar t ⟨ht.1, hti⟩
    refine .of_add hc hl (Box.isGoodAt_of_mem_carrier (X := X)
      (innerDomain_add hl hti) hcar' ?_ fun j h1 h2 => hout j ?_)
    · rw [crossingPoints_eq_empty_iff.2 hA]
      exact id
    · rw [GraphRegion.carrier_eq] at hcar'
      exact ⟨Ioo_subset_Icc_self hcar'.2.1,
        Prod.ext (sub_eq_zero.2 h1) (sub_eq_zero.2 h2)⟩
  · obtain ⟨e, hx, hl0, hX, he, rfl⟩ := hend t ht hti
    simp only [hl0, Int.cast_zero, add_zero] at hout
    have hvc : c e.1.1 (endParam e.1.2) = X.region.vertex :=
      (hcl.1 _ e.2).trans hX.vertex_eq
    have hpt : X.point c (endParam e.1.2) = planePoint X.region.a (X.region.lo X.region.a) := by
      rw [Box.point, hX.curve_eq, hvc, hX.apply_vertex]
    obtain ⟨hw, hslope⟩ := hctl.end_slope e
    have hbox : W.endBox e = X := by
      show W.endBox e = W.box x
      rw [hx]; rfl
    rw [hbox] at hw hslope
    rw [hX.curve_eq]
    refine hX.isGoodAt he hvc hw hslope fun j hj => hout j ⟨?_, Prod.ext ?_ ?_⟩
    · simpa [hpt, planePoint] using X.region.lt.le
    · simp [hpt, planePoint, ((X.isSection j).2.2.2 hX.closes).1]
    · rw [endVelocity, map_smul] at hj
      simp only [PiLp.smul_apply, smul_eq_mul] at hj
      have hV : X.velocity c (endParam e.1.2) = X.region.coords.differential X.region.vertex
          (curveVelocityWithin S true (c e.1.1) (endParam e.1.2)) := by
        rw [Box.velocity, hX.curve_eq, hvc, he]
      refine sub_eq_zero.2 ?_
      simp only [hpt, hV, planePoint_apply_zero]
      refine mul_left_cancel₀ (a := bif e.1.2 then (-1 : ℝ) else 1) (by cases e.1.2 <;> simp) ?_
      rw [hj]
      ring

/-- Curves close enough to a diagram which is good at all places are good at all places. -/
theorem eventually_isGoodAt (hA : A.IsCrossingless)
    (hgood : ∀ i t, IsGoodAt A B B.curve i t) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, B.IsShapedCurves c → W.IsClose η c →
      W.IsControlled c ∧ ∀ i, ∀ t ∈ paramDomain (B.isArc i), IsGoodAt A B c i t := by
  obtain ⟨D⟩ := W.nonempty_windows
  suffices key : ∀ i, ∀ k ≤ D.num i, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, B.IsShapedCurves c →
      W.IsClose η c → W.IsControlled c →
      (∀ t ∈ Icc (((k : ℝ) - 3) / D.num i) (((k : ℝ) + 3) / D.num i) ∩ innerDomain (B.isArc i),
        c i (t + D.shift i k) ∈ (W.box (D.box i k)).region.carrier) →
      ∀ t ∈ Icc (((k : ℝ) - 1) / D.num i) (((k : ℝ) + 1) / D.num i) ∩ paramDomain (B.isArc i),
        IsGoodAt A B c i t by
    filter_upwards [D.eventually_mem_carrier,
      eventually_all.2 fun i => eventually_all.2 fun k : Fin (D.num i + 1) =>
        key i k (Nat.lt_succ_iff.1 k.2)] with η h1 h2 c hc hcl
    obtain ⟨hctl, hcar⟩ := h1 c hc hcl
    refine ⟨hctl, fun i t ht => ?_⟩
    obtain ⟨m, hm, htm⟩ : ∃ m : ℤ, IsShift (B.isArc i) m ∧ t + m ∈ Icc (0 : ℝ) 1 := by
      cases hi : B.isArc i
      · exact ⟨-⌊t⌋, isShift_of_eq_false rfl _, by push_cast; linarith [Int.floor_le t],
          by push_cast; linarith [Int.lt_floor_add_one t]⟩
      · exact ⟨0, fun _ => rfl, by simpa [hi, paramDomain] using ht⟩
    have hN : (0 : ℝ) < D.num i := Nat.cast_pos.2 (by have := D.le_num i; omega)
    have hk : ⌊(t + m) * D.num i⌋₊ ≤ D.num i :=
      Nat.floor_le_of_le (mul_le_of_le_one_left hN.le htm.2)
    refine .of_add hc hm (h2 i ⟨_, Nat.lt_succ_of_le hk⟩ c hc hcl hctl (hcar i _ hk) _
      ⟨⟨?_, ?_⟩, add_mem_paramDomain hm ht⟩)
    · rw [div_le_iff₀ hN]
      linarith [Nat.floor_le (mul_nonneg htm.1 hN.le)]
    · rw [le_div_iff₀ hN]
      linarith [Nat.lt_floor_add_one ((t + m) * D.num i)]
  intro i k hk
  have hi := D.curve_eq i k hk
  have hwide : Icc (((k : ℝ) - 1) / D.num i) (((k : ℝ) + 1) / D.num i) ⊆
      Icc (((k : ℝ) - 3) / D.num i) (((k : ℝ) + 3) / D.num i) :=
    Icc_subset_Icc (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  filter_upwards [W.eventually_isGoodAt_piece hA hgood (D.box i k) (l := D.shift i k)
    (hi.symm ▸ D.isShift i k hk) fun t ht => hi.symm ▸ D.mem i k hk t (hwide ht)]
    with η h c hc hcl hctl hcar
  rw [hi] at h
  exact h c hc hcl hctl fun t ht => hcar t ⟨hwide ht.1, ht.2⟩

/-- Curves close enough to a diagram in general position with a diagram without crossings are in
general position with it. -/
theorem eventually_isInGeneralPosition (hA : A.IsCrossingless) (hgp : A.IsInGeneralPosition B) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, B.IsShapedCurves c → W.IsClose η c →
      ∃ h : W.IsControlled c, A.IsInGeneralPosition h.diagram := by
  obtain ⟨η, hctl, hη⟩ := (W.exists_isControlled.and self_mem_nhdsWithin).exists
  have hself := hctl _ B.isShapedCurves (W.isClose_self (le_of_lt hη))
  filter_upwards [W.eventually_isGoodAt hA fun i t =>
    hself.isGoodAt_of_isInGeneralPosition hA hgp] with η h c hc hcl
  exact ⟨(h c hc hcl).1, (h c hc hcl).1.isInGeneralPosition (h c hc hcl).2⟩

end BoxSystem

/-- Every diagram without crossings is isotopic to one in general position with two given ones,
the first without crossings. -/
theorem exists_isotopic_isInGeneralPosition₂ {H : CurveDiagram S} (H' : CurveDiagram S)
    (hB : B.IsCrossingless) (hH : H.IsCrossingless) :
    ∃ B', B.IsIsotopic B' ∧ B'.IsCrossingless ∧ H.IsInGeneralPosition B' ∧
      H'.IsInGeneralPosition B' := by
  obtain ⟨B₁, hiso, hB₁, hgp⟩ := exists_isotopic_isInGeneralPosition H hB
  obtain ⟨W⟩ := nonempty_boxSystem H hB₁
  obtain ⟨W'⟩ := nonempty_boxSystem H' hB₁
  obtain ⟨η, hη, hη0⟩ :=
    ((W.eventually_isInGeneralPosition hH hgp).and self_mem_nhdsWithin).exists
  obtain ⟨η', -, hp⟩ : ∃ η', _ ∧ _ := W'.exists_perturbation_self.exists
  obtain ⟨c', h', ⟨η₁, hη₁, hcl⟩, -, hgp', hiso'⟩ := hp (fun c => ∃ η₁ < η, W.IsClose η₁ c)
    (W.isOpenInFamilies_isClose η) ⟨0, hη0, W.isClose_self le_rfl⟩
  obtain ⟨h, hg⟩ := hη c' h'.shaped ⟨hcl.1, fun x => (hcl.isCloseOn x).mono hη₁.le⟩
  exact ⟨h'.diagram, Relation.EqvGen.trans _ _ _ hiso hiso', h'.isCrossingless_diagram, hg, hgp'⟩

end Canon.MarkedSurface.CurveDiagram

end
