import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EndPairs
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.LinkFamily
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftClass

/-!
# The slid tangle of a link depends only on its homotopy class

In a family of links of one shape valid heights stay valid for nearby times, so nearby links have
isotopic slid tangles; the order of the ends along the edges is constant, so the endpoint twist
and the number of pairs of ends are constant too.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Skein Skein.Shift

variable {S : MarkedSurface}

namespace ShiftBoxes

variable (B : ShiftBoxes S)

/-- The class of the slid tangle of a link, at any heights. -/
def shiftClass (L : Link S) : TangleClass S.punctured :=
  TangleClass.mk
      (B.shiftTangle L _ (exists_shiftField B L).choose_spec.isShiftHeight.toIsLinkHeight)

lemma shiftClass_eq {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} (H : IsShiftHeight B L h) :
    B.shiftClass L = TangleClass.mk (B.shiftTangle L h H.toIsLinkHeight) :=
  Quotient.sound (B.shiftTangle_isIsotopic (exists_shiftField B L).choose_spec.isShiftHeight H)

lemma shiftClass_eq_of_eq {L L' : Link S} (h : L.image = L'.image)
    (h' : ∀ x, x ∉ S.marked → L.IsOver x = L'.IsOver x) :
    B.shiftClass L = B.shiftClass L' :=
  Quotient.sound (shiftTangle_isIsotopic_of_eq h h'
    (exists_shiftField B L).choose_spec.isShiftHeight
    (exists_shiftField B L').choose_spec.isShiftHeight)

/-- At a marked point the places on the line of the edge increase in the positive direction. -/
lemma endCoord_lt_iff (p : S.marked) {u w : EuclideanSpace ℝ (Fin 2)}
    (hu : 0 < differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p u 0)
    (hw : 0 < differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p w 0) :
    IsPositiveFrame (p : S.carrier) u w ↔ B.endCoord p u < B.endCoord p w := by
  rw [(B.box p).isPositiveFrame_iff _ (B.box p).mem_nbhd, endCoord, endCoord,
    shiftAngle_strictMono.lt_iff_lt, div_lt_div_iff₀ hu hw, sub_pos]
  rw [mul_comm (differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p u 0), mul_comm
    (differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p w 0)]

end ShiftBoxes

namespace LinkFamily

variable (F : LinkFamily S) (B : ShiftBoxes S)

lemma isArcFamily (B : ShiftBoxes S) {i : Fin F.numCurves} (hi : F.isArc i = true) :
    IsArcFamily S fun q => F.curve i q.1 q.2 where
  contMDiffOn := by
    have h := F.contMDiffOn i
    rw [hi] at h
    exact h
  end_marked s b := (F.isTransverse s).end_mem_marked hi b
  notMem_boundary s t ht := by
    refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      ((F.isTransverse s).isInteriorPoint (i := i) ?_)
    rw [hi]
    exact ht
  transverse s b := ((F.isTransverse s).2.2.2.1 i hi b).2
    (B.mem_boundary ((F.isTransverse s).end_mem_marked hi b))

/-- The slid curves depend smoothly on the time. -/
lemma contMDiffOn_slide (i : Fin F.numCurves) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
    (fun q : ℝ × ℝ => B.slidePunctured (F.link q.1).toCurveDiagram i q.2)
    (univ ×ˢ paramDomain (F.isArc i)) := by
  suffices ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
      (fun q : ℝ × ℝ => B.slideCurve (F.link q.1).toCurveDiagram i q.2)
      (univ ×ˢ paramDomain (F.isArc i)) from fun q hq =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 (this q hq)
  rcases hi : F.isArc i with _ | _
  · have e : (fun q : ℝ × ℝ => B.slideCurve (F.link q.1).toCurveDiagram i q.2) =
        fun q => B.slide (F.curve i q.1 q.2) := funext fun q => by
      simp [ShiftBoxes.slideCurve, link, hi]
    rw [e]
    intro q hq
    refine (B.contMDiffAt_slide ?_).comp_contMDiffWithinAt q
      ((hi ▸ F.contMDiffOn i : ContMDiffOn _ _ _ _ (univ ×ˢ paramDomain false)) q hq)
    exact ShiftBoxes.notMem_boundary_inner (F.link q.1).toCurveDiagram
      (show q.2 ∈ innerDomain (F.isArc i) by rw [hi]; exact mem_univ _)
  · have e : (fun q : ℝ × ℝ => B.slideCurve (F.link q.1).toCurveDiagram i q.2) =
        fun q => B.slidePath (fun t => F.curve i q.1 t) q.2 := funext fun q => by
      simp [ShiftBoxes.slideCurve, link, hi]
    rw [e]
    exact B.contMDiffOn_slidePath (c := fun q => F.curve i q.1 q.2) (F.isArcFamily B hi)

/-- The place of an end on the line of the edge depends continuously on the time. -/
lemma continuous_endCoord {i : Fin F.numCurves} (hi : F.isArc i = true) (b : Bool) (p : S.marked)
    (hp : ∀ s, F.curve i s (endParam b) = p) :
    Continuous fun s => B.endCoord p (endVelocity S (F.curve i s) b) := by
  have he : ∀ s, B.slidePath (F.curve i s) (endParam b) =
      B.edgePlace p (endVelocity S (F.curve i s) b) := fun s => by
    rw [B.slidePath_endParam, B.endShift_eq (hp s)]
  have h1 : Continuous fun s => B.slidePath (F.curve i s) (endParam b) := by
    refine continuousOn_univ.1 ((B.contMDiffOn_slidePath (F.isArcFamily B hi)).continuousOn.comp
      (Continuous.prodMk_left (endParam b)).continuousOn fun s _ => ⟨mem_univ _, ?_⟩)
    cases b <;> simp [endParam]
  simp only [he] at h1
  have h2 := (B.box p).contMDiffOn_coord.continuousOn.comp_continuous h1
    fun s => (B.edgePlace_mem p _).1
  refine ((PiLp.continuous_apply 2 (fun _ => ℝ) 1).comp h2).congr fun s => ?_
  show (B.box p).coord (B.edgePlace p _) 1 = _
  rw [(B.edgePlace_mem p _).2]
  rfl

variable {F B}

/-- The order of the ends along an edge is kept for nearby times. -/
lemma eventually_endCoord_lt {i j : Fin F.numCurves} (hi : F.isArc i = true)
    (hj : F.isArc j = true) {a b : Bool} (s₀ : ℝ) (p : S.marked)
    (ha : F.curve i s₀ (endParam a) = p) (hb : F.curve j s₀ (endParam b) = p) :
    ∀ᶠ s in 𝓝 s₀,
      (B.endCoord p (endVelocity S (F.curve i s) a) <
          B.endCoord p (endVelocity S (F.curve j s) b) ↔
        B.endCoord p (endVelocity S (F.curve i s₀) a) <
          B.endCoord p (endVelocity S (F.curve j s₀) b)) := by
  by_cases h : i = j ∧ a = b
  · obtain ⟨rfl, rfl⟩ := h
    exact .of_forall fun s => by simp
  have hne : B.endCoord p (endVelocity S (F.curve i s₀) a) ≠
      B.endCoord p (endVelocity S (F.curve j s₀) b) := by
    have := B.endCoord_ne (F.link s₀).toCurveDiagram hi hj (ha.trans hb.symm) h
    rwa [show (⟨_, (F.link s₀).isTransverse.end_mem_marked hi a⟩ : S.marked) = p from
      Subtype.ext ha, show (⟨_, (F.link s₀).isTransverse.end_mem_marked hj b⟩ : S.marked) = p from
      Subtype.ext hb] at this
  have ci := F.continuous_endCoord B hi a p fun s => (F.curve_endParam hi a s s₀).trans ha
  have cj := F.continuous_endCoord B hj b p fun s => (F.curve_endParam hj b s s₀).trans hb
  rcases hne.lt_or_gt with h1 | h1
  · filter_upwards [ci.continuousAt.eventually_lt cj.continuousAt h1] with s hs
    exact iff_of_true hs h1
  · filter_upwards [cj.continuousAt.eventually_lt ci.continuousAt h1] with s hs
    exact iff_of_false (lt_asymm hs) (lt_asymm h1)

variable (F B) in
/-- The orders of all the ends along the edges are kept for nearby times. -/
lemma eventually_endOrder (s₀ : ℝ) :
    ∀ᶠ s in 𝓝 s₀, ∀ i j, ∀ a b : Bool, ∀ p : S.marked, F.isArc i = true →
      F.isArc j = true → F.curve i s₀ (endParam a) = p → F.curve j s₀ (endParam b) = p →
      (B.endCoord p (endVelocity S (F.curve i s) a) <
          B.endCoord p (endVelocity S (F.curve j s) b) ↔
        B.endCoord p (endVelocity S (F.curve i s₀) a) <
          B.endCoord p (endVelocity S (F.curve j s₀) b)) := by
  simp only [eventually_all]
  exact fun i j a b p hi hj ha hb => eventually_endCoord_lt hi hj s₀ p ha hb

/-- A parameter inside a curve may be moved into the unit interval by whole turns. -/
lemma exists_mem_Icc (i : Fin F.numCurves) {t : ℝ} (ht : t ∈ innerDomain (F.isArc i)) :
    ∃ t' ∈ innerDomain (F.isArc i), t' ∈ Icc (0 : ℝ) 1 ∧ ∃ k : ℤ, t = t' + k ∧
      ∀ {α : Type} (f : ℝ → α), (F.isArc i = false → Function.Periodic f 1) → f t' = f t := by
  rcases hi : F.isArc i with _ | _
  · refine ⟨Int.fract t, trivial, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ⌊t⌋,
      (Int.fract_add_floor t).symm, fun f hf => ?_⟩
    have := (hf rfl).int_mul ⌊t⌋ (Int.fract t)
    rw [mul_one, Int.fract_add_floor] at this
    exact this.symm
  · rw [hi] at ht
    exact ⟨t, ht, Ioo_subset_Icc_self ht, 0, by simp, fun _ _ => rfl⟩

/-- Valid heights stay valid for nearby times. -/
theorem eventually_isShiftHeight {s₀ : ℝ} {h : Fin F.numCurves → ℝ → ℝ}
    (H : IsShiftHeight B (F.link s₀) h) : ∀ᶠ s in 𝓝 s₀, IsShiftHeight B (F.link s) h := by
  have hcr : ∀ᶠ s in 𝓝 s₀, ∀ i j, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      x.1 ∈ innerDomain (F.isArc i) → x.2 ∈ innerDomain (F.isArc j) →
      F.curve i s x.1 = F.curve j s x.2 → ¬(i = j ∧ ∃ k : ℤ, x.2 = x.1 + k) →
      0 < (h i x.1 - h j x.2) * (F.height i s x.1 - F.height j s x.2) := by
    simp only [eventually_all]
    intro i j
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun s (x : ℝ × ℝ) => x.1 ∈ innerDomain (F.isArc i) → x.2 ∈ innerDomain (F.isArc j) →
        F.curve i s x.1 = F.curve j s x.2 → ¬(i = j ∧ ∃ k : ℤ, x.2 = x.1 + k) →
        0 < (h i x.1 - h j x.2) * (F.height i s x.1 - F.height j s x.2))
      fun x hx => ?_
    obtain ⟨t, u⟩ := x
    have ht : t ∈ paramDomain (F.isArc i) := by
      cases F.isArc i <;> [exact trivial; exact hx.1]
    have hu : u ∈ paramDomain (F.isArc j) := by
      cases F.isArc j <;> [exact trivial; exact hx.2]
    have c1 : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1))
        (𝓝[univ ×ˢ (paramDomain (F.isArc i) ×ˢ paramDomain (F.isArc j))] (s₀, t, u))
        (𝓝[univ ×ˢ paramDomain (F.isArc i)] (s₀, t)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.prodMk (continuous_fst.comp continuous_snd)
        |>.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => ⟨trivial, hz.2.1⟩⟩
    have c2 : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2))
        (𝓝[univ ×ˢ (paramDomain (F.isArc i) ×ˢ paramDomain (F.isArc j))] (s₀, t, u))
        (𝓝[univ ×ˢ paramDomain (F.isArc j)] (s₀, u)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.prodMk (continuous_snd.comp continuous_snd)
        |>.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => ⟨trivial, hz.2.2⟩⟩
    have hD : ((s₀, t), (s₀, u)) ∈
        (univ ×ˢ paramDomain (F.isArc i)) ×ˢ (univ ×ˢ paramDomain (F.isArc j)) :=
      ⟨⟨trivial, ht⟩, trivial, hu⟩
    suffices key : ∀ᶠ z : ℝ × ℝ × ℝ in
        𝓝[univ ×ˢ (paramDomain (F.isArc i) ×ˢ paramDomain (F.isArc j))] (s₀, t, u),
        z.2.1 ∈ innerDomain (F.isArc i) → z.2.2 ∈ innerDomain (F.isArc j) →
        F.curve i z.1 z.2.1 = F.curve j z.1 z.2.2 → ¬(i = j ∧ ∃ k : ℤ, z.2.2 = z.2.1 + k) →
        0 < (h i z.2.1 - h j z.2.2) * (F.height i z.1 z.2.1 - F.height j z.1 z.2.2) by
      rw [eventually_nhdsWithin_iff] at key
      filter_upwards [key] with z hz h1 h2
      exact hz ⟨trivial, innerDomain_subset _ h1, innerDomain_subset _ h2⟩ h1 h2
    by_cases he : B.slideCurve (F.link s₀).toCurveDiagram i t =
        B.slideCurve (F.link s₀).toCurveDiagram j u
    · by_cases hsame : i = j ∧ ∃ k : ℤ, u = t + k
      · obtain ⟨rfl, k, rfl⟩ := hsame
        have hk : F.isArc i = true → (k : ℝ) = 0 := fun hi => by
          rcases B.slideCurve_meet _ ht hu he with ⟨-, h'⟩ | ⟨h1, h2, -⟩
          · linarith
          · rw [show (F.link s₀).isArc i = F.isArc i from rfl, hi] at h1 h2
            have h1' : (k : ℝ) < 1 := by linarith [h1.1, h2.2]
            have h2' : (-1 : ℝ) < k := by linarith [h1.2, h2.1]
            have : k < 1 ∧ -1 < k := ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
            exact_mod_cast (show k = 0 by omega)
        obtain ⟨U, hU, hinj⟩ := F.exists_injective_nhds i s₀ ht
        have c3 : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2 - k))
            (𝓝[univ ×ˢ (paramDomain (F.isArc i) ×ˢ paramDomain (F.isArc i))] (s₀, t, t + k))
            (𝓝[univ ×ˢ paramDomain (F.isArc i)] (s₀, t)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨((continuous_fst.prodMk
            ((continuous_snd.comp continuous_snd).sub continuous_const)).tendsto' _ _
              (by simp)).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun z hz => ⟨trivial, ?_⟩⟩
          rcases hi : F.isArc i with _ | _
          · exact trivial
          · rw [hk hi, sub_zero]
            exact hi ▸ hz.2.2
        filter_upwards [c1 hU, c3 hU] with z h1 h2 _ _ e hne
        refine absurd ⟨rfl, k, ?_⟩ hne
        have e' : F.curve i z.1 z.2.1 = F.curve i z.1 (z.2.2 - k) := by
          rcases hi : F.isArc i with _ | _
          · rw [e]
            simpa using (((F.isTransverse z.1).periodic hi).int_mul k (z.2.2 - k)).symm.symm
          · rw [hk hi, sub_zero, e]
        linarith [hinj _ h1 _ h2 rfl e']
      · rcases B.slideCurve_meet _ ht hu he with ⟨rfl, h'⟩ | ⟨h1, h2, hc⟩
        · exact absurd ⟨rfl, 0, by simp [h']⟩ hsame
        · have h0 := H.crossing i j t h1 u h2 hc hsame
          have hcont : ∀ (l : Fin F.numCurves) (v : ℝ), v ∈ paramDomain (F.isArc l) →
              ContinuousWithinAt (fun q : ℝ × ℝ => h l q.2)
                (univ ×ˢ paramDomain (F.isArc l)) (s₀, v) := fun l v hv =>
            ((H.contDiffOn l).continuousOn v hv).comp continuous_snd.continuousWithinAt
              fun q hq => hq.2
          have ha := ((hcont i t ht).tendsto.comp c1).sub ((hcont j u hu).tendsto.comp c2)
          have hb := (((F.continuousOn_height i) _ ⟨trivial, ht⟩).tendsto.comp c1).sub
            (((F.continuousOn_height j) _ ⟨trivial, hu⟩).tendsto.comp c2)
          filter_upwards [(ha.mul hb).eventually (lt_mem_nhds h0)] with z hz _ _ _ _
          exact hz
    · have c := (((F.contMDiffOn_slide B i).continuousOn _ hD.1).tendsto.comp c1).prodMk_nhds
        (((F.contMDiffOn_slide B j).continuousOn _ hD.2).tendsto.comp c2)
      have hne : B.slidePunctured (F.link s₀).toCurveDiagram i t ≠
          B.slidePunctured (F.link s₀).toCurveDiagram j u := fun e => he (congrArg Subtype.val e)
      filter_upwards [c.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)]
        with z hz h1 h2 e _
      refine absurd (Subtype.ext ?_) hz
      show B.slideCurve (F.link z.1).toCurveDiagram i z.2.1 =
        B.slideCurve (F.link z.1).toCurveDiagram j z.2.2
      rw [B.slideCurve_inner (F.link z.1).toCurveDiagram h1,
        B.slideCurve_inner (F.link z.1).toCurveDiagram h2]
      exact congrArg B.slide e
  filter_upwards [F.eventually_endOrder B s₀, hcr] with s ho hc
  suffices ho' : ∀ i (hi : F.isArc i = true) a j (hj : F.isArc j = true) b,
      F.curve i s (endParam a) = F.curve j s (endParam b) →
      B.endCoord ⟨_, (F.link s).isTransverse.end_mem_marked hi a⟩
          (endVelocity S (F.curve i s) a) <
        B.endCoord ⟨_, (F.link s).isTransverse.end_mem_marked hj b⟩
          (endVelocity S (F.curve j s) b) →
      h j (endParam b) < h i (endParam a) by
    refine ⟨⟨H.contDiffOn, H.periodic, fun i j t ht u hu he hne => ?_,
      B.end_ne_of_order (L := F.link s) ho'⟩, ho'⟩
    obtain ⟨t', ht', hI, k, hk, hf⟩ := exists_mem_Icc i ht
    obtain ⟨u', hu', hJ, l, hl, hg⟩ := exists_mem_Icc j hu
    have := hc i j (t', u') ⟨hI, hJ⟩ ht' hu'
      ((hf _ (F.isTransverse s).periodic).trans (he.trans (hg _ (F.isTransverse s).periodic).symm))
      fun ⟨hij, m, hm⟩ => hne ⟨hij, m + l - k, by push_cast; linarith [hm, hk, hl]⟩
    rwa [hf _ (H.periodic i), hg _ (H.periodic j), hf _ (F.periodic_height i s),
      hg _ (F.periodic_height j s)] at this
  intro i hi a j hj b he hlt
  have hp : (⟨_, (F.link s).isTransverse.end_mem_marked hi a⟩ : S.marked) =
      ⟨_, (F.link s₀).isTransverse.end_mem_marked hi a⟩ :=
    Subtype.ext (F.curve_endParam hi a s s₀)
  have hq : (⟨_, (F.link s).isTransverse.end_mem_marked hj b⟩ : S.marked) =
      ⟨_, (F.link s₀).isTransverse.end_mem_marked hj b⟩ :=
    Subtype.ext (F.curve_endParam hj b s s₀)
  have he' : F.curve i s₀ (endParam a) = F.curve j s₀ (endParam b) := by
    rw [F.curve_endParam hi a s₀ s, F.curve_endParam hj b s₀ s]
    exact he
  refine H.end_order i hi a j hj b he' ?_
  rw [hp, hq] at hlt
  have hpq : (⟨_, (F.link s₀).isTransverse.end_mem_marked hi a⟩ : S.marked) =
      ⟨_, (F.link s₀).isTransverse.end_mem_marked hj b⟩ := Subtype.ext he'
  rw [← hpq] at hlt ⊢
  exact (ho i j a b _ hi hj rfl he'.symm).1 hlt

/-- Nearby links in a family have isotopic slid tangles. -/
theorem eventually_shiftClass_eq (F : LinkFamily S) (B : ShiftBoxes S) (s₀ : ℝ) :
    ∀ᶠ s in 𝓝 s₀, B.shiftClass (F.link s) = B.shiftClass (F.link s₀) := by
  obtain ⟨G, hG⟩ := exists_shiftField B (F.link s₀)
  set h := fieldHeight G (F.link s₀)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (F.eventually_isShiftHeight hG.isShiftHeight)
  refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun s hs => ?_⟩
  rw [B.shiftClass_eq (hball s hs), B.shiftClass_eq hG.isShiftHeight]
  set τ : ℝ → ℝ := fun σ => s + Real.smoothTransition σ * (s₀ - s) with hτ
  have hτc : ContDiff ℝ ∞ τ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hτb : ∀ σ, τ σ ∈ Metric.ball s₀ ε := fun σ =>
    (convex_ball s₀ ε).add_smul_sub_mem hs (Metric.mem_ball_self hε)
      ⟨Real.smoothTransition.nonneg σ, Real.smoothTransition.le_one σ⟩
  have hband : ∀ σ, IsTangleBand (fun i t => B.shiftBand (F.link (τ σ)) h
      (ShiftBoxes.loopOf (F.link s) i) t) (fun i t => B.shiftBand (F.link (τ σ)) h
      (ShiftBoxes.arcOf (F.link s) i) t) := fun σ => B.isTangleBand_shift
          (hball (τ σ) (hτb σ)).toIsLinkHeight
  have hsl : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
      (fun q : ℝ × ℝ => B.slidePunctured (F.link (τ q.1)).toCurveDiagram i q.2)
      (univ ×ˢ paramDomain (F.isArc i)) := fun i => by
    have hp : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (τ q.1, q.2) :=
      ((hτc.comp contDiff_fst).prodMk contDiff_snd).contMDiff
    have h' := (F.contMDiffOn_slide B i).comp hp.contMDiffOn (s := univ ×ˢ paramDomain (F.isArc i))
      fun q hq => ⟨trivial, hq.2⟩
    simp only [Function.comp_def] at h'
    exact h'
  refine Quotient.sound (.rel _ _ ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false,
    fun i q => B.shiftBand (F.link (τ q.1)) h (ShiftBoxes.loopOf (F.link s) i) q.2,
    fun i q => B.shiftBand (F.link (τ q.1)) h (ShiftBoxes.arcOf (F.link s) i) q.2,
    fun i => ?_, fun i => ?_, hband,
    fun i t => ?_, fun i t _ => ?_, fun i t => ?_, fun i t _ => ?_⟩, fun _ _ => rfl⟩)
  · have hi : F.isArc (ShiftBoxes.loopOf (F.link s) i) = false :=
      ShiftBoxes.loopOf_isArc (F.link s) i
    refine contMDiff_vertPoint ?_ ?_ contMDiff_const
    · exact contMDiffOn_univ.1 ((hsl _).mono fun q _ => ⟨trivial, hi.symm ▸ trivial⟩)
    · exact ((hG.isShiftHeight.contDiff_loopHeight hi).comp contDiff_snd).contMDiff
  · have hi : F.isArc (ShiftBoxes.arcOf (F.link s) i) = true :=
      ShiftBoxes.arcOf_isArc (F.link s) i
    refine contMDiffOn_vertPoint ?_ ?_ contMDiffOn_const
    · exact (hsl _).mono fun q hq => ⟨trivial, hi.symm ▸ hq.2⟩
    · exact ((hG.isShiftHeight.contDiffOn_arcHeight hi).comp contDiff_snd.contDiffOn
        fun q hq => hq.2).contMDiffOn
  all_goals
    have h0 : τ 0 = s := by simp [hτ]
    have h1 : τ 1 = s₀ := by simp [hτ]
    first
    | (show B.shiftBand (F.link (τ 0)) h _ t = _; rw [h0]; rfl)
    | (show B.shiftBand (F.link (τ 1)) h _ t = _; rw [h1]; rfl)

/-- The ends of nearby links in a family have the same twist and number of pairs. -/
theorem eventually_endpointTwist_numEndPairs_eq (F : LinkFamily S) (B : ShiftBoxes S) (s₀ : ℝ) :
    ∀ᶠ s in 𝓝 s₀, (F.link s).endpointTwist = (F.link s₀).endpointTwist ∧
      (F.link s).numEndPairs = (F.link s₀).numEndPairs := by
  filter_upwards [F.eventually_endOrder B s₀] with s ho
  have harc : ∀ a : (F.link s).ends, F.isArc a.1.1 = true := CurveDiagram.isArc_of_mem_ends
  have hfr : ∀ a b : (F.link s).ends, (F.link s).endPoint a = (F.link s).endPoint b →
      (IsPositiveFrame ((F.link s).endPoint a) ((F.link s).endVec a) ((F.link s).endVec b) ↔
        IsPositiveFrame ((F.link s₀).endPoint a) ((F.link s₀).endVec a)
          ((F.link s₀).endVec b)) := by
    intro a b hab
    set p : S.marked := ⟨_, (F.link s₀).isTransverse.end_mem_marked (harc a) a.1.2⟩
    have ha : F.curve a.1.1 s (endParam a.1.2) = p := F.curve_endParam (harc a) _ s s₀
    have hb : F.curve b.1.1 s (endParam b.1.2) = p := hab.symm.trans ha
    have hb0 : F.curve b.1.1 s₀ (endParam b.1.2) = p :=
      (F.curve_endParam (harc b) _ s₀ s).trans hb
    show IsPositiveFrame (F.curve a.1.1 s (endParam a.1.2)) _ _ ↔
      IsPositiveFrame (p : S.carrier) _ _
    rw [ha, B.endCoord_lt_iff p, B.endCoord_lt_iff p]
    · exact ho _ _ _ _ p (harc a) (harc b) rfl hb0
    · exact B.differential_endVelocity_pos (F.isArcFamily B (harc a)) s₀ a.1.2 rfl
    · exact B.differential_endVelocity_pos (F.isArcFamily B (harc b)) s₀ b.1.2 hb0
    · exact B.differential_endVelocity_pos (F.isArcFamily B (harc a)) s a.1.2 ha
    · exact B.differential_endVelocity_pos (F.isArcFamily B (harc b)) s b.1.2 hb
  have hpt : ∀ a : (F.link s).ends, (F.link s₀).endPoint a = (F.link s).endPoint a := fun a =>
    F.curve_endParam (harc a) _ s₀ s
  exact ⟨Link.endpointTwist_eq_of_equiv (L := F.link s₀) (L' := F.link s) (Equiv.refl _) hpt hfr
    fun a b hab => F.height_end_lt_iff s s₀ _ _ _ _ (harc a) (harc b) hab,
    Link.numEndPairs_eq_of_equiv (L := F.link s₀) (L' := F.link s) (Equiv.refl _) hpt hfr⟩

end LinkFamily

/-- Homotopic links have isotopic slid tangles, the same twist and the same number of pairs of
ends. -/
theorem Link.IsHomotopic.shiftClass_eq (B : ShiftBoxes S) {L L' : Link S}
    (h : L.IsHomotopic L') :
    B.shiftClass L = B.shiftClass L' ∧ L.endpointTwist = L'.endpointTwist ∧
      L.numEndPairs = L'.numEndPairs := by
  suffices (B.shiftClass L, L.endpointTwist, L.numEndPairs) =
      (B.shiftClass L', L'.endpointTwist, L'.numEndPairs) by simpa [Prod.ext_iff] using this
  refine Relation.EqvGen.rec (motive := fun a b _ => (B.shiftClass a, a.endpointTwist,
    a.numEndPairs) = (B.shiftClass b, b.endpointTwist, b.numEndPairs)) (fun a b hab => ?_)
    (fun _ => rfl) (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ ih ih' => ih.trans ih') h
  obtain ⟨F, ⟨h0, h0'⟩, h1, h1'⟩ := hab.exists_linkFamily
  have hloc : IsLocallyConstant fun s => (B.shiftClass (F.link s), (F.link s).endpointTwist,
      (F.link s).numEndPairs) := (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => by
    filter_upwards [F.eventually_shiftClass_eq B s₀,
      F.eventually_endpointTwist_numEndPairs_eq B s₀] with s hs hs'
    simp only [hs, hs'.1, hs'.2]
  have := hloc.apply_eq_of_preconnectedSpace 0 1
  rw [B.shiftClass_eq_of_eq h0 fun x _ => congrFun h0' x,
    B.shiftClass_eq_of_eq h1 fun x _ => congrFun h1' x,
    (endpointTwist_numEndPairs_eq_of_eq h0 h0').1, (endpointTwist_numEndPairs_eq_of_eq h0 h0').2,
    (endpointTwist_numEndPairs_eq_of_eq h1 h1').1,
    (endpointTwist_numEndPairs_eq_of_eq h1 h1').2] at this
  exact this

end Canon.MarkedSurface
