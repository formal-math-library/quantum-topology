import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.OneCrossing
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ZeroReduction

/-!
# Invariance under a move of a graph

The state sum of the union of two diagrams without crossings does not change when one of them makes
a graph move: crossings in the region disappear in pairs, a crossing left over in an open region
moves along the base and one left over in a wedge is worth its parallel state.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace GraphRegion

variable {R : GraphRegion S} {A B B' D D' : CurveDiagram S} {g h g₁ g₂ g₁' g₂' : ℝ → ℝ}

/-- At a vertex the section below has the smaller slope if the two slopes differ. -/
lemma slope_lt (hg : R.IsSection g) (hh : R.IsSection h) (hcl : R.lo R.a = R.hi R.a)
    (hne : derivWithin g (Icc R.a R.b) R.a ≠ derivWithin h (Icc R.a R.b) R.a) {c : ℝ}
    (hc : R.a < c) (hlt : ∀ u ∈ Ioo R.a c, g u < h u) :
    derivWithin g (Icc R.a R.b) R.a < derivWithin h (Icc R.a R.b) R.a := by
  refine lt_of_le_of_ne ?_ hne
  have hd : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc R.a R.b) →
      HasDerivWithinAt f (derivWithin f (Icc R.a R.b) R.a) (Icc R.a R.b) R.a := fun f hf =>
    (hf.differentiableOn (by simp) _ (left_mem_Icc.2 R.lt.le)).hasDerivWithinAt
  have ht := hasDerivWithinAt_iff_tendsto_slope.1 ((hd _ hh.1).sub (hd _ hg.1))
  rw [Icc_sdiff_left, nhdsWithin_Ioc_eq_nhdsGT R.lt] at ht
  refine sub_nonneg.1 (ge_of_tendsto ht ?_)
  filter_upwards [Ioo_mem_nhdsGT hc] with u hu
  rw [slope_def_field]
  refine div_nonneg ?_ (sub_pos.2 hu.1).le
  simp [(hg.2.2.2 hcl).1, (hh.2.2.2 hcl).1, (hlt u hu).le]

/-- A diagram along two sections that do not cross, or cross once in a wedge, has the value of one
along two sections one below the other with the same germs at the right side. -/
lemma exists_ordered (hS : CrossingCalculus S) (h₁ : R.IsSection g₁) (h₂ : R.IsSection g₂)
    (hD : D.image ∩ R.carrier = R.graph g₁ ∪ R.graph g₂) (hb : g₁ R.b < g₂ R.b)
    (hs : R.lo R.a = R.hi R.a →
      derivWithin g₁ (Icc R.a R.b) R.a ≠ derivWithin g₂ (Icc R.a R.b) R.a)
    (ha : R.lo R.a < R.hi R.a → g₁ R.a ≠ g₂ R.a)
    (hone : R.commonPlaces g₁ g₂ = ∅ ∨ R.lo R.a = R.hi R.a ∧ ∃ c, R.commonPlaces g₁ g₂ = {c} ∧
      deriv (fun u => g₁ u - g₂ u) c ≠ 0 ∧
      R.coords.invFun (planePoint c (g₁ c)) ∈ D.crossingPoints) :
    ∃ (P : CurveDiagram S) (L U : ℝ → ℝ), D.value = P.value ∧ R.IsSection L ∧ R.IsSection U ∧
      R.Precedes L U ∧ g₁ =ᶠ[𝓝[Icc R.a R.b] R.b] L ∧ g₂ =ᶠ[𝓝[Icc R.a R.b] R.b] U ∧
      (R.lo R.a < R.hi R.a → g₁ =ᶠ[𝓝[Icc R.a R.b] R.a] L ∧ g₂ =ᶠ[𝓝[Icc R.a R.b] R.a] U) ∧
      P.image ∩ R.carrier = R.graph L ∪ R.graph U ∧
      P.image \ R.carrier = D.image \ R.carrier := by
  have hkc : ∀ {T : Set ℝ}, T ⊆ Icc R.a R.b → ContinuousOn (fun u => g₁ u - g₂ u) T :=
    fun hT => (h₁.1.continuousOn.sub h₂.1.continuousOn).mono hT
  rcases hone with hnone | ⟨hcl, c, hc, hd, hx⟩
  · have hlt : ∀ u ∈ Ioc R.a R.b, g₁ u < g₂ u := fun u hu => by
      have hI : uIcc R.b u ⊆ Ioc R.a R.b := ordConnected_Ioc.uIcc_subset ⟨R.lt, le_rfl⟩ hu
      refine sub_neg.1 (neg_of_mul_pos_right (mul_pos_of_ne_zero (k := fun u => g₁ u - g₂ u)
        (hkc (hI.trans Ioc_subset_Icc_self)) fun z hz e => ?_) (sub_neg.2 hb).le)
      rcases eq_or_lt_of_le (hI hz).2 with rfl | hzb
      · exact (sub_neg.2 hb).ne e
      · exact hnone.subset ⟨⟨(hI hz).1, hzb⟩, e⟩
    refine ⟨D, g₁, g₂, rfl, h₁, h₂, ⟨hlt, fun ho => ?_, fun hcl => slope_lt h₁ h₂ hcl (hs hcl) R.lt
      fun u hu => hlt u (Ioo_subset_Ioc_self hu)⟩, .rfl, .rfl, fun _ => ⟨.rfl, .rfl⟩, hD, rfl⟩
    by_contra hge
    have hlt' : g₂ R.a < g₁ R.a := (not_lt.1 hge).lt_of_ne (ha ho).symm
    have hm := mul_pos_of_ne_zero (k := fun u => g₁ u - g₂ u) (x := R.a) (y := R.b)
      (hkc (uIcc_of_le R.lt.le).le) fun z hz e => by
        rw [uIcc_of_le R.lt.le] at hz
        rcases eq_or_lt_of_le hz.1 with rfl | hza
        · exact (sub_pos.2 hlt').ne' e
        · exact (sub_neg.2 (hlt z ⟨hza, hz.2⟩)).ne e
    nlinarith [sub_pos.2 hlt', sub_neg.2 hb]
  -- one crossing in a wedge
  have hcm : c ∈ R.commonPlaces g₁ g₂ := hc.symm.subset rfl
  have hne : ∀ z ∈ Ioc R.a R.b, g₁ z - g₂ z = 0 → z = c := fun z hz e => by
    rcases eq_or_lt_of_le hz.2 with rfl | hzb
    · exact absurd e (sub_neg.2 hb).ne
    · exact hc.subset ⟨⟨hz.1, hzb⟩, e⟩
  have hleft : ∀ u ∈ Ioo R.a c, g₂ u < g₁ u := fun u hu => sub_pos.1
    (pos_of_mul_neg_left (mul_neg_of_simple_zero (k := fun u => g₁ u - g₂ u) (x := u) (y := R.b)
      (hkc (Icc_subset_Icc hu.1.le le_rfl)) ⟨hu.2, hcm.1.2⟩ hcm.2 hd
      fun z hz => hne z ⟨hu.1.trans_le hz.1, hz.2⟩) (sub_neg.2 hb).le)
  have hright : ∀ u ∈ Ioc c R.b, g₁ u < g₂ u := fun u hu => by
    have hI : uIcc R.b u ⊆ Ioc c R.b := ordConnected_Ioc.uIcc_subset ⟨hcm.1.2, le_rfl⟩ hu
    exact sub_neg.1 (neg_of_mul_pos_right (mul_pos_of_ne_zero (k := fun u => g₁ u - g₂ u)
      (hkc (hI.trans (Ioc_subset_Icc_self.trans (Icc_subset_Icc hcm.1.1.le le_rfl))))
      fun z hz e => (hI hz).1.ne' (hne z ⟨hcm.1.1.trans (hI hz).1, (hI hz).2⟩ e))
      (sub_neg.2 hb).le)
  have hc21 : g₂ c = g₁ c := (sub_eq_zero.1 hcm.2).symm
  obtain ⟨E, hE⟩ := exists_straightening_one h₂ h₁ hcm.1 (sub_eq_zero.2 hc21)
    (by
      rw [show (fun u => g₂ u - g₁ u) = fun u => -(g₁ u - g₂ u) from funext fun u => by ring,
        deriv.fun_neg, neg_ne_zero]
      exact hd)
    (fun u hu => sub_neg.2 (hleft u hu)) fun u hu => sub_pos.2 (hright u (Ioo_subset_Ioc_self hu))
  have hsrc : E.coords.source = R.carrier := rfl
  have hfree : E.coords.source ⊆ S.freePoints := R.carrier_subset_freePoints
  have hD' : D.image ∩ E.coords.source = E.coords.invFun '' crossedGraphs id := by
    rw [hsrc, hD, E.graph_eq_image, E.graph_eq_image_neg, ← image_union]
    refine congrArg _ (Set.ext fun w => ?_)
    exact or_comm.trans abs_eq_abs.symm
  obtain ⟨P, T, hv, hP, hT, hPout, -⟩ := PlaneCoords.exists_states_one (κ := E.coords) hS rfl
    hfree hD' (by
      rw [E.coords_invFun_eq]
      simp only [Straightening.unstraighten, planePoint_apply_zero, planePoint_apply_one]
      rw [E.pullback_of_eq (E.point_mem 0) (by rw [E.base_point]; rfl), hE, hc21]
      exact hx)
  rw [value_eq_zero_of_capped hS E hcl hT, add_zero] at hv
  obtain ⟨ua, la, ub, lb⟩ := E.pullback_germs
  obtain ⟨L, hL, eL, iL, aL, bL⟩ := exists_glue (E.contDiffOn_pullback contDiff_bendWidth.neg)
    (fun u hu => E.pullback_mem _ hu) h₂ h₁ la lb
  obtain ⟨U, hU, eU, iU, aU, bU⟩ := exists_glue (E.contDiffOn_pullback contDiff_bendWidth)
    (fun u hu => E.pullback_mem _ hu) h₁ h₂ ua ub
  refine ⟨P, L, U, hv, hL, hU, ⟨fun u hu => ?_, fun ho => absurd hcl ho.ne, fun _ => ?_⟩, bL, bU,
    fun ho => absurd hcl ho.ne, ?_, hPout⟩
  · rcases eq_or_lt_of_le hu.2 with rfl | hu'
    · rwa [← bL.self_of_nhdsWithin (right_mem_Icc.2 R.lt.le),
        ← bU.self_of_nhdsWithin (right_mem_Icc.2 R.lt.le)]
    · rw [eL ⟨hu.1, hu'⟩, eU ⟨hu.1, hu'⟩]
      exact E.pullback_lt ⟨hu.1, hu'⟩ (by
        linarith [bendWidth_pos (E.base u)])
  · rw [aL.symm.derivWithin_eq (aL.self_of_nhdsWithin (left_mem_Icc.2 R.lt.le)).symm,
      aU.symm.derivWithin_eq (aU.self_of_nhdsWithin (left_mem_Icc.2 R.lt.le)).symm]
    exact slope_lt h₂ h₁ hcl (hs hcl).symm hcm.1.1 hleft
  · rw [← hsrc, hP, iL, iU, ← E.image_graph_univ, ← E.image_graph_univ, ← image_union]
    refine congrArg _ (Set.ext fun w => ?_)
    exact (abs_eq (bendWidth_pos _).le).trans or_comm

/-- Two diagrams that agree outside a region have equal values when in it they run along ordered
pairs of sections with the same germs at the sides. -/
lemma value_eq_of_ordered (hS : CrossingCalculus S) {L U L' U' : ℝ → ℝ} (hL : R.IsSection L)
    (hU : R.IsSection U) (hL' : R.IsSection L') (hU' : R.IsSection U') (h : R.Precedes L U)
    (h' : R.Precedes L' U') (hbL : L =ᶠ[𝓝[Icc R.a R.b] R.b] L')
    (hbU : U =ᶠ[𝓝[Icc R.a R.b] R.b] U')
    (ha : R.lo R.a < R.hi R.a → L =ᶠ[𝓝[Icc R.a R.b] R.a] L' ∧ U =ᶠ[𝓝[Icc R.a R.b] R.a] U')
    (hD : D.image ∩ R.carrier = R.graph L ∪ R.graph U)
    (hD' : D'.image ∩ R.carrier = R.graph L' ∪ R.graph U')
    (hout : D'.image \ R.carrier = D.image \ R.carrier) : D.value = D'.value := by
  obtain ⟨P, hiso, hin, hP⟩ := exists_isIsotopic_pair hL hU hL' hU' h h' hbL hbU
    (fun ho => (ha ho).1) (fun ho => (ha ho).2) hD
  refine (hS.value_eq_of_isIsotopic hiso).trans (hS.value_eq_of_image_eq ?_)
  rw [← inter_union_sdiff P.image R.carrier, ← inter_union_sdiff D'.image R.carrier, hin, hP, hD',
    hout]

namespace RunsAlong

variable (hB : R.RunsAlong A B g) (hA : A.image ∩ R.carrier = R.graph h)

include hB hA

/-- With at most one crossing, and only in a wedge, the union reduces to an ordered pair. -/
lemma exists_ordered_union (hS : CrossingCalculus S) (hh : R.IsSection h) (hb : g R.b ≠ h R.b)
    (ha : R.lo R.a < R.hi R.a → g R.a ≠ h R.a)
    (hn : R.commonPlaces g h = ∅ ∨ R.lo R.a = R.hi R.a ∧ (R.commonPlaces g h).ncard ≤ 1) :
    ∃ (P : CurveDiagram S) (L U : ℝ → ℝ),
      hB.isInGeneralPosition.union.value = P.value ∧ R.IsSection L ∧ R.IsSection U ∧
      R.Precedes L U ∧
      (fun u => if g R.b < h R.b then g u else h u) =ᶠ[𝓝[Icc R.a R.b] R.b] L ∧
      (fun u => if g R.b < h R.b then h u else g u) =ᶠ[𝓝[Icc R.a R.b] R.b] U ∧
      (R.lo R.a < R.hi R.a →
        (fun u => if g R.b < h R.b then g u else h u) =ᶠ[𝓝[Icc R.a R.b] R.a] L ∧
        (fun u => if g R.b < h R.b then h u else g u) =ᶠ[𝓝[Icc R.a R.b] R.a] U) ∧
      P.image ∩ R.carrier = R.graph L ∪ R.graph U ∧
      P.image \ R.carrier = hB.isInGeneralPosition.union.image \ R.carrier := by
  have hD := union_inter_carrier hB.isInGeneralPosition hA hB.inter_carrier
  have hs : R.lo R.a = R.hi R.a →
      derivWithin g (Icc R.a R.b) R.a ≠ derivWithin h (Icc R.a R.b) R.a := fun hcl =>
    slope_ne hB.isSection hh hA hB.inter_carrier hB.isInGeneralPosition hcl
  have hone : R.commonPlaces g h = ∅ ∨ R.lo R.a = R.hi R.a ∧ ∃ c, R.commonPlaces g h = {c} := by
    rcases hn with hn | ⟨hcl, hn⟩
    · exact .inl hn
    rcases (ncard_le_one_iff_eq (hB.finite_commonPlaces hA)).1 hn with e | e
    exacts [.inl e, .inr ⟨hcl, e⟩]
  rcases hb.lt_or_gt with hlt | hlt
  · simp only [if_pos hlt]
    refine exists_ordered hS hB.isSection hh hD hlt hs ha (hone.imp_right ?_)
    rintro ⟨hcl, c, hc⟩
    have hcm : c ∈ R.commonPlaces g h := hc.symm.subset rfl
    exact ⟨hcl, c, hc, hB.deriv_ne_zero hA hh hcm,
      mem_crossingPoints_union hB.isSection hB.isInGeneralPosition hA hB.inter_carrier hcm.1 hcm.2⟩
  · simp only [if_neg hlt.le.not_gt]
    have hsymm : R.commonPlaces h g = R.commonPlaces g h := Set.ext fun u =>
      and_congr_right fun _ => by rw [sub_eq_zero, sub_eq_zero, eq_comm]
    refine exists_ordered hS hh hB.isSection (hD.trans (union_comm _ _)) hlt
      (fun hcl => (hs hcl).symm) (fun ho => (ha ho).symm) (hsymm ▸ hone.imp_right ?_)
    rintro ⟨hcl, c, hc⟩
    have hcm : c ∈ R.commonPlaces g h := hc.symm.subset rfl
    refine ⟨hcl, c, hc, ?_, ?_⟩
    · rw [show (fun u => h u - g u) = fun u => -(g u - h u) from funext fun u => by ring,
        deriv.fun_neg, neg_ne_zero]
      exact hB.deriv_ne_zero hA hh hcm
    · rw [← sub_eq_zero.1 hcm.2]
      exact mem_crossingPoints_union hB.isSection hB.isInGeneralPosition hA hB.inter_carrier
        hcm.1 hcm.2

/-- Diagrams along two sections with the same germs at the sides have equal values with a diagram
along a third. -/
theorem value_eq (hS : CrossingCalculus S) (hAc : A.IsCrossingless) (hh : R.IsSection h)
    {g' : ℝ → ℝ} (hB' : R.RunsAlong A B' g')
    (hout : B'.image \ R.carrier = B.image \ R.carrier)
    (hb : g =ᶠ[𝓝[Icc R.a R.b] R.b] g')
    (ha : R.lo R.a < R.hi R.a → g =ᶠ[𝓝[Icc R.a R.b] R.a] g')
    (hbne : g R.b ≠ h R.b) (hane : R.lo R.a < R.hi R.a → g R.a ≠ h R.a) :
    hB.isInGeneralPosition.union.value = hB'.isInGeneralPosition.union.value := by
  obtain ⟨B₁, f, h₁, fa, fb, o₁, n₁, v₁⟩ := hB.exists_le_one hA hS hAc hh
  obtain ⟨B₂, f', h₂, fa', fb', o₂, n₂, v₂⟩ := hB'.exists_le_one hA hS hAc hh
  rw [v₁, v₂]
  have hout' : B₂.image \ R.carrier = B₁.image \ R.carrier := o₂.trans (hout.trans o₁.symm)
  have hff : f =ᶠ[𝓝[Icc R.a R.b] R.b] f' := fb.symm.trans (hb.trans fb')
  have hffa : R.lo R.a < R.hi R.a → f =ᶠ[𝓝[Icc R.a R.b] R.a] f' := fun ho =>
    fa.symm.trans ((ha ho).trans fa')
  have heb : f R.b = g R.b := (fb.self_of_nhdsWithin (right_mem_Icc.2 R.lt.le)).symm
  have heb' : f' R.b = g R.b :=
    (hff.self_of_nhdsWithin (right_mem_Icc.2 R.lt.le)).symm.trans heb
  have hea : R.lo R.a < R.hi R.a → f R.a = g R.a ∧ f' R.a = g R.a := fun ho => by
    have e := (fa.self_of_nhdsWithin (left_mem_Icc.2 R.lt.le)).symm
    exact ⟨e, ((hffa ho).self_of_nhdsWithin (left_mem_Icc.2 R.lt.le)).symm.trans e⟩
  by_cases hpair : R.lo R.a = R.hi R.a ∨ R.commonPlaces f h = ∅ ∧ R.commonPlaces f' h = ∅
  · -- both reduce to ordered pairs
    obtain ⟨P, L, U, vP, hL, hU, hLU, bL, bU, aLU, hP, oP⟩ :=
      h₁.exists_ordered_union hA hS hh (heb ▸ hbne) (fun ho => (hea ho).1 ▸ hane ho)
        (hpair.elim (fun hcl => .inr ⟨hcl, n₁⟩) fun e => .inl e.1)
    obtain ⟨P', L', U', vP', hL', hU', hLU', bL', bU', aLU', hP', oP'⟩ :=
      h₂.exists_ordered_union hA hS hh (heb' ▸ hbne) (fun ho => (hea ho).2 ▸ hane ho)
        (hpair.elim (fun hcl => .inr ⟨hcl, n₂⟩) fun e => .inl e.2)
    rw [vP, vP']
    have hmin : ∀ {x : ℝ}, f =ᶠ[𝓝[Icc R.a R.b] x] f' →
        (fun u => if f R.b < h R.b then f u else h u) =ᶠ[𝓝[Icc R.a R.b] x]
          (fun u => if f' R.b < h R.b then f' u else h u) ∧
        (fun u => if f R.b < h R.b then h u else f u) =ᶠ[𝓝[Icc R.a R.b] x]
          (fun u => if f' R.b < h R.b then h u else f' u) := fun he => by
      constructor <;> filter_upwards [he] with u hu <;> simp only [heb, heb', hu]
    refine value_eq_of_ordered hS hL hU hL' hU' hLU hLU'
      (bL.symm.trans ((hmin hff).1.trans bL')) (bU.symm.trans ((hmin hff).2.trans bU'))
      (fun ho => ⟨(aLU ho).1.symm.trans ((hmin (hffa ho)).1.trans (aLU' ho).1),
        (aLU ho).2.symm.trans ((hmin (hffa ho)).2.trans (aLU' ho).2)⟩) hP hP' ?_
    rw [oP, oP', h₁.isInGeneralPosition.image_union, h₂.isInGeneralPosition.image_union,
      union_sdiff_distrib, union_sdiff_distrib, hout']
  -- one crossing each in a region with open left end
  rw [not_or] at hpair
  obtain ⟨hop, hnon⟩ := hpair
  have ho : R.lo R.a < R.hi R.a := R.left_end.resolve_right fun e => hop e.1
  have hk : ∀ {F : ℝ → ℝ} {C : CurveDiagram S}, R.RunsAlong A C F → F R.a = g R.a →
      F R.b = g R.b →
      (Even (R.commonPlaces F h).ncard ↔ 0 < (g R.a - h R.a) * (g R.b - h R.b)) := by
    intro F C hC e₁ e₂
    rw [← e₁, ← e₂]
    refine even_ncard_zeros_iff (g := fun u => F u - h u) R.lt
      (hC.isSection.1.continuousOn.sub hh.1.continuousOn)
      (sub_ne_zero.2 (e₁ ▸ hane ho)) (sub_ne_zero.2 (e₂ ▸ hbne)) fun z hz e => ?_
    rcases eq_or_lt_of_le hz.1 with rfl | hza
    · exact absurd (sub_eq_zero.1 e) (e₁ ▸ hane ho)
    rcases eq_or_lt_of_le hz.2 with rfl | hzb
    · exact absurd (sub_eq_zero.1 e) (e₂ ▸ hbne)
    · exact hC.deriv_ne_zero hA hh ⟨⟨hza, hzb⟩, e⟩
  have hev : Even (R.commonPlaces f h).ncard ↔ Even (R.commonPlaces f' h).ncard :=
    (hk h₁ (hea ho).1 heb).trans (hk h₂ (hea ho).2 heb').symm
  have hfin₁ := h₁.finite_commonPlaces hA
  have hfin₂ := h₂.finite_commonPlaces hA
  rw [← ncard_eq_zero hfin₁, ← ncard_eq_zero hfin₂] at hnon
  have hboth : (R.commonPlaces f h).ncard = 1 ∧ (R.commonPlaces f' h).ncard = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 n₁ with e₁ | e₁ <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 n₂ with e₂ | e₂
    · exact absurd ⟨e₁, e₂⟩ hnon
    · simp [e₁, e₂] at hev
    · simp [e₁, e₂] at hev
    · exact ⟨e₁, e₂⟩
  obtain ⟨c, hc⟩ := ncard_eq_one.1 hboth.1
  obtain ⟨c', hc'⟩ := ncard_eq_one.1 hboth.2
  obtain ⟨m, hm⟩ := nonempty_Ioo.2
    (lt_min (hc.symm.subset rfl : c ∈ R.commonPlaces f h).1.1
      (hc'.symm.subset rfl : c' ∈ R.commonPlaces f' h).1.1)
  obtain ⟨B₀, f₀, h₀, a₀, b₀, o₀, z₀⟩ :=
    h₁.exists_single_left hA hAc hh hc (heb ▸ hbne) ⟨hm.1, hm.2.trans_le (min_le_left _ _)⟩
  have hb₀ : f₀ R.b ≠ h R.b := by
    rw [← b₀.self_of_nhdsWithin (right_mem_Icc.2 R.lt.le), heb]; exact hbne
  rw [← h₀.value_eq_of_single hA hS hAc hh h₁ o₀.symm a₀.symm b₀.symm hb₀ z₀ hc
      (hm.2.trans_le (min_le_left _ _)),
    h₀.value_eq_of_single hA hS hAc hh h₂ (hout'.trans o₀.symm) (a₀.symm.trans (hffa ho))
      (b₀.symm.trans hff) hb₀ z₀ hc' (hm.2.trans_le (min_le_right _ _))]

end RunsAlong

end GraphRegion

namespace CurveDiagram

/-- **The state sum of a union is invariant under moves of a graph.** -/
theorem IsGraphMove.value_union_eq (hS : CrossingCalculus S) {A B B' : CurveDiagram S}
    (hAc : A.IsCrossingless) (hBc : B.IsCrossingless) (hB'c : B'.IsCrossingless)
    (hmove : A.IsGraphMove B B') (h : A.IsInGeneralPosition B) (h' : A.IsInGeneralPosition B') :
    h.union.value = h'.union.value := by
  obtain ⟨R, g, g', hg, hg', hb, ha, hB, hB', hout, hA⟩ := hmove
  rcases hA with hA | ⟨k, hk, hA, hbne, hane⟩
  · obtain ⟨D, hiso, hin, hD⟩ := GraphRegion.exists_isIsotopic_section hg hg' hb ha
      (D := h.union) (by rw [h.image_union, union_inter_distrib_right, hA, empty_union, hB])
    refine (hS.value_eq_of_isIsotopic hiso).trans (hS.value_eq_of_image_eq ?_)
    rw [← inter_union_sdiff D.image R.carrier, hin, hD,
      ← inter_union_sdiff h'.union.image R.carrier, h'.image_union, h.image_union,
      union_inter_distrib_right, hA, empty_union, hB', union_sdiff_distrib, union_sdiff_distrib,
      hout]
  · exact GraphRegion.RunsAlong.value_eq ⟨hBc, h, hg, hB⟩ hA hS hAc hk ⟨hB'c, h', hg', hB'⟩ hout
      hb ha hbne hane

end CurveDiagram

end Canon.MarkedSurface

end
