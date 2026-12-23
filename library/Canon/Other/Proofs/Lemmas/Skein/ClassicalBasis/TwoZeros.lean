import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SectionGlue
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SectionVariant
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.StraightenExists
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.TwoCrossings
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Union
import Canon.Other.Proofs.Lemmas.Analysis.SimpleZeros

/-!
# Removing two crossings of two sections

Two adjacent crossings of two sections are removed without changing the value: the parallel state,
to which the value reduces, moves to any two sections that do not cross.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A continuous function without zeros on an interval has the same sign at two of its points. -/
lemma mul_pos_of_ne_zero {k : ℝ → ℝ} {x y : ℝ} (hk : ContinuousOn k (uIcc x y))
    (hne : ∀ z ∈ uIcc x y, k z ≠ 0) : 0 < k x * k y := by
  refine (mul_ne_zero (hne x left_mem_uIcc) (hne y right_mem_uIcc)).lt_or_gt.resolve_left
    fun hn => ?_
  have h0 : (0 : ℝ) ∈ uIcc (k x) (k y) := by
    rcases mul_neg_iff.1 hn with h | h
    · exact mem_uIcc.2 (.inr ⟨h.2.le, h.1.le⟩)
    · exact mem_uIcc.2 (.inl ⟨h.1.le, h.2.le⟩)
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hk h0
  exact hne z hz hz0

/-- A continuous function with one simple zero in an interval changes its sign. -/
lemma mul_neg_of_simple_zero {k : ℝ → ℝ} {x y c : ℝ} (hk : ContinuousOn k (Icc x y))
    (hc : c ∈ Ioo x y) (h0 : k c = 0) (hd : deriv k c ≠ 0)
    (hne : ∀ z ∈ Icc x y, k z = 0 → z = c) : k x * k y < 0 := by
  have hxy : x < y := hc.1.trans hc.2
  have hx : k x ≠ 0 := fun e => hc.1.ne (hne x (left_mem_Icc.2 hxy.le) e)
  have hy : k y ≠ 0 := fun e => hc.2.ne' (hne y (right_mem_Icc.2 hxy.le) e)
  have hset : {z ∈ Ioo x y | k z = 0} = {c} := Set.ext fun z =>
    ⟨fun h => hne z (Ioo_subset_Icc_self h.1) h.2, fun h => by subst h; exact ⟨hc, h0⟩⟩
  have := even_ncard_zeros_iff hxy hk hx hy fun z hz e => by rw [hne z hz e]; exact hd
  rw [hset, ncard_singleton] at this
  exact (mul_ne_zero hx hy).lt_or_gt.resolve_right fun h => absurd (this.2 h) Nat.not_even_one

namespace GraphRegion

variable {R : GraphRegion S} {g h L U : ℝ → ℝ} {D : CurveDiagram S}

/-- The union of two diagrams, each with one section, in a region. -/
lemma union_inter_carrier {A B : CurveDiagram S} (hgp : A.IsInGeneralPosition B)
    (hA : A.image ∩ R.carrier = R.graph h) (hB : B.image ∩ R.carrier = R.graph g) :
    hgp.union.image ∩ R.carrier = R.graph g ∪ R.graph h := by
  rw [hgp.image_union, union_inter_distrib_right, hA, hB, union_comm]

/-- A common point of two sections is a crossing of the union. -/
lemma mem_crossingPoints_union {A B : CurveDiagram S} (hg : R.IsSection g)
    (hgp : A.IsInGeneralPosition B)
    (hA : A.image ∩ R.carrier = R.graph h) (hB : B.image ∩ R.carrier = R.graph g) {u : ℝ}
    (hu : u ∈ Ioo R.a R.b) (he : g u - h u = 0) :
    R.coords.invFun (planePoint u (g u)) ∈ hgp.union.crossingPoints := by
  rw [hgp.crossingPoints_union]
  exact .inr ⟨⟨(hA.ge ⟨u, hu, by simp only [sub_eq_zero.1 he]⟩).1, (hB.ge ⟨u, hu, rfl⟩).1⟩,
    (R.carrier_subset_freePoints ⟨_, hg.mem_band hu, rfl⟩).2⟩

/-- Two crossings of two sections in a region with open left end disappear: the value is that of a
diagram along two sections one below the other with the same germs at the sides. -/
theorem exists_value_eq_pair (hS : CrossingCalculus S) (hop : R.lo R.a < R.hi R.a)
    (hg : R.IsSection g) (hh : R.IsSection h) (hL : R.IsSection L) (hU : R.IsSection U) {c d : ℝ}
    (hc : c ∈ Ioo R.a R.b) (hd : d ∈ Ioo R.a R.b) (hcd : c < d)
    (hc0 : g c - h c = 0) (hd0 : g d - h d = 0)
    (hc' : deriv (fun u => g u - h u) c ≠ 0) (hd' : deriv (fun u => g u - h u) d ≠ 0)
    (hl : ∀ u ∈ Ico R.a c, g u - h u < 0) (hmid : ∀ u ∈ Ioo c d, 0 < g u - h u)
    (hr : ∀ u ∈ Ioc d R.b, g u - h u < 0)
    (hD : D.image ∩ R.carrier = R.graph g ∪ R.graph h)
    (hcr : R.coords.invFun (planePoint c (g c)) ∈ D.crossingPoints)
    (hdr : R.coords.invFun (planePoint d (g d)) ∈ D.crossingPoints)
    (hLU : R.Precedes L U) (haL : g =ᶠ[𝓝[Icc R.a R.b] R.a] L)
    (haU : h =ᶠ[𝓝[Icc R.a R.b] R.a] U) (hbL : g =ᶠ[𝓝[Icc R.a R.b] R.b] L)
    (hbU : h =ᶠ[𝓝[Icc R.a R.b] R.b] U) :
    ∃ D' : CurveDiagram S, D.value = D'.value ∧ D'.image ∩ R.carrier = R.graph L ∪ R.graph U ∧
      D'.image \ R.carrier = D.image \ R.carrier := by
  obtain ⟨E, hEc, hEd⟩ := exists_straightening_two hg hh hc hd hcd hc0 hd0 hc' hd'
    (fun u hu => hl u (Ioo_subset_Ico_self hu)) hmid (fun u hu => hr u (Ioo_subset_Ioc_self hu))
  have hpt : ∀ x, hump x = 0 →
      E.coords.invFun (planePoint x 0) = R.coords.invFun (planePoint (E.point x) (g (E.point x))) :=
    fun x hx => by
      rw [E.coords_invFun_eq]
      simp only [Straightening.unstraighten, planePoint_apply_zero, planePoint_apply_one]
      rw [E.pullback_of_eq (E.point_mem x) (by rw [E.base_point]; exact hx.symm)]
  have hsrc : E.coords.source = R.carrier := rfl
  have hD' : D.image ∩ E.coords.source = E.coords.invFun '' crossedGraphs hump := by
    rw [hsrc, hD, E.graph_eq_image, E.graph_eq_image_neg, ← image_union]
    refine congrArg _ (Set.ext fun w => ?_)
    exact abs_eq_abs.symm
  obtain ⟨P, hv, hP, hPout⟩ := PlaneCoords.exists_parallel_two (κ := E.coords) hS rfl
    R.carrier_subset_freePoints hD'
    (by rw [hpt _ (sub_eq_zero.2 (roundedAbs_eq_one_iff.2 (by simp)).symm), hEc]; exact hcr)
    (by rw [hpt _ (sub_eq_zero.2 (roundedAbs_eq_one_iff.2 (by simp)).symm), hEd]; exact hdr)
  -- the parallel sections
  set θ : ℝ → ℝ := fun x => bendWidth (hump x)
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_bendWidth.comp (contDiff_const.sub contDiff_roundedAbs)
  have hfar : ∀ u ∈ Ioo R.a R.b, u < E.point (-2) ∨ E.point 2 < u →
      E.pullback (fun x => -θ x) u = g u ∧ E.pullback θ u = h u := fun u hu hu' => by
    have hx : 2 < |E.base u| := by
      rcases hu' with hlt | hlt <;>
        rw [← E.point_base u hu, E.strictMono_point.lt_iff_lt] at hlt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact hlt
    have hm : θ (E.base u) = -(1 - roundedAbs (E.base u)) := by
      simp only [θ, hump]
      rw [roundedAbs_of_half_le_abs (by linarith), bendWidth_of_le_abs, abs_of_neg (by linarith)]
      rw [abs_of_neg (by linarith)]; linarith
    exact ⟨E.pullback_of_eq hu (by simp only [hm, neg_neg]),
      E.pullback_of_eq_neg hu (by simp only [hm])⟩
  have hga : ∀ᶠ u in 𝓝[Ioo R.a R.b] R.a,
      E.pullback (fun x => -θ x) u = g u ∧ E.pullback θ u = h u := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (E.point_mem (-2)).1)] with u hu hu'
    exact hfar u hu (.inl hu')
  have hgb : ∀ᶠ u in 𝓝[Ioo R.a R.b] R.b,
      E.pullback (fun x => -θ x) u = g u ∧ E.pullback θ u = h u := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (E.point_mem 2).2)] with u hu hu'
    exact hfar u hu (.inr hu')
  obtain ⟨G₁, h₁, e₁, i₁, a₁, b₁⟩ := exists_glue (E.contDiffOn_pullback hθ.neg)
    (fun u hu => E.pullback_mem _ hu) hg hg (hga.mono fun _ => And.left)
    (hgb.mono fun _ => And.left)
  obtain ⟨G₂, h₂, e₂, i₂, a₂, b₂⟩ := exists_glue (E.contDiffOn_pullback hθ)
    (fun u hu => E.pullback_mem _ hu) hh hh (hga.mono fun _ => And.right)
    (hgb.mono fun _ => And.right)
  have hP' : P.image ∩ R.carrier = R.graph G₁ ∪ R.graph G₂ := by
    rw [← hsrc, hP, i₁, i₂, ← E.image_graph_univ, ← E.image_graph_univ, ← image_union]
    refine congrArg _ (Set.ext fun w => ?_)
    exact (abs_eq (bendWidth_pos _).le).trans or_comm
  have hpre : R.Precedes G₁ G₂ := by
    refine ⟨fun u hu => ?_, fun _ => ?_, fun h' => absurd h' hop.ne⟩
    · rcases eq_or_lt_of_le hu.2 with rfl | hu'
      · rw [← b₁.self_of_nhdsWithin (right_mem_Icc.2 R.lt.le),
          ← b₂.self_of_nhdsWithin (right_mem_Icc.2 R.lt.le)]
        exact sub_neg.1 (hr _ ⟨hd.2, le_rfl⟩)
      · rw [e₁ ⟨hu.1, hu'⟩, e₂ ⟨hu.1, hu'⟩]
        exact E.pullback_lt ⟨hu.1, hu'⟩ (by
          have := bendWidth_pos (hump (E.base u))
          simp only [θ]; linarith)
    · rw [← a₁.self_of_nhdsWithin (left_mem_Icc.2 R.lt.le),
        ← a₂.self_of_nhdsWithin (left_mem_Icc.2 R.lt.le)]
      exact sub_neg.1 (hl _ ⟨le_rfl, hc.1⟩)
  obtain ⟨D', hiso, hin, hout⟩ := exists_isIsotopic_pair h₁ h₂ hL hU hpre hLU
    (b₁.symm.trans hbL) (b₂.symm.trans hbU) (fun _ => a₁.symm.trans haL)
    (fun _ => a₂.symm.trans haU) hP'
  exact ⟨D', hv.trans (hS.value_eq_of_isIsotopic hiso), hin, hout.trans hPout⟩

/-- A diagram with the points of a union inside and outside a region has its value. -/
lemma value_eq_union (hS : CrossingCalculus S) {A B B' : CurveDiagram S}
    (hgp : A.IsInGeneralPosition B) (hgp' : A.IsInGeneralPosition B')
    (hA : A.image ∩ R.carrier = R.graph h) (hB' : B'.image ∩ R.carrier = R.graph g)
    (hBB' : B'.image \ R.carrier = B.image \ R.carrier)
    (hin : D.image ∩ R.carrier = R.graph g ∪ R.graph h)
    (hout : D.image \ R.carrier = hgp.union.image \ R.carrier) :
    D.value = hgp'.union.value := by
  refine hS.value_eq_of_image_eq ?_
  rw [← inter_union_sdiff D.image R.carrier, hin, hout,
    ← inter_union_sdiff hgp'.union.image R.carrier, union_inter_carrier hgp' hA hB',
    hgp.image_union, hgp'.image_union, union_sdiff_distrib, union_sdiff_distrib, hBB']

/-- Changing one section removes two adjacent crossings with the other without changing the
value. -/
theorem value_eq_of_two_zeros (hS : CrossingCalculus S) {A B B' : CurveDiagram S} {g' : ℝ → ℝ}
    (hgp : A.IsInGeneralPosition B) (hgp' : A.IsInGeneralPosition B')
    (hg : R.IsSection g) (hg' : R.IsSection g') (hh : R.IsSection h)
    (hA : A.image ∩ R.carrier = R.graph h) (hB : B.image ∩ R.carrier = R.graph g)
    (hB' : B'.image ∩ R.carrier = R.graph g') (hBB' : B'.image \ R.carrier = B.image \ R.carrier)
    {p p' c d q' q : ℝ} (hp : R.a < p) (hpp : p < p') (hpc : p' < c) (hcd : c < d) (hdq : d < q')
    (hqq : q' < q) (hq : q < R.b) (hc0 : g c - h c = 0) (hd0 : g d - h d = 0)
    (hz : ∀ u ∈ Icc p q, g u - h u = 0 → u = c ∨ u = d)
    (hne : ∀ u ∈ Icc p q, g' u - h u ≠ 0)
    (heq : ∀ u ∈ Icc R.a R.b, u ∉ Icc p' q' → g u = g' u) :
    hgp.union.value = hgp'.union.value := by
  have hpq : p < q := by linarith
  have hin : ∀ u ∈ Icc p q, u ∈ Ioo R.a R.b := fun u hu => ⟨hp.trans_le hu.1, hu.2.trans_lt hq⟩
  have hcI : c ∈ Icc p q := ⟨by linarith, by linarith⟩
  have hdI : d ∈ Icc p q := ⟨by linarith, by linarith⟩
  have hD := union_inter_carrier hgp hA hB
  have hsimple : ∀ u ∈ Icc p q, g u - h u = 0 → deriv (fun u => g u - h u) u ≠ 0 := fun u hu e =>
    deriv_sub_ne_zero hg hh hA hB hgp (hin u hu) e
  set k : ℝ → ℝ := fun u => g u - h u
  have hsub : Icc p q ⊆ Icc R.a R.b := Icc_subset_Icc hp.le hq.le
  have hk : ContinuousOn k (Icc p q) := (hg.1.continuousOn.sub hh.1.continuousOn).mono hsub
  have hk' : ContinuousOn (fun u => g' u - h u) (Icc p q) :=
    (hg'.1.continuousOn.sub hh.1.continuousOn).mono hsub
  obtain ⟨m, hm⟩ : (Ioo c d).Nonempty := nonempty_Ioo.2 hcd
  have hmI : m ∈ Icc p q := ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hs : ∀ {x y : ℝ}, x ∈ Icc p q → y ∈ Icc p q → (∀ z ∈ uIcc x y, z ≠ c ∧ z ≠ d) →
      0 < k x * k y := fun hx hy h => by
    have hI := uIcc_subset_Icc hx hy
    exact mul_pos_of_ne_zero (hk.mono hI) fun z hz' e =>
      (hz z (hI hz') e).elim (h z hz').1 (h z hz').2
  have h1 : k p * k m < 0 := mul_neg_of_simple_zero
    (hk.mono (Icc_subset_Icc le_rfl hmI.2)) ⟨by linarith, hm.1⟩ hc0 (hsimple c hcI hc0)
    fun z hz' e => (hz z ⟨hz'.1, hz'.2.trans hmI.2⟩ e).resolve_right
      fun e' => by linarith [hz'.2, hm.2]
  have h2 : k m * k q < 0 := mul_neg_of_simple_zero
    (hk.mono (Icc_subset_Icc hmI.1 le_rfl)) ⟨hm.2, by linarith⟩ hd0 (hsimple d hdI hd0)
    fun z hz' e => (hz z ⟨hmI.1.trans hz'.1, hz'.2⟩ e).resolve_left
      fun e' => by linarith [hz'.1, hm.1]
  have hl : ∀ u ∈ Ico p c, 0 < k p * k u := fun u hu => hs (left_mem_Icc.2 hpq.le)
    ⟨hu.1, by linarith [hu.2]⟩ fun z hz' => by
      rw [uIcc_of_le hu.1] at hz'
      constructor <;> linarith [hz'.2, hu.2]
  have hmid : ∀ u ∈ Ioo c d, 0 < k m * k u := fun u hu => hs hmI
    ⟨by linarith [hu.1], by linarith [hu.2]⟩ fun z hz' => by
      have := (ordConnected_Ioo.uIcc_subset hm hu) hz'
      exact ⟨this.1.ne', this.2.ne⟩
  have hr : ∀ u ∈ Ioc d q, 0 < k q * k u := fun u hu => hs (right_mem_Icc.2 hpq.le)
    ⟨by linarith [hu.1], hu.2⟩ fun z hz' => by
      rw [uIcc_of_ge hu.2] at hz'
      constructor <;> linarith [hz'.1, hu.1]
  have heqp : g p = g' p :=
    heq p (hsub (left_mem_Icc.2 hpq.le)) fun h => hpp.not_ge h.1
  have hnew : ∀ u ∈ Icc p q, 0 < k p * (g' u - h u) := fun u hu => by
    have hsame := mul_pos_of_ne_zero (hk'.mono (uIcc_subset_Icc (left_mem_Icc.2 hpq.le) hu))
      fun z hz' => hne z (uIcc_subset_Icc (left_mem_Icc.2 hpq.le) hu hz')
    show 0 < (g p - h p) * (g' u - h u)
    rwa [heqp]
  -- the part of the region over the interval
  set Q := R.cut hp hpq hq.le
  have hQD : hgp.union.image ∩ Q.carrier = Q.graph g ∪ Q.graph h :=
    inter_cut_carrier hp hpq hq.le hg hh hD
  have hQg := hg.cut hp hpq hq.le
  have hQh := hh.cut hp hpq hq.le
  have hQg' := hg'.cut hp hpq hq.le
  have hop : Q.lo Q.a < Q.hi Q.a := R.lo_lt_hi p ⟨hp, hsub (left_mem_Icc.2 hpq.le) |>.2⟩
  have hga : g =ᶠ[𝓝[Icc p q] p] g' := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hpp)] with u hu hu'
    exact heq u (hsub hu) fun h => (mem_Iio.1 hu').not_ge h.1
  have hgb : g =ᶠ[𝓝[Icc p q] q] g' := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hqq)] with u hu hu'
    exact heq u (hsub hu) fun h => (mem_Ioi.1 hu').not_ge h.2
  have hcC : c ∈ Ioo p q := ⟨by linarith, by linarith⟩
  have hdC : d ∈ Ioo p q := ⟨by linarith, by linarith⟩
  have hxc := mem_crossingPoints_union hg hgp hA hB (hin c hcI) hc0
  have hxd := mem_crossingPoints_union hg hgp hA hB (hin d hdI) hd0
  obtain ⟨D', hv, hin', hout⟩ : ∃ D' : CurveDiagram S, hgp.union.value = D'.value ∧
      D'.image ∩ Q.carrier = Q.graph g' ∪ Q.graph h ∧
      D'.image \ Q.carrier = hgp.union.image \ Q.carrier := by
    rcases (mul_ne_zero_iff.1 h1.ne).1.lt_or_gt with hp0 | hp0
    · exact exists_value_eq_pair hS hop hQg hQh hQg' hQh hcC hdC hcd hc0 hd0 (hsimple c hcI hc0)
        (hsimple d hdI hd0) (fun u hu => neg_of_mul_pos_right (hl u hu) hp0.le)
        (fun u hu => pos_of_mul_pos_right (hmid u hu)
          (pos_of_mul_neg_right h1 hp0.le).le)
        (fun u hu => neg_of_mul_pos_right (hr u hu)
          (neg_of_mul_neg_right h2 (pos_of_mul_neg_right h1 hp0.le).le).le) hQD hxc hxd
        ⟨fun u hu => sub_neg.1 (neg_of_mul_pos_right (hnew u (Ioc_subset_Icc_self hu)) hp0.le),
          fun _ => sub_neg.1 (neg_of_mul_pos_right (hnew p (left_mem_Icc.2 hpq.le)) hp0.le),
          fun e => absurd e hop.ne⟩
        hga .rfl hgb .rfl
    · have hm0 : k m < 0 := neg_of_mul_neg_right h1 hp0.le
      have hq0 : 0 < k q := pos_of_mul_neg_right h2 hm0.le
      have hd' : ∀ u ∈ Icc p q, k u = 0 → deriv (fun u => h u - g u) u ≠ 0 := fun u hu e => by
        rw [show (fun u => h u - g u) = fun u => -k u from funext fun u => by simp [k],
          deriv.fun_neg, neg_ne_zero]
        exact hsimple u hu e
      have ec : h c = g c := (sub_eq_zero.1 hc0).symm
      have ed : h d = g d := (sub_eq_zero.1 hd0).symm
      obtain ⟨D', hv, hin', hout⟩ := exists_value_eq_pair hS hop hQh hQg hQh hQg' hcC hdC hcd
        (sub_eq_zero.2 ec) (sub_eq_zero.2 ed) (hd' c hcI hc0) (hd' d hdI hd0)
        (fun u hu => sub_neg.2 (sub_pos.1 (pos_of_mul_pos_right (hl u hu) hp0.le)))
        (fun u hu => sub_pos.2 (sub_neg.1 (neg_of_mul_pos_right (hmid u hu) hm0.le)))
        (fun u hu => sub_neg.2 (sub_pos.1 (pos_of_mul_pos_right (hr u hu) hq0.le)))
        (hQD.trans (union_comm _ _)) (ec.symm ▸ hxc) (ed.symm ▸ hxd)
        ⟨fun u hu => sub_pos.1 (pos_of_mul_pos_right (hnew u (Ioc_subset_Icc_self hu)) hp0.le),
          fun _ => sub_pos.1 (pos_of_mul_pos_right (hnew p (left_mem_Icc.2 hpq.le)) hp0.le),
          fun e => absurd e hop.ne⟩
        .rfl hga .rfl hgb
      exact ⟨D', hv, hin'.trans (union_comm _ _), hout⟩
  obtain ⟨hin'', hout'⟩ := inter_carrier_of_cut hp hpq hq.le hg hg' hh
    (fun u hu => heq u (Ioo_subset_Icc_self hu.1) fun h => hu.2
      ⟨hpp.trans_le h.1, h.2.trans_lt hqq⟩) hD hin' hout
  exact hv.trans (value_eq_union hS hgp hgp' hA hB' hBB' hin'' hout')

end GraphRegion

end Canon.MarkedSurface

end
