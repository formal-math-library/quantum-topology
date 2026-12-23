import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryEdges
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftEdge
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.UnslideIsotopy

/-!
# One landing interval on each boundary edge

The direction in which an arc in the boundary runs, with the surface on its left or on its right,
is the same all along it. So it leaves a single end towards the places where slid curves land, and
the slid curves with ends on one boundary edge come from one marked point.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.eq_of_landing_mem_inner`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

namespace IdealArc

open MarkedSurface

variable {S : MarkedSurface} (a : IdealArc S)

/-- An arc in the boundary runs with the surface on its left at a time. -/
def RunsPositively (t : ℝ) : Prop :=
  MarkedSurface.IsPositiveFrame (a t) (curveVelocityWithin S false a t) (EuclideanSpace.single 0 1)

/-- The coordinates of an arc in the boundary: the second has a derivative of constant sign near
each time, negative exactly when the arc runs positively. -/
lemma exists_hasDerivAt_coord (hb : a.IsBoundary) {p : S.carrier} (B : BoundaryBox S p) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hx : a t ∈ B.nbhd) :
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun u => B.coord (a u) 1) d t ∧
      (a.RunsPositively t ↔ d < 0) := by
  have hat : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ a t := a.contMDiffOn.contMDiffAt (Ioo_mem_nhds ht.1 ht.2)
  have hm : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) a (paramDomain false) t :=
    (hat.mdifferentiableAt (by simp)).mdifferentiableWithinAt
  have hd := B.hasDerivWithinAt_coord hm hx
  rw [show paramDomain false = univ from rfl, hasDerivWithinAt_univ] at hd
  set v := curveVelocityWithin S false a t
  set w := differential (𝓡∂ 2) (𝓡 2) B.coord (a t) v
  have hbd : a t ∈ S.boundary := hb ⟨t, ht, rfl⟩
  have pr := fun j : Fin 2 =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd
  have hw0 : w 0 = 0 := by
    refine (pr 0).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hat.continuousAt.eventually (B.isOpen_nbhd.eventually_mem hx),
      Ioo_mem_nhds ht.1 ht.2] with u hu hu'
    exact (B.coord_zero_iff _ hu).2 (hb ⟨u, hu', rfl⟩)
  have hv0 : v 0 = 0 := (B.differential_zero_iff hx hbd v).1 hw0
  refine ⟨w 1, fun h1 => ?_, pr 1, B.isPositiveFrame_inward_iff hx hbd hv0⟩
  refine a.immersion t ht ?_
  have hw : w = 0 := by
    ext j
    fin_cases j
    exacts [hw0, h1]
  have hv : v = v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [hv0]
  have hv1 : v 1 = 0 := by
    by_contra hne
    have hkey := hw
    simp only [w] at hkey
    rw [hv, map_smul, smul_eq_zero] at hkey
    obtain ⟨k, hk, hkf⟩ := exists_isPositiveFrame_iff (a t)
    have e := hkey.resolve_left hne
    have h1 := (hkf (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)).symm.trans
      (B.isPositiveFrame_iff _ hx _ _)
    have h2 := (hkf (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)).symm.trans
      (B.isPositiveFrame_iff _ hx _ _)
    simp [e] at h1 h2
    rcases hk.lt_or_gt with hn | hp <;> linarith
  have h : v = 0 := by rw [hv, hv1, zero_smul]
  simp only [v, curveVelocityWithin, paramDomain, cond_false, mfderivWithin_univ] at h
  exact h

/-- The direction of an arc in the boundary is the same at all its times. -/
theorem runsPositively_iff (hb : a.IsBoundary) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : a.RunsPositively s ↔ a.RunsPositively t := by
  have hloc : ∀ u ∈ Ioo (0 : ℝ) 1,
      ∀ᶠ w in 𝓝[Ioo 0 1] u, (a.RunsPositively u ↔ a.RunsPositively w) := by
    intro u hu
    obtain ⟨B, -⟩ := exists_boundaryBox (hb ⟨u, hu, rfl⟩) isOpen_univ (mem_univ _)
    obtain ⟨U, hUsub, hU, huU⟩ := _root_.mem_nhds_iff.1
      ((a.contMDiffOn.contMDiffAt (Ioo_mem_nhds hu.1 hu.2)).continuousAt.preimage_mem_nhds
        (B.isOpen_nbhd.mem_nhds B.mem_nbhd))
    set I := U ∩ Ioo (0 : ℝ) 1
    have hI : IsOpen I := hU.inter isOpen_Ioo
    have hf : ContDiffOn ℝ ∞ (fun w => B.coord (a w) 1) I := by
      refine (contDiff_piLp_apply (𝕜 := ℝ) (E := fun _ : Fin 2 => ℝ) (i := 1)
        (p := 2)).comp_contDiffOn
        (contMDiffOn_iff_contDiffOn.1 (B.contMDiffOn_coord.comp
          (a.contMDiffOn.mono inter_subset_right) fun w hw => hUsub hw.1))
    have hkey : ∀ w ∈ I, deriv (fun w => B.coord (a w) 1) w ≠ 0 ∧
        (a.RunsPositively w ↔ deriv (fun w => B.coord (a w) 1) w < 0) := fun w hw => by
      obtain ⟨d, hd, hder, hiff⟩ := a.exists_hasDerivAt_coord hb B hw.2 (hUsub hw.1)
      rw [hder.deriv]
      exact ⟨hd, hiff⟩
    have hc : ContinuousAt (deriv fun w => B.coord (a w) 1) u :=
      (hf.continuousOn_deriv_of_isOpen hI (by simp)).continuousAt (hI.mem_nhds ⟨huU, hu⟩)
    refine nhdsWithin_le_nhds ?_
    rcases (hkey u ⟨huU, hu⟩).1.lt_or_gt with hlt | hgt
    · filter_upwards [hc.eventually (eventually_lt_nhds hlt), hI.mem_nhds ⟨huU, hu⟩] with w hw hwI
      exact iff_of_true ((hkey u ⟨huU, hu⟩).2.2 hlt) ((hkey w hwI).2.2 hw)
    · filter_upwards [hc.eventually (eventually_gt_nhds hgt), hI.mem_nhds ⟨huU, hu⟩] with w hw hwI
      exact iff_of_false (fun h => hgt.not_gt ((hkey u ⟨huU, hu⟩).2.1 h))
        fun h => hw.not_gt ((hkey w hwI).2.1 h)
  exact isPreconnected_Ioo.induction₂ (fun u w => a.RunsPositively u ↔ a.RunsPositively w)
    hloc (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hs ht

end IdealArc

namespace MarkedSurface.ShiftBoxes

variable {S : MarkedSurface} (B : ShiftBoxes S) (T : IdealTriangulation S)

/-- The end at which a boundary edge meets the positive side of the box of a marked point is
decided by the direction of the edge. -/
lemma exists_endParam_of_landing {p : S.marked} {x : S.carrier} (hx : x ∈ B.landing p)
    {e : Fin T.numEdges} (hxe : x ∈ (T.edge e).inner) :
    ∃ (c : Bool), ∃ t ∈ Ioo (0 : ℝ) 1, T.edge e (endParam c) = p ∧
      ((T.edge e).RunsPositively t ↔ c = true) ∧ (T.edge e).IsBoundary := by
  set K := B.box p
  obtain ⟨hxn, r, hr⟩ := B.mem_landing hx
  set g : ℝ → S.carrier := fun y => K.point !₂[0, y]
  have hg : ∀ y ∈ Ioc (0 : ℝ) 2,
      g y ∈ K.nbhd ∧ K.coord (g y) = !₂[0, y] := fun y hy =>
    K.point_mem (K.mem_image _ (by simp) fun i => by
      fin_cases i
      · simp
      · simpa [abs_of_pos hy.1] using hy.2)
  have hgb : ∀ y ∈ Ioc (0 : ℝ) 2, g y ∈ S.boundary ∧ g y ∉ S.marked := fun y hy => by
    refine ⟨(K.coord_zero_iff _ (hg y hy).1).1 (by rw [(hg y hy).2]; simp), fun hm => ?_⟩
    have h := (hg y hy).2
    rw [B.eq_of_mem p _ hm (hg y hy).1, K.coord_self] at h
    exact hy.1.ne (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h)
  have hgc : ContinuousOn g (Ioc (0 : ℝ) 2) := by
    refine K.contMDiffOn_point.continuousOn.comp ?_ fun y hy => ?_
    · exact (PiLp.continuous_toLp 2 _).comp_continuousOn
        (continuousOn_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)
    · exact ⟨_, (hg y hy).1, (hg y hy).2⟩
  obtain ⟨i, hi, hib⟩ := T.exists_inner_subset_of_isPreconnected
    (C := g '' Ioc (0 : ℝ) 2) ⟨g 1, 1, ⟨one_pos, one_le_two⟩, rfl⟩
    (isPreconnected_Ioc.image g hgc)
    (by rintro _ ⟨y, hy, rfl⟩; exact (hgb y hy).1) (by rintro _ ⟨y, hy, rfl⟩; exact (hgb y hy).2)
  have hxg : x = g (Skein.Shift.shiftAngle r) := by
    show x = K.point _
    rw [← hr, K.point_coord x hxn]
  have hr2 : Skein.Shift.shiftAngle r ∈ Ioc (0 : ℝ) 2 :=
    ⟨(Skein.Shift.shiftAngle_mem r).1, (Skein.Shift.shiftAngle_mem r).2.le.trans (by norm_num)⟩
  obtain rfl : i = e := by
    by_contra hne
    exact (T.edge_disjoint hne).notMem_of_mem_left (hi ⟨_, hr2, hxg.symm⟩) hxe
  set γ := T.edge i
  -- times at which the edge is near `p` on the positive side
  choose u hu hue using fun n : ℕ => hi ⟨1 / ((n : ℝ) + 1),
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
      |>.trans one_le_two⟩, rfl⟩
  obtain ⟨t₀, ht₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq
    fun n => Ioo_subset_Icc_self (hu n)
  have hgu : Tendsto (fun n => g (1 / ((φ n : ℝ) + 1))) atTop (𝓝 (p : S.carrier)) := by
    have h1 : Tendsto (fun n => (!₂[0, 1 / ((φ n : ℝ) + 1)] : EuclideanSpace ℝ (Fin 2))) atTop
        (𝓝[K.coord '' K.nbhd] (0 : EuclideanSpace ℝ (Fin 2))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩
      · have hc : Continuous fun y : ℝ => (!₂[0, y] : EuclideanSpace ℝ (Fin 2)) :=
          (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
            fin_cases i <;> simp <;> fun_prop)
        exact (hc.tendsto' 0 0 (by ext i; fin_cases i <;> simp)).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      · have hy : 1 / ((φ n : ℝ) + 1) ∈ Ioc (0 : ℝ) 2 :=
          ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [(φ n).cast_nonneg (α := ℝ)])
            |>.trans one_le_two⟩
        exact ⟨_, (hg _ hy).1, (hg _ hy).2⟩
    have h2 := (K.contMDiffOn_point.continuousOn _ ⟨p, K.mem_nbhd, K.coord_self⟩).tendsto.comp h1
    rwa [show K.point (0 : EuclideanSpace ℝ (Fin 2)) = p by
      rw [← K.coord_self, K.point_coord _ K.mem_nbhd]] at h2
  have hp : γ t₀ = p := tendsto_nhds_unique
    (((γ.continuousOn t₀ ht₀).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, .of_forall fun n => Ioo_subset_Icc_self (hu (φ n))⟩))) (by
      refine hgu.congr fun n => (hue (φ n)).symm)
  obtain ⟨c, rfl⟩ : ∃ c, t₀ = endParam c := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht₀ with h | h | h
    exacts [⟨false, h⟩, ⟨true, h⟩,
      absurd (show γ t₀ ∈ S.marked from hp.symm ▸ p.2) (γ.notMem_marked t₀ h)]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((γ.continuousOn _ ht₀).preimage_mem_nhdsWithin
      (by rw [hp]; exact K.isOpen_nbhd.mem_nhds K.mem_nbhd))
  obtain ⟨n, hn⟩ := (hlim.eventually (Metric.ball_mem_nhds _ hδ)).exists
  set w := u (φ n)
  set y := fun s => K.coord (γ s) 1
  have hy : ∀ s ∈ uIcc (endParam c) w, γ s ∈ K.nbhd := fun s hs => by
    refine hball ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_le_of_lt (Set.abs_sub_left_of_mem_uIcc hs)
        (by rw [← Real.dist_eq]; exact hn)
    · exact uIcc_subset_Icc ht₀ (Ioo_subset_Icc_self (hu _)) hs
  have hw : 0 < y w := by
    have h := hue (φ n)
    simp only [y, w]
    rw [h, (hg _ ⟨by positivity, (div_le_one (by positivity)).2
      (by linarith [(φ n).cast_nonneg (α := ℝ)]) |>.trans one_le_two⟩).2]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    positivity
  have hy0 : y (endParam c) = 0 := by simp [y, hp, K.coord_self]
  have hyc : ContinuousOn y (uIcc (endParam c) w) :=
    (PiLp.continuous_apply 2 _ 1).comp_continuousOn (K.contMDiffOn_coord.continuousOn.comp
      (γ.continuousOn.mono (uIcc_subset_Icc ht₀ (Ioo_subset_Icc_self (hu _)))) hy)
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ K.nbhd →
      ∃ d, HasDerivAt y d s ∧ (γ.RunsPositively s ↔ d < 0) := fun s hs hsn => by
    obtain ⟨d, -, h1, h2⟩ := γ.exists_hasDerivAt_coord hib K hs hsn
    exact ⟨d, h1, h2⟩
  refine ⟨c, ?_⟩
  cases c
  · have h0w : (0 : ℝ) < w := (hu _).1
    have hsub : Ioo (0 : ℝ) w ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (hu _).2.le
    simp only [endParam, cond_false] at hy hyc hy0 hp ⊢
    rw [uIcc_of_le h0w.le] at hy hyc
    obtain ⟨ξ, hξ, he⟩ := exists_deriv_eq_slope y h0w hyc fun s hs => by
      obtain ⟨d, hd', -⟩ := hd s (hsub hs) (hy s (Ioo_subset_Icc_self hs))
      exact hd'.differentiableAt.differentiableWithinAt
    obtain ⟨d, hd', hiff⟩ := hd ξ (hsub hξ) (hy ξ (Ioo_subset_Icc_self hξ))
    refine ⟨ξ, hsub hξ, hp, iff_of_false (fun h => ?_) (by simp), hib⟩
    rw [hd'.deriv, hy0, sub_zero, sub_zero] at he
    linarith [hiff.1 h, he ▸ div_pos hw h0w]
  · have h1w : w < (1 : ℝ) := (hu _).2
    have hsub : Ioo w 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left (hu _).1.le
    simp only [endParam, cond_true] at hy hyc hy0 hp ⊢
    rw [uIcc_of_ge h1w.le] at hy hyc
    obtain ⟨ξ, hξ, he⟩ := exists_deriv_eq_slope y h1w hyc fun s hs => by
      obtain ⟨d, hd', -⟩ := hd s (hsub hs) (hy s (Ioo_subset_Icc_self hs))
      exact hd'.differentiableAt.differentiableWithinAt
    obtain ⟨d, hd', hiff⟩ := hd ξ (hsub hξ) (hy ξ (Ioo_subset_Icc_self hξ))
    refine ⟨ξ, hsub hξ, hp, iff_of_true (hiff.2 ?_) (by simp), hib⟩
    rw [hd'.deriv, hy0, zero_sub] at he
    rw [he]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hw) (by linarith)

/-- Slid ends on one edge come from one marked point. -/
theorem eq_of_landing_mem_inner {p q : S.marked} {x y : S.carrier} {e : Fin T.numEdges}
    (hx : x ∈ B.landing p) (hy : y ∈ B.landing q) (hxe : x ∈ (T.edge e).inner)
    (hye : y ∈ (T.edge e).inner) : p = q := by
  obtain ⟨c, t, ht, hp, hpos, hb⟩ := B.exists_endParam_of_landing T hx hxe
  obtain ⟨c', t', ht', hq, hpos', -⟩ := B.exists_endParam_of_landing T hy hye
  have : c = c' := Bool.eq_iff_iff.2
    (hpos.symm.trans (((T.edge e).runsPositively_iff hb ht ht').trans hpos'))
  subst this
  exact Subtype.ext (hp.symm.trans hq)

end MarkedSurface.ShiftBoxes

end Canon

end
