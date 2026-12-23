import Canon.Other.Proofs.Lemmas.Skein.LineKink.KinkShadow
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Turn
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Splice

/-!
# Kinks in place of turns of the framing

A vertically framed tangle with regular shadow whose framing is given one turn in each window of a
system is isotopic to the tangle with a kink in each window instead. This is again vertically
framed, and its shadow is regular: one transversal double point is added in each window.
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open LineKink

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace IsWindowSystem

variable {T : Tangle F} {N : ℕ} {comp : Fin N → Fin T.numLoops ⊕ Fin T.numArcs}
  {time : Fin N → ℝ} {χ : Fin N → EuclideanSpace ℝ (Fin 2) → F} {h : Fin N → ℝ → ℝ} {δ : ℝ}
  (W : IsWindowSystem T comp time χ h δ)
include W

/-- The tangle with a kink in each window. -/
def kinked (hv : T.IsVertical) (σ : T.End → ℤˣ) : StatedTangle F :=
  W.spliced hv isLocalFamily_kinkRaise σ 0

/-- Turns in the windows are isotopic to kinks. -/
theorem isIsotopic_kinked (hv : T.IsVertical) (σ : T.End → ℤˣ) :
    (W.spliced hv isLocalFamily_turned σ 0).IsIsotopic (W.kinked hv σ) := by
  refine Relation.EqvGen.symm _ _ ?_
  refine (W.isIsotopic_spliced hv isLocalFamily_kinkRaise σ).trans _ _ _ ?_
  rw [W.spliced_congr hv isLocalFamily_kinkRaise isLocalFamily_kinkTurn σ (s := 1) (s' := 0)
    fun u => by simp [kinkRaise, kinkTurn, smoothTransition.zero, smoothTransition.one]]
  refine (W.isIsotopic_spliced hv isLocalFamily_kinkTurn σ).trans _ _ _ ?_
  rw [W.spliced_congr hv isLocalFamily_kinkTurn isLocalFamily_kinkStraighten σ (s := 1) (s' := 0)
    fun u => by
      have e : straightenVel 0 u = slantVel u := by
        ext i; fin_cases i <;> simp [straightenVel, smoothTransition.zero]
      simp [kinkTurn, kinkStraighten, smoothTransition.zero, smoothTransition.one, e, vertical_eq]]
  refine (W.isIsotopic_spliced hv isLocalFamily_kinkStraighten σ).trans _ _ _ ?_
  rw [W.spliced_congr hv isLocalFamily_kinkStraighten isLocalFamily_kinkFlatten σ (s := 1) (s' := 0)
    fun u => by
      simp [kinkStraighten, kinkFlatten, straightenVel, smoothTransition.zero,
          smoothTransition.one]]
  refine (W.isIsotopic_spliced hv isLocalFamily_kinkFlatten σ).trans _ _ _ ?_
  rw [W.spliced_congr hv isLocalFamily_kinkFlatten isLocalFamily_turnFrame σ (s := 1) (s' := 0)
    fun u => by
      simp [kinkFlatten, turnFrame, carried, smoothTransition.zero, smoothTransition.one]]
  refine (W.isIsotopic_spliced hv isLocalFamily_turnFrame σ).trans _ _ _ ?_
  rw [W.spliced_congr hv isLocalFamily_turnFrame isLocalFamily_turned σ (s := 1) (s' := 0)
    fun u => by
      simp [turnFrame, turned, retwist, smoothTransition.zero, smoothTransition.one, boxPt_axis]]
  exact Relation.EqvGen.refl _

/-- The strands of the kinked tangle. -/
lemma strands_kinked (hv : T.IsVertical) (σ : T.End → ℤˣ) (c : Fin T.numLoops ⊕ Fin T.numArcs)
    (t : ℝ) : (W.kinked hv σ).strands c t = splicedStrand T comp time χ h δ kinkRaise c (0, t) := by
  cases c <;> rfl

/-- Every coordinate of a window is that of an inner time. -/
lemma exists_time (a : Fin N) {u : ℝ} (hu : |u| < 1) :
    time a + δ * u ∈ times (comp a) ∧ windowCoord (time a) δ (time a + δ * u) = u := by
  obtain ⟨h1, h2⟩ := W.time_mem a
  obtain ⟨h3, h4⟩ := abs_lt.1 hu
  have hp := W.pos
  refine ⟨?_, ?_⟩
  · rcases comp a with i | i
    · trivial
    · exact ⟨by nlinarith, by nlinarith⟩
  · rw [windowCoord_eq_of_abs_lt W.lt_half (k := 0) (by
      rw [Int.cast_zero, sub_zero, add_sub_cancel_left, abs_mul, abs_of_pos hp]; nlinarith)]
    push_cast
    field_simp
    ring

variable (hv : T.IsVertical) (σ : T.End → ℤˣ)

/-- A point of the kinked tangle is a point of a kink or a point of the tangle over no square. -/
lemma mem_image_kinked {y : F × ℝ} (hy : y ∈ (W.kinked hv σ).image) :
    (∃ a u, |u| < 1 ∧ y = windowMap (χ a) (h a) δ (kinkRaise (0, u)).1) ∨
      y ∈ T.image ∧ ∀ a, y.1 ∉ χ a '' (planePoint '' modelBox) := by
  obtain ⟨c, t, ht, rfl⟩ := (Tangle.mem_image_iff_strands _).1 hy
  change Fin T.numLoops ⊕ Fin T.numArcs at c
  erw [W.strands_kinked hv σ c t]
  by_cases hw : ∃ a, comp a = c ∧ |windowCoord (time a) δ t| < 1
  · obtain ⟨a, rfl, ha⟩ := hw
    refine .inl ⟨a, _, ha, ?_⟩
    rw [W.splicedStrand_of_window ht ha]
    rfl
  · have e : splicedStrand T comp time χ h δ kinkRaise c (0, t) = T.strands c t := dif_neg hw
    rw [e]
    exact .inr ⟨(Tangle.mem_image_iff_strands T).2 ⟨c, t, ht, rfl⟩,
      fun a ha => hw ⟨a, W.mem_window ht ha⟩⟩

/-- The points of the kinks are points of the kinked tangle. -/
lemma kink_mem_image (a : Fin N) {u : ℝ} (hu : |u| < 1) :
    windowMap (χ a) (h a) δ (kinkRaise (0, u)).1 ∈ (W.kinked hv σ).image := by
  obtain ⟨ht, e⟩ := W.exists_time a hu
  refine (Tangle.mem_image_iff_strands _).2 ⟨comp a, _, ht, ?_⟩
  erw [W.strands_kinked hv σ (comp a)]
  rw [W.splicedStrand_of_window ht (by rwa [e]), e]
  rfl

omit W in
/-- The middle half of the axis of a window on the surface. -/
private def middle (χ : Fin N → EuclideanSpace ℝ (Fin 2) → F) : Set F :=
  ⋃ a, (fun u : ℝ => χ a (planePoint (axis u))) '' Icc (-(1 / 2)) (1 / 2)

/-- Away from the middles of the windows the tangle keeps its points. -/
private lemma mem_kinked_of_notMem {y : F × ℝ} (hy : y ∈ T.image) (hn : y.1 ∉ middle χ) :
    y ∈ (W.kinked hv σ).image := by
  obtain ⟨c, t, ht, rfl⟩ := (Tangle.mem_image_iff_strands _).1 hy
  refine (Tangle.mem_image_iff_strands _).2 ⟨c, t, ht, ?_⟩
  erw [W.strands_kinked hv σ c t]
  by_cases hw : ∀ a, comp a = c → 1 / 2 ≤ |windowCoord (time a) δ t|
  · rw [W.splicedStrand_of_far isLocalFamily_kinkRaise ht hw]
  · push Not at hw
    obtain ⟨a, rfl, ha⟩ := hw
    refine absurd ?_ hn
    rw [W.strands_eq_axis ht (by linarith)]
    exact mem_iUnion.2 ⟨a, windowCoord (time a) δ t,
      ⟨(abs_lt.1 ha).1.le, (abs_lt.1 ha).2.le⟩, rfl⟩

/-- A double point of the tangle lies over no square. -/
lemma notMem_square {x : F} (hx : x ∈ T.shadowCrossings) (a : Fin N) :
    x ∉ χ a '' (planePoint '' modelBox) := by
  intro hxa
  obtain ⟨y, hy, z, hz, hne, rfl, ez⟩ := hx
  obtain ⟨c, t, ht, rfl⟩ := (Tangle.mem_image_iff_strands _).1 hy
  obtain ⟨c', t', ht', rfl⟩ := (Tangle.mem_image_iff_strands _).1 hz
  obtain ⟨rfl, hw⟩ := W.mem_window ht hxa
  obtain ⟨rfl, hw'⟩ := W.mem_window ht' (by rw [ez]; exact hxa)
  rw [W.strands_eq_axis ht hw, W.strands_eq_axis ht' hw'] at hne ez
  refine hne ?_
  have e : planePoint (axis (windowCoord (time a) δ t')) = planePoint
      (axis (windowCoord (time a) δ t)) :=
    (W.chart a).isOpenEmbedding.injective ez
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
  simp [planePoint, axis] at e1
  rw [e1]

/-- A double point of the kinked tangle is one of the tangle, over no square, or the crossing of a
kink, over which there are the two points of that kink. -/
lemma shadowCrossings_kinked_cases {x : F} (hx : x ∈ (W.kinked hv σ).shadowCrossings) :
    (x ∈ T.shadowCrossings ∧ ∀ y ∈ (W.kinked hv σ).image, y.1 = x → y ∈ T.image) ∨
      ∃ a, x = χ a (kinkShadow (π / 32)) ∧ ∀ y ∈ (W.kinked hv σ).image, y.1 = x →
        y = windowMap (χ a) (h a) δ (kinkRaise (0, π / 32)).1 ∨
          y = windowMap (χ a) (h a) δ (kinkRaise (0, -(π / 32))).1 := by
  have hsq : ∀ a u, |u| < 1 → χ a (kinkShadow u) ∈ χ a '' (planePoint '' modelBox) := fun a u hu =>
    ⟨_, ⟨_, (isLocalFamily_kinkRaise.mem_box_iff 0 u).2 hu, planePoint_kinkRaise 0 u⟩, rfl⟩
  obtain ⟨y, hy, z, hz, hne, rfl, ez⟩ := hx
  rcases W.mem_image_kinked hv σ hy with ⟨a, u, hu, rfl⟩ | ⟨hy', hyn⟩
  · rcases W.mem_image_kinked hv σ hz with ⟨b, v, hvb, rfl⟩ | ⟨-, hzn⟩
    · obtain rfl : a = b := by
        by_contra hab
        exact Set.disjoint_left.1 (W.disjoint a b hab) (hsq a u hu)
          ((show χ b (kinkShadow v) = χ a (kinkShadow u) from ez) ▸ hsq b v hvb)
      have e : kinkShadow u = kinkShadow v :=
        ((W.chart a).isOpenEmbedding.injective ez).symm
      obtain ⟨hu', -⟩ := eq_of_kinkShadow_eq e fun e' => hne (by rw [e'])
      have ex : kinkShadow u = kinkShadow (π / 32) := by
        rcases hu' with rfl | rfl
        exacts [rfl, kinkShadow_neg_pi]
      refine .inr ⟨a, congrArg (χ a) ex, fun w hw ew => ?_⟩
      rcases W.mem_image_kinked hv σ hw with ⟨b, p, hp, rfl⟩ | ⟨-, hwn⟩
      · obtain rfl : a = b := by
          by_contra hab
          exact Set.disjoint_left.1 (W.disjoint a b hab) (hsq a u hu)
            ((show χ b (kinkShadow p) = χ a (kinkShadow u) from ew) ▸ hsq b p hp)
        rcases eq_or_ne p (π / 32) with rfl | hp'
        · exact .inl rfl
        refine .inr ?_
        have e' : kinkShadow (π / 32) = kinkShadow p := by
          rw [← ex]; exact ((W.chart a).isOpenEmbedding.injective ew).symm
        rw [(eq_of_kinkShadow_eq e' hp'.symm).2]
      · exact absurd (ew ▸ hsq a u hu) (hwn a)
    · exact absurd (ez.symm ▸ hsq a u hu) (hzn a)
  · rcases W.mem_image_kinked hv σ hz with ⟨b, v, hvb, rfl⟩ | ⟨hz', -⟩
    · exact absurd ((show χ b (kinkShadow v) = y.1 from ez) ▸ hsq b v hvb) (hyn b)
    · refine .inl ⟨⟨y, hy', z, hz', hne, rfl, ez⟩, fun w hw ew => ?_⟩
      rcases W.mem_image_kinked hv σ hw with ⟨b, p, hp, rfl⟩ | ⟨hw', -⟩
      · exact absurd ((show χ b (kinkShadow p) = y.1 from ew) ▸ hsq b p hp) (hyn b)
      · exact hw'

/-- The framing of the kinked tangle is vertical. -/
lemma isVertical_kinked : (W.kinked hv σ).toTangle.IsVertical := by
  have key : ∀ c, ∀ t ∈ times c, ∃ l > (0 : ℝ),
      (splicedStrand T comp time χ h δ kinkRaise c (0, t)).vector = (0, l) := by
    intro c t ht
    by_cases hw : ∃ a, comp a = c ∧ |windowCoord (time a) δ t| < 1
    · obtain ⟨a, rfl, ha⟩ := hw
      rw [W.splicedStrand_of_window ht ha, kinkRaise,
        framed_windowMap_vertical (W.chart a) (W.smooth a)]
      exact ⟨δ, W.pos, rfl⟩
    · rw [show splicedStrand T comp time χ h δ kinkRaise c (0, t) = T.strands c t from dif_neg hw]
      rcases c with i | i
      exacts [hv.loop i t, hv.arc i t ht]
  exact ⟨fun i t => key (.inl i) t trivial, fun i t ht => key (.inr i) t ht⟩

variable [T2Space F]

/-- The kinked tangle has regular shadow. -/
theorem isRegular_kinked (hT : T.IsRegular) : (W.kinked hT.isVertical σ).toTangle.IsRegular := by
  set α := W.kinked hT.isVertical σ with hα
  refine ⟨W.isVertical_kinked hT.isVertical σ,
    (hT.finite.union (finite_range fun a => χ a (kinkShadow (π / 32)))).subset fun x hx => ?_,
    fun x hx => ?_⟩
  · rcases W.shadowCrossings_kinked_cases hT.isVertical σ hx with ⟨h', -⟩ | ⟨a, rfl, -⟩
    exacts [.inl h', .inr ⟨a, rfl⟩]
  rcases W.shadowCrossings_kinked_cases hT.isVertical σ hx with ⟨hxT, hold⟩ | ⟨a, rfl, hkink⟩
  · obtain ⟨hi, h3, hind⟩ := hT.transverse x hxT
    have hcl : IsClosed (middle χ) := isClosed_iUnion_of_finite fun a =>
      (isCompact_Icc.image ((W.chart a).isOpenEmbedding.continuous.comp
        ((planeProj.continuous).comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i <;> simp <;> fun_prop) : Continuous axis)))).isClosed
    have hxn : x ∉ middle χ := fun hm => by
      obtain ⟨a, u, hu, e⟩ := mem_iUnion.1 hm
      exact W.notMem_square hxT a ⟨_, mem_image_of_mem _ (axis_mem_modelBox.2
        (show |u| < 1 by linarith [abs_le.2 ⟨hu.1, hu.2⟩])), e⟩
    refine ⟨hi, fun y hy z hz w hw ey ez ew =>
      h3 y (hold y hy ey) z (hold z hz ez) w (hold w hw ew) ey ez ew,
      fun y hy z hz hne ey ez => ?_⟩
    obtain ⟨c, d, hc, hd, hli⟩ := hind y (hold y hy ey) z (hold z hz ez) hne ey ez
    have hcurve : ∀ {c : ℝ → F × ℝ} {y : F × ℝ}, T.IsCurveThrough c y → y.1 = x →
        α.IsCurveThrough c y := by
      intro c y hc ey
      refine ⟨hc.smooth, hc.zero, ?_⟩
      have hcont : ContinuousAt (fun u => (c u).1) 0 :=
        (Tangle.contMDiffAt_fst_comp hc.smooth.self_of_nhds).continuousAt
      filter_upwards [hc.eventually_mem, hcont.preimage_mem_nhds
        (hcl.isOpen_compl.mem_nhds (by rw [hc.zero, ey]; exact hxn))] with u hu hu'
      exact W.mem_kinked_of_notMem hT.isVertical σ hu hu'
    exact ⟨c, d, hcurve hc ey, hcurve hd ez, hli⟩
  · set kp : ℝ → F × ℝ := fun u => windowMap (χ a) (h a) δ (kinkRaise (0, u)).1 with hkp
    have hpi : |π / 32| < 1 ∧ |(-(π / 32))| < 1 := by
      rw [abs_neg, abs_of_pos (by positivity)]
      exact ⟨by linarith [pi_le_four], by linarith [pi_le_four]⟩
    have hsm : ContMDiff 𝓘(ℝ) thickeningModel ∞ kp :=
      (contMDiff_windowMap (W.chart a) (W.smooth a)).comp
        (contDiff_fst.comp (isLocalFamily_kinkRaise.smooth.comp
          (contDiff_const.prodMk contDiff_id))).contMDiff
    have hcurve : ∀ u₀, |u₀| < 1 → α.IsCurveThrough (fun u => kp (u₀ + u)) (kp u₀) ∧
        Tangle.shadowVelocityZero (fun u => kp (u₀ + u)) =
          mfderiv (𝓡 2) (𝓡∂ 2) (χ a) (kinkShadow u₀) (deriv kinkShadow u₀) := by
      intro u₀ hu₀
      refine ⟨⟨.of_forall fun u => (hsm.comp (contDiff_const.add contDiff_id).contMDiff) u,
        by simp, ?_⟩, ?_⟩
      · have ho : IsOpen {u : ℝ | |u₀ + u| < 1} := isOpen_lt (by fun_prop) continuous_const
        filter_upwards [ho.mem_nhds (show |u₀ + 0| < 1 by simpa using hu₀)] with u hu
        exact W.kink_mem_image hT.isVertical σ a hu
      · have hd : HasDerivAt (fun u => kinkShadow (u₀ + u)) (deriv kinkShadow u₀) 0 := by
          have h1 := ((contDiff_kinkShadow.differentiable (by simp) u₀).hasDerivAt)
          simpa using (show HasDerivAt kinkShadow _ (u₀ + 0) by simpa using h1).comp_const_add u₀ 0
        show curveVelocity (𝓡∂ 2) (χ a ∘ fun u => kinkShadow (u₀ + u)) 0 = _
        rw [curveVelocity, mfderiv_comp 0 ((W.chart a).smooth.mdifferentiableAt (by simp))
          hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
        rw [show kinkShadow (u₀ + 0) = kinkShadow u₀ by rw [add_zero]]
        exact congrArg (mfderiv (𝓡 2) (𝓡∂ 2) (χ a) (kinkShadow u₀)) (by
          show fderiv ℝ _ 0 1 = _
          exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ)).trans hd.deriv)
    have hi : (𝓡∂ 2).IsInteriorPoint (χ a (kinkShadow (π / 32))) := (W.chart a).isInteriorPoint _
    refine ⟨hi, fun y hy z hz w hw ey ez ew => ?_, fun y hy z hz hne ey ez => ?_⟩
    · rcases hkink y hy ey with rfl | rfl <;> rcases hkink z hz ez with rfl | rfl <;>
        rcases hkink w hw ew with rfl | rfl <;> simp
    · have hli : LinearIndependent ℝ
          ![Tangle.shadowVelocityZero fun u => kp (π / 32 + u),
            Tangle.shadowVelocityZero fun u => kp (-(π / 32) + u)] := by
        rw [(hcurve _ hpi.1).2, (hcurve _ hpi.2).2, kinkShadow_neg_pi]
        have hl := linearIndependent_deriv_kinkShadow.map'
          (mfderiv (𝓡 2) (𝓡∂ 2) (χ a) (kinkShadow (π / 32))).toLinearMap
          (LinearMap.ker_eq_bot.2 ((W.chart a).bijective _).1)
        rw [show (![mfderiv (𝓡 2) (𝓡∂ 2) (χ a) (kinkShadow (π / 32)) (deriv kinkShadow (π / 32)),
            mfderiv (𝓡 2) (𝓡∂ 2) (χ a) (kinkShadow (π / 32)) (deriv kinkShadow (-(π / 32)))] :
            Fin 2 → EuclideanSpace ℝ (Fin 2)) =
          (mfderiv (𝓡 2) (𝓡∂ 2) (χ a) (kinkShadow (π / 32))).toLinearMap ∘
            ![deriv kinkShadow (π / 32), deriv kinkShadow (-(π / 32))] from
          funext fun j => by fin_cases j <;> rfl]
        exact hl
      rcases hkink y hy ey with rfl | rfl <;> rcases hkink z hz ez with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨_, _, (hcurve _ hpi.1).1, (hcurve _ hpi.2).1, hli⟩
      · exact ⟨_, _, (hcurve _ hpi.2).1, (hcurve _ hpi.1).1,
          LinearIndependent.pair_symm_iff.1 hli⟩
      · exact absurd rfl hne

end IsWindowSystem

end Canon.Skein

end
