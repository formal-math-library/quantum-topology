import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Components
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Two parametrisations of the points of a diagram without crossings

Diagrams without crossings with the same points differ by the numbering of their curves and by
smooth changes of parameter: bijections of degree `±1` of the line for loops and of the unit
interval for arcs, also for arcs with both ends at one marked point.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A continuous change of parameter between regular paths is smooth and regular. -/
lemma IsRegularPath.contDiffOn_reparam {c c' : ℝ → S.carrier} (hc : IsRegularPath S c)
    (hc' : IsRegularPath S c') {u : ℝ → ℝ} (huc : ContinuousOn u (Icc 0 1))
    (hu : MapsTo u (Icc 0 1) (Icc 0 1)) (he : ∀ t ∈ Icc (0 : ℝ) 1, c' (u t) = c t) :
    ContDiffOn ℝ ∞ u (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) t ≠ 0 := by
  have hI := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hsmooth : ContDiffOn ℝ ∞ u (Icc 0 1) := fun t₀ ht₀ => by
    set w₀ := u t₀
    set κ := extChartAt (𝓡∂ 2) (c' w₀)
    set W := (chartAt (EuclideanHalfSpace 2) (c' w₀)).source
    have hW : IsOpen W := (chartAt (EuclideanHalfSpace 2) (c' w₀)).open_source
    have hw₀ : c' w₀ ∈ W := mem_chart_source _ _
    have hv : derivWithin (κ ∘ c') (Icc 0 1) w₀ ≠ 0 := by
      intro h0
      refine hc'.velocity_ne_zero w₀ (hu ht₀) ?_
      rw [← h0]
      exact curveVelocityWithin_eq (hu ht₀) (hc'.continuousOn w₀ (hu ht₀))
        (hc'.hasDerivWithinAt_extChartAt (hu ht₀) hw₀).differentiableWithinAt.hasDerivWithinAt
    obtain ⟨m, hm⟩ : ∃ m, derivWithin (κ ∘ c') (Icc 0 1) w₀ m ≠ 0 :=
      not_forall.1 fun h => hv (by ext m; simpa using h m)
    obtain ⟨V', hV', hw₀V', hV'sub⟩ := mem_nhdsWithin.1
      (inter_mem ((hc'.continuousOn w₀ (hu ht₀)).preimage_mem_nhdsWithin (hW.mem_nhds hw₀))
        (((EuclideanSpace.proj (𝕜 := ℝ) m).continuous.continuousAt.comp_continuousWithinAt
          (hc'.continuousWithinAt_derivWithin (hu ht₀) hw₀)).preimage_mem_nhdsWithin
          (isOpen_ne.mem_nhds hm)))
    obtain ⟨V, hV, ht₀V, hVsub⟩ := mem_nhdsWithin.1
      ((huc t₀ ht₀).preimage_mem_nhdsWithin (hV'.mem_nhds hw₀V'))
    have hmaps : MapsTo u (Icc 0 1 ∩ V) (Icc 0 1 ∩ V') := fun t ht =>
      ⟨hu ht.1, hVsub ⟨ht.2, ht.1⟩⟩
    have hsrc : MapsTo c' (Icc 0 1 ∩ V') W := fun w hw => (hV'sub ⟨hw.2, hw.1⟩).1
    have hsrc' : MapsTo c (Icc 0 1 ∩ V) W := fun t ht => he t ht.1 ▸ hsrc (hmaps ht)
    have hsm : ∀ {f : ℝ → S.carrier} {X : Set ℝ}, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f X →
        MapsTo f X W → ContDiffOn ℝ ∞ (fun t => κ (f t) m) X := fun {f X} hf hX =>
      (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff.comp_contDiffOn
        (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp hf hX))
    have hd := contDiffOn_of_comp_eq (hI.inter hV) (hI.inter hV')
      (hsm (hc.contMDiffOn.mono inter_subset_left) hsrc')
      (hsm (hc'.contMDiffOn.mono inter_subset_left) hsrc) (huc.mono inter_subset_left) hmaps
      (fun t ht => congrArg (κ · m) (he t ht.1)) fun w hw => by
        have h := (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp_hasDerivWithinAt w
          ((hc'.hasDerivWithinAt_extChartAt hw.1 (hsrc hw)).differentiableWithinAt.hasDerivWithinAt)
        rw [derivWithin_inter (hV'.mem_nhds hw.2)]
        exact (h.derivWithin (hI w hw.1)).symm ▸ (hV'sub ⟨hw.2, hw.1⟩).2
    exact (contDiffWithinAt_inter (hV.mem_nhds ht₀V)).1 (hd t₀ ⟨ht₀, ht₀V⟩)
  refine ⟨hsmooth, fun t ht h0 => hc.velocity_ne_zero t ht ?_⟩
  have hx : c' (u t) ∈ (chartAt (EuclideanHalfSpace 2) (c t)).source := by
    rw [he t ht]; exact mem_chart_source _ _
  have h := (hc'.hasDerivWithinAt_extChartAt (hu ht) hx).scomp t
    ((hsmooth.differentiableOn (by simp) t ht).hasDerivWithinAt) hu
  rw [h0] at h
  exact curveVelocityWithin_eq ht (hc.continuousOn t ht)
    ((h.congr_deriv (zero_smul ℝ _)).congr (fun s hs => by simp [he s hs]) (by simp [he t ht]))

/-- A monotone bijection of the open unit interval extends continuously to its ends. -/
private lemma exists_extension_of_strictMonoOn {g : ℝ → ℝ} (hm : StrictMonoOn g (Ioo 0 1))
    (hI : MapsTo g (Ioo 0 1) (Ioo 0 1)) (hs : SurjOn g (Ioo 0 1) (Ioo 0 1)) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) ∧ MapsTo v (Icc 0 1) (Icc 0 1) ∧ EqOn v g (Ioo 0 1) := by
  classical
  set v : ℝ → ℝ := fun t => if t ∈ Ioo (0 : ℝ) 1 then g t else t with hv
  have hvt : ∀ t ∈ Ioo (0 : ℝ) 1, v t = g t := fun t ht => if_pos ht
  have hmaps : MapsTo v (Icc 0 1) (Icc 0 1) := fun t ht => by
    by_cases h : t ∈ Ioo (0 : ℝ) 1
    · rw [hvt t h]; exact Ioo_subset_Icc_self (hI h)
    · rwa [show v t = t from if_neg h]
  have hmono : MonotoneOn v (Icc 0 1) := fun a ha b hb hab => by
    rcases ha.1.eq_or_lt with rfl | ha0
    · rw [show v 0 = 0 by simp [hv]]; exact (hmaps hb).1
    rcases hb.2.eq_or_lt with rfl | hb1
    · rw [show v 1 = 1 by simp [hv]]; exact (hmaps ha).2
    rw [hvt a ⟨ha0, hab.trans_lt hb1⟩, hvt b ⟨ha0.trans_le hab, hb1⟩]
    exact hm.monotoneOn ⟨ha0, hab.trans_lt hb1⟩ ⟨ha0.trans_le hab, hb1⟩ hab
  have hsurj : SurjOn v (Icc 0 1) (Icc 0 1) := fun w hw => by
    by_cases h : w ∈ Ioo (0 : ℝ) 1
    · obtain ⟨t, ht, e⟩ := hs h
      exact ⟨t, Ioo_subset_Icc_self ht, (hvt t ht).trans e⟩
    · exact ⟨w, hw, if_neg h⟩
  refine ⟨v, continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp
    (Monotone.continuous_of_surjective (f := hmaps.restrict v _ _)
      (fun a b hab => hmono a.2 b.2 hab) fun w => ?_)), hmaps, hvt⟩
  obtain ⟨t, ht, e⟩ := hsurj w.2
  exact ⟨⟨t, ht⟩, Subtype.ext e⟩

/-- A continuous bijection of the open unit interval extends continuously to its ends. -/
private lemma exists_extension_Icc {g : ℝ → ℝ} (hc : ContinuousOn g (Ioo 0 1))
    (hI : MapsTo g (Ioo 0 1) (Ioo 0 1)) (hs : SurjOn g (Ioo 0 1) (Ioo 0 1))
    (hinj : InjOn g (Ioo 0 1)) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) ∧ MapsTo v (Icc 0 1) (Icc 0 1) ∧ EqOn v g (Ioo 0 1) := by
  rcases hc.strictMonoOn_of_injOn_Ioo zero_lt_one hinj with h | h
  · exact exists_extension_of_strictMonoOn h hI hs
  obtain ⟨v, hvc, hv, hve⟩ := exists_extension_of_strictMonoOn (g := fun t => 1 - g t)
    (fun a ha b hb hab => sub_lt_sub_left (h ha hb hab) 1)
    (fun t ht => ⟨by linarith [(hI ht).2], by linarith [(hI ht).1]⟩) fun w hw => by
      obtain ⟨t, ht, e⟩ := hs (show 1 - w ∈ Ioo (0 : ℝ) 1 from
        ⟨by linarith [hw.2], by linarith [hw.1]⟩)
      exact ⟨t, ht, by simp [e]⟩
  exact ⟨fun t => 1 - v t, continuousOn_const.sub hvc,
    fun t ht => ⟨by linarith [(hv ht).2], by linarith [(hv ht).1]⟩,
    fun t ht => by simp [hve ht]⟩

/-- Paths on the open interval which are injective, run through the same points and leave the
marked points only at the ends differ by a continuous change of parameter. -/
lemma exists_continuous_reparam {c c' : ℝ → S.carrier} (hc : ContinuousOn c (Icc 0 1))
    (hc' : ContinuousOn c' (Icc 0 1)) (hinj : InjOn c (Ioo 0 1)) (hinj' : InjOn c' (Ioo 0 1))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, c' t ∉ S.marked ↔ t ∈ Ioo 0 1)
    (himg : c '' Ioo 0 1 = c' '' Ioo 0 1) :
    ∃ u : ℝ → ℝ, ContinuousOn u (Icc 0 1) ∧ MapsTo u (Icc 0 1) (Icc 0 1) ∧
      MapsTo u (Ioo 0 1) (Ioo 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, c' (u t) = c t := by
  -- away from the marked points the second path is an embedding
  let U : Set S.carrier := (S.marked : Set S.carrier)ᶜ
  let G : Icc (0 : ℝ) 1 → S.carrier := fun w => c' w
  have hG : IsClosedMap G := hc'.domRestrict.isClosedMap
  have hGe : Topology.IsEmbedding (U.restrictPreimage G) :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (Continuous.restrictPreimage (f := G) (s := U) hc'.domRestrict)
      (fun v w e => Subtype.ext (Subtype.ext
        (hinj' ((hm v v.1.2).1 v.2) ((hm w w.1.2).1 w.2) (congrArg Subtype.val e))))
      (hG.restrictPreimage U)).isEmbedding
  have hmem : ∀ t : Ioo (0 : ℝ) 1, ∃ w ∈ Ioo (0 : ℝ) 1, c' w = c t := fun t =>
    himg.le (mem_image_of_mem c t.2)
  choose f hf hfc using hmem
  let f' : Ioo (0 : ℝ) 1 → G ⁻¹' U := fun t =>
    ⟨⟨f t, Ioo_subset_Icc_self (hf t)⟩, (hm _ (Ioo_subset_Icc_self (hf t))).2 (hf t)⟩
  have hf'c : Continuous f' := hGe.continuous_iff.2
    (Continuous.subtype_mk (((hc.mono Ioo_subset_Icc_self).domRestrict).congr fun t => (hfc t).symm)
      fun t => (hm _ (Ioo_subset_Icc_self (hf t))).2 (hf t))
  have hfcont : Continuous f :=
    continuous_subtype_val.comp (continuous_subtype_val.comp hf'c)
  have hfinj : Function.Injective f := fun a b e =>
    Subtype.ext (hinj a.2 b.2 ((hfc a).symm.trans ((congrArg c' e).trans (hfc b))))
  have hfsurj : SurjOn (fun t => if h : t ∈ Ioo (0 : ℝ) 1 then f ⟨t, h⟩ else t) (Ioo 0 1)
      (Ioo 0 1) := fun w hw => by
    obtain ⟨t, ht, e⟩ := himg.ge (mem_image_of_mem c' hw)
    exact ⟨t, ht, by
      simp only [dif_pos ht]
      exact hinj' (hf _) hw ((hfc _).trans e)⟩
  have hfc' : ContinuousOn (fun t => if h : t ∈ Ioo (0 : ℝ) 1 then f ⟨t, h⟩ else t) (Ioo 0 1) :=
    continuousOn_iff_continuous_domRestrict.2 (hfcont.congr fun t =>
      show f t = dite _ _ _ by rw [dif_pos t.2])
  set g : ℝ → ℝ := fun t => if h : t ∈ Ioo (0 : ℝ) 1 then f ⟨t, h⟩ else t with hg
  have hgI : MapsTo g (Ioo 0 1) (Ioo 0 1) := fun t ht => by
    simp only [hg, dif_pos ht]; exact hf ⟨t, ht⟩
  have hgc : ∀ t ∈ Ioo (0 : ℝ) 1, c' (g t) = c t := fun t ht => by
    simp only [hg, dif_pos ht]; exact hfc ⟨t, ht⟩
  have hginj : InjOn g (Ioo 0 1) := fun a ha b hb e =>
    hinj ha hb ((hgc a ha).symm.trans ((congrArg c' e).trans (hgc b hb)))
  obtain ⟨v, hvc, hv01, hve⟩ := exists_extension_Icc hfc' hgI hfsurj hginj
  refine ⟨v, hvc, hv01, fun t ht => hve ht ▸ hgI ht, ?_⟩
  -- the ends follow by continuity
  have heq : EqOn (fun t => c' (v t)) c (Ioo 0 1) := fun t ht => by simp [hve ht, hgc t ht]
  exact fun t ht => heq.of_subset_closure (hc'.comp hvc hv01) hc Ioo_subset_Icc_self
    (closure_Ioo (zero_ne_one (α := ℝ))).ge ht

namespace CurveDiagram

variable {D D' : CurveDiagram S}

/-- **Diagrams without crossings with the same points differ by numbering and parameters.** -/
theorem IsCrossingless.exists_reparam (hD : D.IsCrossingless) (h : D.image = D'.image) :
    ∃ (e : Fin D.numCurves ≃ Fin D'.numCurves) (u : Fin D.numCurves → ℝ → ℝ), ∀ i,
      D'.isArc (e i) = D.isArc i ∧
      ContDiffOn ℝ ∞ (u i) (paramDomain (D.isArc i)) ∧
      MapsTo (u i) (paramDomain (D.isArc i)) (paramDomain (D.isArc i)) ∧
      MapsTo (u i) (innerDomain (D.isArc i)) (innerDomain (D.isArc i)) ∧
      (∀ t ∈ paramDomain (D.isArc i), D'.curve (e i) (u i t) = D.curve i t) ∧
      (∀ t ∈ paramDomain (D.isArc i), derivWithin (u i) (paramDomain (D.isArc i)) t ≠ 0) ∧
      (D.isArc i = false → ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ t, u i (t + 1) = u i t + d) := by
  obtain ⟨e, he⟩ := hD.exists_equiv h
  have hD' := (isCrossingless_iff_of_image_eq h).1 hD
  have hinner : ∀ i, D'.innerComponent (e i) = D.innerComponent i := fun i => by
    rw [innerComponent_eq, innerComponent_eq, (he i).1]
  suffices key : ∀ i, ∃ u : ℝ → ℝ,
      ContDiffOn ℝ ∞ u (paramDomain (D.isArc i)) ∧
      MapsTo u (paramDomain (D.isArc i)) (paramDomain (D.isArc i)) ∧
      MapsTo u (innerDomain (D.isArc i)) (innerDomain (D.isArc i)) ∧
      (∀ t ∈ paramDomain (D.isArc i), D'.curve (e i) (u t) = D.curve i t) ∧
      (∀ t ∈ paramDomain (D.isArc i), derivWithin u (paramDomain (D.isArc i)) t ≠ 0) ∧
      (D.isArc i = false → ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ t, u (t + 1) = u t + d) by
    choose u hu using key
    exact ⟨e, u, fun i => ⟨(he i).2, hu i⟩⟩
  intro i
  cases hi : D.isArc i
  · -- loops
    have hj : D'.isArc (e i) = false := (he i).2.trans hi
    have hP : ∀ {X : CurveDiagram S} {k}, X.isArc k = false → paramDomain (X.isArc k) = univ :=
      fun hk => by rw [hk]; rfl
    have hvel : ∀ {X : CurveDiagram S} {k}, X.isArc k = false → ∀ t,
        curveVelocity (𝓡∂ 2) (X.curve k) t ≠ 0 := fun {X k} hk t => by
      have := X.isTransverse.2.2.1 k t (hP hk ▸ trivial)
      rw [curveVelocityWithin, hP hk, mfderivWithin_univ] at this
      exact this
    have hsm : ∀ {X : CurveDiagram S} {k}, X.isArc k = false →
        ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (X.curve k) := fun {X k} hk =>
      contMDiffOn_univ.1 (hP hk ▸ X.isTransverse.contMDiffOn k)
    have hinj : ∀ {X : CurveDiagram S} {k}, X.IsCrossingless → X.isArc k = false → ∀ s t,
        X.curve k s = X.curve k t → ∃ m : ℤ, t = s + m := fun {X k} hX hk s t e =>
      (hX k k s (by rw [hk]; trivial) t (by rw [hk]; trivial) e).2
    have hrange : range (D.curve i) = range (D'.curve (e i)) := by
      have := (he i).1.symm
      rwa [CurveDiagram.component, CurveDiagram.component, hP hi, hP hj, image_univ,
        image_univ] at this
    obtain ⟨u, d, hu, husm, hd, hshift⟩ := exists_reparam_of_range_subset (hsm hi) (hsm hj)
      (D.isTransverse.periodic hi) (D'.isTransverse.periodic hj) (hvel hi) (hvel hj)
      (hinj hD hi) (hinj hD' hj) hrange.le
    refine ⟨u, husm.contDiffOn, fun _ _ => trivial, fun _ _ => trivial, fun t _ => hu t,
      fun t _ => ?_, fun _ => ⟨d, hd.imp And.left And.left, hshift⟩⟩
    rw [show paramDomain false = univ from rfl, derivWithin_univ]
    rcases hd with ⟨-, hd⟩ | ⟨-, hd⟩
    · exact (hd t).ne'
    · exact (hd t).ne
  · -- arcs
    have hj : D'.isArc (e i) = true := (he i).2.trans hi
    have hinj : ∀ {X : CurveDiagram S} {k}, X.IsCrossingless → X.isArc k = true →
        InjOn (X.curve k) (Ioo 0 1) := fun {X k} hX hk s hs t ht e => by
      obtain ⟨-, m, hm⟩ := hX k k s (by rw [hk]; exact hs) t (by rw [hk]; exact ht) e
      have h1 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
      have h2 : (((-1 : ℤ)) : ℝ) < m := by push_cast; linarith [hs.2, ht.1]
      rw [Int.cast_lt] at h1 h2
      obtain rfl : m = 0 := by omega
      simpa using hm.symm
    have himg : D.curve i '' Ioo 0 1 = D'.curve (e i) '' Ioo 0 1 := by
      have := (hinner i).symm
      rw [CurveDiagram.innerComponent, CurveDiagram.innerComponent, hi, hj] at this
      exact this
    obtain ⟨u, huc, hu, huI, hue⟩ := exists_continuous_reparam (D.isRegularPath i).continuousOn
      (D'.isRegularPath (e i)).continuousOn (hinj hD hi) (hinj hD' hj) (fun t ht => by
        have hP : t ∈ paramDomain (D'.isArc (e i)) := by rw [hj]; exact ht
        refine ⟨fun hm => ?_, fun h => D'.isTransverse.notMem_marked (i := e i)
          (by rw [hj]; exact h)⟩
        rcases mem_innerDomain_or_eq_endParam hP with h | h
        · rwa [hj] at h
        · exact absurd ((D'.isTransverse.mem_marked_iff hP).2 h) hm) himg
    obtain ⟨husm, hud⟩ := (D.isRegularPath i).contDiffOn_reparam (D'.isRegularPath (e i)) huc hu hue
    exact ⟨u, husm, hu, huI, hue, hud, fun h => absurd h (by simp)⟩

end CurveDiagram

end Canon.MarkedSurface

end
