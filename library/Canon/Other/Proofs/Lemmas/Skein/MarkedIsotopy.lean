import Canon.Other.Proofs.Lemmas.Skein.MarkedDiagram
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Connected.Clopen

/-!
# Crossings in smooth families of diagrams

In a smooth family of transverse multicurves whether two given curves cross is independent of the
time: crossings persist by the implicit function theorem, and they cannot run into a marked point
because the directions there stay different. So whether a diagram without its marked points is
connected does not change under isotopy of diagrams or homotopy of links.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

lemma uniqueDiffOn_paramDomain (c : Bool) : UniqueDiffOn ℝ (paramDomain c) := by
  cases c
  · exact uniqueDiffOn_univ
  · exact uniqueDiffOn_Icc one_pos

lemma convex_paramDomain (c : Bool) : Convex ℝ (paramDomain c) := by
  cases c
  · exact convex_univ
  · exact convex_Icc 0 1

lemma isOpen_innerDomain (c : Bool) : IsOpen (innerDomain c) := by
  cases c
  · exact isOpen_univ
  · exact isOpen_Ioo

lemma isPreconnected_innerDomain (c : Bool) : IsPreconnected (innerDomain c) := by
  cases c
  · exact isPreconnected_univ
  · exact isPreconnected_Ioo

/-- The velocity read in the preferred chart at the point. -/
lemma curveVelocityWithin_eq {c : ℝ → S.carrier} {a : Bool} {t : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (ht : t ∈ paramDomain a) (hc : ContinuousWithinAt c (paramDomain a) t)
    (h : HasDerivWithinAt (extChartAt (𝓡∂ 2) (c t) ∘ c) v (paramDomain a) t) :
    curveVelocityWithin S a c t = v := by
  have hm : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain a) t
      (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    refine ⟨hc, ?_⟩
    have h' := h.hasFDerivWithinAt
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] at h' ⊢
    exact h'
  rw [curveVelocityWithin, hm.mfderivWithin (uniqueDiffOn_paramDomain a t ht).uniqueMDiffWithinAt]
  exact one_smul ℝ v

variable {n : ℕ} {isArc : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}

/-- A smooth family in the preferred chart at one of its points. -/
lemma exists_chart_family
    (hΦ : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Φ i p.1 p.2)
      (univ ×ˢ paramDomain (isArc i)))
    {i : Fin n} {s₀ t : ℝ} (ht : t ∈ paramDomain (isArc i)) :
    ∃ L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ => extChartAt (𝓡∂ 2) (Φ i s₀ t) (Φ i p.1 p.2))
        (univ ×ˢ paramDomain (isArc i)) (s₀, t) ∧
      HasFDerivWithinAt (fun p : ℝ × ℝ => extChartAt (𝓡∂ 2) (Φ i s₀ t) (Φ i p.1 p.2)) L
        (univ ×ˢ paramDomain (isArc i)) (s₀, t) ∧
      curveVelocityWithin S (isArc i) (Φ i s₀) t = L (0, 1) := by
  have hm := ((hΦ i) (s₀, t) ⟨trivial, ht⟩)
  obtain ⟨hcont, hsm⟩ := contMDiffWithinAt_iff_target.1 hm
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hsm
  have hcd := hsm.contDiffWithinAt
  have hd := (hcd.differentiableWithinAt (by simp)).hasFDerivWithinAt
  refine ⟨_, hcd, hd, curveVelocityWithin_eq ht ?_ ?_⟩
  · exact hcont.comp (x := t) (f := fun u => (s₀, u)) (by fun_prop) fun u hu => ⟨trivial, hu⟩
  · exact hd.comp_hasDerivWithinAt t (((hasDerivWithinAt_const t _ s₀).prodMk
      (hasDerivWithinAt_id t _))) fun u hu => ⟨trivial, hu⟩

/-- The curves `i` and `j` cross at the time `s`. -/
def Meets (S : MarkedSurface) (isArc : Fin n → Bool) (Φ : Fin n → ℝ → ℝ → S.carrier)
    (s : ℝ) (i j : Fin n) : Prop :=
  (Φ i s '' innerDomain (isArc i) ∩ Φ j s '' innerDomain (isArc j)).Nonempty

variable (hΦ : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ => Φ i p.1 p.2) (univ ×ˢ paramDomain (isArc i)))
  (hT : ∀ s, IsTransverseMulticurve S isArc fun i => Φ i s)

include hΦ hT

/-- A transverse crossing moves smoothly with the time, and near its two parameters there is no
other. -/
lemma exists_crossing_param {i j : Fin n} {s₀ t u : ℝ} (ht : t ∈ innerDomain (isArc i))
    (hu : u ∈ innerDomain (isArc j)) (he : Φ j s₀ u = Φ i s₀ t)
    (hne : ¬(i = j ∧ ∃ k : ℤ, u = t + k)) :
    ∃ τ : ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ τ s₀ ∧ τ s₀ = (t, u) ∧
      (∀ᶠ s in 𝓝 s₀, (τ s).1 ∈ innerDomain (isArc i) ∧ (τ s).2 ∈ innerDomain (isArc j) ∧
        Φ j s (τ s).2 = Φ i s (τ s).1) ∧
      ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (s₀, t, u),
        Φ j q.1 q.2.2 = Φ i q.1 q.2.1 → q.2 = τ q.1 := by
  have hni : univ ×ˢ paramDomain (isArc i) ∈ 𝓝 (s₀, t) :=
    mem_of_superset ((isOpen_univ.prod (isOpen_innerDomain _)).mem_nhds ⟨trivial, ht⟩)
      (prod_mono subset_rfl (innerDomain_subset _))
  have hnj : univ ×ˢ paramDomain (isArc j) ∈ 𝓝 (s₀, u) :=
    mem_of_superset ((isOpen_univ.prod (isOpen_innerDomain _)).mem_nhds ⟨trivial, hu⟩)
      (prod_mono subset_rfl (innerDomain_subset _))
  obtain ⟨Li, hci, hdi, hvi⟩ := exists_chart_family hΦ (s₀ := s₀) (innerDomain_subset _ ht)
  obtain ⟨Lj, hcj, hdj, hvj⟩ := exists_chart_family hΦ (s₀ := s₀) (innerDomain_subset _ hu)
  rw [he] at hcj hdj
  set e := extChartAt (𝓡∂ 2) (Φ i s₀ t) with hedef
  have hsi := (hci.contDiffAt hni).hasStrictFDerivAt' (hdi.hasFDerivAt hni) (by simp)
  have hsj := (hcj.contDiffAt hnj).hasStrictFDerivAt' (hdj.hasFDerivAt hnj) (by simp)
  let π₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let π₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let G : ℝ × ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 2) := fun q =>
    (q.1, e (Φ i q.1 q.2.1) - e (Φ j q.1 q.2.2))
  let G' : ℝ × ℝ × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (Li.comp π₁ - Lj.comp π₂)
  have hG : HasStrictFDerivAt G G' (s₀, t, u) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasStrictFDerivAt.prodMk
      ((hsi.comp (s₀, t, u) π₁.hasStrictFDerivAt).sub
        (hsj.comp (s₀, t, u) π₂.hasStrictFDerivAt))
  have hli := (hT s₀).2.2.2.2.2.1 i j t ht u hu he.symm hne
  rw [hvi, hvj] at hli
  have hsurj : G'.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ⟨a, w⟩ => ?_
    have hspan := hli.span_eq_top_of_card_eq_finrank (by simp)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (hspan ▸ Submodule.mem_top : w - (Li (a, 0) - Lj (a, 0)) ∈
        Submodule.span ℝ (range ![Li (0, 1), Lj (0, 1)]))
    refine ⟨(a, c 0, -c 1), Prod.ext rfl ?_⟩
    show Li (a, c 0) - Lj (a, -c 1) = w
    have e1 : ∀ (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (b : ℝ),
        L (a, b) = L (a, 0) + b • L (0, 1) := fun L b => by
      rw [← map_smul, ← map_add]; simp
    rw [e1 Li, e1 Lj, neg_smul]
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    rw [← sub_add_cancel w (Li (a, 0) - Lj (a, 0)), ← hc]
    abel
  have hsrc := extChartAt_source_mem_nhds (I := 𝓡∂ 2) (Φ i s₀ t)
  have hN : {q : ℝ × ℝ × ℝ | q.2.1 ∈ innerDomain (isArc i) ∧ q.2.2 ∈ innerDomain (isArc j) ∧
      Φ i q.1 q.2.1 ∈ e.source ∧ Φ j q.1 q.2.2 ∈ e.source} ∈ 𝓝 (s₀, t, u) := by
    have h1 : Tendsto (fun q : ℝ × ℝ × ℝ => Φ i q.1 q.2.1) (𝓝 (s₀, t, u)) (𝓝 (Φ i s₀ t)) :=
      ((hΦ i).continuousOn.continuousAt hni).tendsto.comp (π₁.continuous.tendsto' _ _ rfl)
    have h2 : Tendsto (fun q : ℝ × ℝ × ℝ => Φ j q.1 q.2.2) (𝓝 (s₀, t, u)) (𝓝 (Φ i s₀ t)) := by
      rw [← he]
      exact ((hΦ j).continuousOn.continuousAt hnj).tendsto.comp (π₂.continuous.tendsto' _ _ rfl)
    filter_upwards [continuousAt_snd.fst.preimage_mem_nhds ((isOpen_innerDomain _).mem_nhds ht),
      continuousAt_snd.snd.preimage_mem_nhds ((isOpen_innerDomain _).mem_nhds hu), h1 hsrc,
      h2 hsrc] with q a b c d using ⟨a, b, c, d⟩
  have hcd : ContDiffAt ℝ ∞ G (s₀, t, u) :=
    contDiffAt_fst.prodMk (((hci.contDiffAt hni).comp (s₀, t, u) π₁.contDiff.contDiffAt).sub
      ((hcj.contDiffAt hnj).comp (s₀, t, u) π₂.contDiff.contDiffAt))
  have hbij : Function.Bijective (G' : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 2)) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2
      (LinearMap.range_eq_top.1 hsurj), LinearMap.range_eq_top.1 hsurj⟩
  let ε := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  have hε : HasFDerivAt G (ε : ℝ × ℝ × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2)) (s₀, t, u) :=
    hG.hasFDerivAt
  have hG0 : G (s₀, t, u) = (s₀, 0) := by simp [G, he]
  let T := hcd.toOpenPartialHomeomorph G hε (by simp)
  have hT0 : (s₀, t, u) ∈ T.source := hcd.mem_toOpenPartialHomeomorph_source hε (by simp)
  have hTG : ∀ q, T q = G q := fun q => rfl
  have hTt : (s₀, (0 : EuclideanSpace ℝ (Fin 2))) ∈ T.target := hG0 ▸ T.map_source hT0
  have hinv0 : T.symm (s₀, 0) = (s₀, t, u) := hG0 ▸ T.left_inv hT0
  have hinvs : ContDiffAt ℝ ∞ T.symm (s₀, (0 : EuclideanSpace ℝ (Fin 2))) :=
    hG0 ▸ hcd.to_localInverse hε (by simp)
  have hline : ContinuousAt (fun s : ℝ => (s, (0 : EuclideanSpace ℝ (Fin 2)))) s₀ := by fun_prop
  refine ⟨fun s => (T.symm (s, 0)).2,
    (hinvs.comp s₀ (contDiffAt_id.prodMk contDiffAt_const)).snd, by simp [hinv0], ?_, ?_⟩
  · filter_upwards [hline.eventually_mem (T.open_target.mem_nhds hTt),
      ((T.continuousAt_symm hTt).comp_of_eq hline rfl).preimage_mem_nhds
        (show _ ∈ 𝓝 (T.symm (s₀, 0)) by rw [hinv0]; exact hN)] with s hs hq
    obtain ⟨h1, h0⟩ := Prod.ext_iff.1 ((hTG _).symm.trans (T.right_inv hs))
    obtain ⟨a, b, c, d⟩ := hq
    have he' := (e.injOn c d (sub_eq_zero.1 h0)).symm
    simp only [Function.comp_apply] at he' a b
    rw [show (T.symm (s, 0)).1 = s from h1] at he'
    exact ⟨a, b, he'⟩
  · filter_upwards [T.open_source.mem_nhds hT0] with q hq he'
    have : T q = (q.1, 0) := Prod.ext rfl (sub_eq_zero.2 (congrArg e he'.symm))
    show q.2 = (T.symm (q.1, 0)).2
    rw [← this, T.left_inv hq]

/-- A transverse crossing persists near its two parameters. -/
lemma eventually_exists_crossing {i j : Fin n} {s₀ t u : ℝ} (ht : t ∈ innerDomain (isArc i))
    (hu : u ∈ innerDomain (isArc j)) (he : Φ j s₀ u = Φ i s₀ t)
    (hne : ¬(i = j ∧ ∃ k : ℤ, u = t + k)) {W : Set (ℝ × ℝ)} (hW : W ∈ 𝓝 (t, u)) :
    ∀ᶠ s in 𝓝 s₀, ∃ t' ∈ innerDomain (isArc i), ∃ u' ∈ innerDomain (isArc j),
      (t', u') ∈ W ∧ Φ j s u' = Φ i s t' := by
  obtain ⟨τ, hτ, h0, hcross, -⟩ := exists_crossing_param hΦ hT ht hu he hne
  filter_upwards [hcross, hτ.continuousAt.preimage_mem_nhds (h0 ▸ hW)] with s ⟨a, b, c⟩ hw
  exact ⟨_, a, _, b, hw, c⟩

/-- A crossing persists. -/
lemma eventually_meets {i j : Fin n} (hij : i ≠ j) {s₀ : ℝ} (h : Meets S isArc Φ s₀ i j) :
    ∀ᶠ s in 𝓝 s₀, Meets S isArc Φ s i j := by
  obtain ⟨x, ⟨t, ht, rfl⟩, u, hu, he⟩ := h
  filter_upwards [eventually_exists_crossing hΦ hT ht hu he (fun e => hij e.1) univ_mem]
    with s ⟨t', ht', u', hu', _, he'⟩ using ⟨_, mem_image_of_mem _ ht', u', hu', he'⟩

/-- The ends of the arcs stand still. -/
lemma family_end_eq {i : Fin n} (hi : isArc i = true) (b : Bool) (s s' : ℝ) :
    Φ i s (endParam b) = Φ i s' (endParam b) := by
  have hb := endParam_mem_paramDomain b
  rw [← hi] at hb
  have hc : Continuous fun s => Φ i s (endParam b) :=
    continuousOn_univ.1 ((hΦ i).continuousOn.comp (s := univ)
      (Continuous.prodMk_left (endParam b)).continuousOn fun _ _ => ⟨trivial, hb⟩)
  have hm : ∀ s, Φ i s (endParam b) ∈ (S.marked : Set S.carrier) :=
    fun s => (hT s).end_mem_marked hi b
  have hg : Continuous fun s => (⟨_, hm s⟩ : (S.marked : Set S.carrier)) := hc.subtype_mk _
  exact congrArg Subtype.val (PreconnectedSpace.constant inferInstance hg : _ = (⟨_, hm s'⟩ :
    (S.marked : Set S.carrier)))

/-- Near an end the chart of a family is its linear part in the parameter of the curve. -/
lemma eventually_linear_at_end {i : Fin n} (hi : isArc i = true) (b : Bool) (s₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[univ ×ˢ paramDomain (isArc i)] (s₀, endParam b),
      Φ i p.1 p.2 ∈ (extChartAt (𝓡∂ 2) (Φ i s₀ (endParam b))).source ∧
      ‖extChartAt (𝓡∂ 2) (Φ i s₀ (endParam b)) (Φ i p.1 p.2) -
          extChartAt (𝓡∂ 2) (Φ i s₀ (endParam b)) (Φ i s₀ (endParam b)) -
          |p.2 - endParam b| • endVelocity S (Φ i s₀) b‖ ≤ ε * |p.2 - endParam b| := by
  have hb : endParam b ∈ paramDomain (isArc i) := by rw [hi]; exact endParam_mem_paramDomain b
  obtain ⟨L, hcd, hd, hv⟩ := exists_chart_family hΦ (s₀ := s₀) hb
  set e := extChartAt (𝓡∂ 2) (Φ i s₀ (endParam b))
  set D := (univ : Set ℝ) ×ˢ paramDomain (isArc i) with hD
  set F := fun p : ℝ × ℝ => e (Φ i p.1 p.2)
  have hDu : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod (uniqueDiffOn_paramDomain _)
  obtain ⟨U, hU, hxU, hcU⟩ := hcd.contDiffOn' (m := 1) (by simp) (by simp)
  rw [insert_eq_of_mem (show (s₀, endParam b) ∈ D from ⟨trivial, hb⟩)] at hcU
  have hcont := hcU.continuousOn_fderivWithin (hDu.inter hU) le_rfl
  have hL : fderivWithin ℝ F (D ∩ U) (s₀, endParam b) = L := by
    rw [fderivWithin_inter (hU.mem_nhds hxU)]
    exact hd.fderivWithin (hDu _ ⟨trivial, hb⟩)
  have hnear : ∀ᶠ p in 𝓝[D ∩ U] (s₀, endParam b), ‖fderivWithin ℝ F (D ∩ U) p - L‖ ≤ ε := by
    filter_upwards [(hcont _ ⟨⟨trivial, hb⟩, hxU⟩).preimage_mem_nhdsWithin
      (closedBall_mem_nhds _ hε)] with p hp
    simpa [hL, dist_eq_norm] using hp
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  obtain ⟨δ', hδ', hballU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hxU)
  set B := ball (s₀, endParam b) (min δ δ') ∩ D
  have hBU : B ⊆ D ∩ U := fun p hp => ⟨hp.2, hballU (ball_subset_ball (min_le_right _ _) hp.1)⟩
  have hBconv : Convex ℝ B := (convex_ball _ _).inter (convex_univ.prod (convex_paramDomain _))
  have hsrc : ∀ᶠ p in 𝓝[D] (s₀, endParam b), Φ i p.1 p.2 ∈ e.source :=
    ((hΦ i).continuousOn _ ⟨trivial, hb⟩).preimage_mem_nhdsWithin (extChartAt_source_mem_nhds _)
  filter_upwards [hsrc, inter_mem_nhdsWithin D (ball_mem_nhds _ (lt_min hδ hδ'))] with p hp hpB
  refine ⟨hp, ?_⟩
  have hpB' : p ∈ B := ⟨hpB.2, hpB.1⟩
  have hp0 : (p.1, endParam b) ∈ B := by
    refine ⟨?_, trivial, hb⟩
    have := hpB.2
    rw [mem_ball, Prod.dist_eq] at this ⊢
    exact max_lt (lt_of_le_of_lt (le_max_left _ _) this) (by simp [lt_min hδ hδ'])
  have key := hBconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := F)
    (f' := fderivWithin ℝ F (D ∩ U)) (φ := L) (C := ε)
    (fun q hq => (((hcU.differentiableOn (by simp)) q (hBU hq)).hasFDerivWithinAt).mono hBU)
    (fun q hq => hball ⟨ball_subset_ball (min_le_left _ _) hq.1, hBU hq⟩) hp0 hpB'
  have he0 : F (p.1, endParam b) = e (Φ i s₀ (endParam b)) :=
    congrArg e (family_end_eq hΦ hT hi b p.1 s₀)
  rw [he0] at key
  have hτ : p - (p.1, endParam b) = ((0 : ℝ), p.2 - endParam b) := by ext <;> simp
  rw [hτ, show ‖((0 : ℝ), p.2 - endParam b)‖ = |p.2 - endParam b| by simp [Prod.norm_def],
    show ((0 : ℝ), p.2 - endParam b) = (p.2 - endParam b) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul,
    ← hv] at key
  have hp2 : p.2 ∈ paramDomain true := by rw [← hi]; exact hpB.1.2
  have hend : |p.2 - endParam b| • endVelocity S (Φ i s₀) b =
      (p.2 - endParam b) • curveVelocityWithin S (isArc i) (Φ i s₀) (endParam b) := by
    rw [endVelocity.eq_1, hi, smul_smul]
    congr 1
    cases b
    · rw [abs_of_nonneg (show 0 ≤ p.2 - endParam false by simpa [endParam] using hp2.1)]
      simp
    · rw [abs_of_nonpos (show p.2 - endParam true ≤ 0 by simpa [endParam] using hp2.2)]
      simp
  rw [hend]
  exact key

/-- Crossings do not run into a marked point. -/
lemma eventually_not_meets_at_end {i j : Fin n} (hi : isArc i = true)
    (hj : isArc j = true) {a b : Bool} (hne' : ¬(i = j ∧ a = b)) {s₀ : ℝ}
    (he : Φ i s₀ (endParam a) = Φ j s₀ (endParam b)) :
    ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝[{q | q.2.1 ∈ innerDomain true ∧ q.2.2 ∈ innerDomain true}]
        (s₀, endParam a, endParam b), Φ i q.1 q.2.1 ≠ Φ j q.1 q.2.2 := by
  set v := endVelocity S (Φ i s₀) a with hvdef
  set w := endVelocity S (Φ j s₀) b with hwdef
  have hne : ∀ c : Bool, ∀ k, isArc k = true → endVelocity S (Φ k s₀) c ≠ 0 := fun c k hk h => by
    refine (hT s₀).2.2.1 k (endParam c) (by rw [hk]; exact endParam_mem_paramDomain c) ?_
    rw [hk]
    cases c <;> simpa [endVelocity] using h
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, r • v - (1 - r) • w ≠ 0 := by
    intro r hr h
    rcases eq_or_lt_of_le hr.1 with rfl | h0
    · simp at h; exact hne b j hj h
    rcases eq_or_lt_of_le hr.2 with rfl | h1
    · simp at h; exact hne a i hi h
    refine (hT s₀).2.2.2.2.2.2.2 i j hi hj a b he hne' ((1 - r) / r)
      (div_pos (sub_pos.2 h1) h0) ?_
    show v = ((1 - r) / r) • w
    rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 h, inv_smul_smul₀ h0.ne']
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (f := fun r : ℝ => ‖r • v - (1 - r) • w‖) (by fun_prop)
  set m := ‖r₀ • v - (1 - r₀) • w‖
  have hm : 0 < m := norm_pos_iff.2 (hpos r₀ hr₀)
  have hA : Tendsto (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))
      (𝓝[{q | q.2.1 ∈ innerDomain true ∧ q.2.2 ∈ innerDomain true}] (s₀, endParam a, endParam b))
      (𝓝[univ ×ˢ paramDomain (isArc i)] (s₀, endParam a)) :=
    ((continuous_fst.prodMk continuous_snd.fst).continuousWithinAt).tendsto_nhdsWithin
      fun q hq => ⟨trivial, by rw [hi]; exact innerDomain_subset _ hq.1⟩
  have hB : Tendsto (fun q : ℝ × ℝ × ℝ => (q.1, q.2.2))
      (𝓝[{q | q.2.1 ∈ innerDomain true ∧ q.2.2 ∈ innerDomain true}] (s₀, endParam a, endParam b))
      (𝓝[univ ×ˢ paramDomain (isArc j)] (s₀, endParam b)) :=
    ((continuous_fst.prodMk continuous_snd.snd).continuousWithinAt).tendsto_nhdsWithin
      fun q hq => ⟨trivial, by rw [hj]; exact innerDomain_subset _ hq.2⟩
  filter_upwards [hA (eventually_linear_at_end hΦ hT hi a s₀ (half_pos hm)),
    hB (eventually_linear_at_end hΦ hT hj b s₀ (half_pos hm)), self_mem_nhdsWithin]
    with q hq hq' hmem heq
  obtain ⟨-, hq⟩ := hq
  obtain ⟨-, hq'⟩ := hq'
  simp only at hq hq'
  rw [← he, ← heq] at hq'
  set τ := |q.2.1 - endParam a| with hτ
  set σ := |q.2.2 - endParam b| with hσ
  have hτ0 : 0 < τ := abs_pos.2 (sub_ne_zero.2 fun h => by
    have h1 : q.2.1 ∈ Ioo (0 : ℝ) 1 := hmem.1
    rw [h] at h1
    cases a <;> simp [endParam] at h1)
  have hσ0 : 0 ≤ σ := abs_nonneg _
  have hsum : 0 < τ + σ := by linarith
  have h1 : ‖τ • v - σ • w‖ ≤ m / 2 * (τ + σ) := by
    have := norm_sub_le_norm_sub_add_norm_sub (τ • v)
      (extChartAt (𝓡∂ 2) (Φ i s₀ (endParam a)) (Φ i q.1 q.2.1) -
        extChartAt (𝓡∂ 2) (Φ i s₀ (endParam a)) (Φ i s₀ (endParam a))) (σ • w)
    rw [norm_sub_rev] at hq
    linarith
  have h2 := hmin (show τ / (τ + σ) ∈ Icc (0 : ℝ) 1 from
    ⟨by positivity, (div_le_one hsum).2 (by linarith)⟩)
  have h3 : τ • v - σ • w = (τ + σ) • ((τ / (τ + σ)) • v - (1 - τ / (τ + σ)) • w) := by
    rw [smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hsum.ne', mul_sub,
      mul_div_cancel₀ _ hsum.ne', mul_one, add_sub_cancel_left]
  rw [h3, norm_smul, Real.norm_of_nonneg hsum.le] at h1
  have h4 : m ≤ ‖(τ / (τ + σ)) • v - (1 - τ / (τ + σ)) • w‖ := h2
  nlinarith

/-- The times at which one curve crosses another at no greater height form a closed set. -/
lemma isClosed_meets_le {i j : Fin n} (hij : i ≠ j) {h : Fin n → ℝ → ℝ → ℝ}
    (hh : ∀ k, ContinuousOn (fun p : ℝ × ℝ => h k p.1 p.2) (univ ×ˢ paramDomain (isArc k)))
    (hp : ∀ s k, isArc k = false → Function.Periodic (h k s) 1) :
    IsClosed {s | ∃ t ∈ innerDomain (isArc i), ∃ u ∈ innerDomain (isArc j),
      Φ i s t = Φ j s u ∧ h i s t ≤ h j s u} := by
  refine IsSeqClosed.isClosed fun σ s₀ hσ hlim => ?_
  have hred : ∀ (k : Fin n) (s : ℝ), ∀ t ∈ innerDomain (isArc k), ∃ t' ∈ Icc (0 : ℝ) 1,
      t' ∈ innerDomain (isArc k) ∧ Φ k s t' = Φ k s t ∧ h k s t' = h k s t := by
    intro k s t ht
    cases hk : isArc k
    · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, trivial, ?_, ?_⟩ <;>
        rw [← Int.self_sub_floor]
      · simpa using ((hT s).periodic hk).int_mul ⌊t⌋ |>.sub_eq t
      · simpa using (hp s k hk).int_mul ⌊t⌋ |>.sub_eq t
    · rw [hk] at ht
      exact ⟨t, Ioo_subset_Icc_self ht, ht, rfl, rfl⟩
  have hex : ∀ k, ∃ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, q.1 ∈ innerDomain (isArc i) ∧
      q.2 ∈ innerDomain (isArc j) ∧ Φ i (σ k) q.1 = Φ j (σ k) q.2 ∧
        h i (σ k) q.1 ≤ h j (σ k) q.2 := fun k => by
    obtain ⟨t, ht, u, hu, hx, hle⟩ := hσ k
    obtain ⟨t', ht1, ht2, ht3, ht4⟩ := hred i (σ k) t ht
    obtain ⟨u', hu1, hu2, hu3, hu4⟩ := hred j (σ k) u hu
    exact ⟨(t', u'), ⟨ht1, hu1⟩, ht2, hu2, by rw [ht3, hu3, hx], by rw [ht4, hu4]; exact hle⟩
  choose q hq hqi hqj heq hle using hex
  obtain ⟨⟨t, u⟩, ⟨ht, hu⟩, φ, hφ, hl⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hq
  have hdom : ∀ (k : Fin n) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → x ∈ paramDomain (isArc k) :=
    fun k x hx => by
      cases isArc k
      · trivial
      · exact hx
  have hs := hlim.comp hφ.tendsto_atTop
  have hmi : (s₀, t) ∈ (univ : Set ℝ) ×ˢ paramDomain (isArc i) := ⟨trivial, hdom i t ht⟩
  have hmj : (s₀, u) ∈ (univ : Set ℝ) ×ˢ paramDomain (isArc j) := ⟨trivial, hdom j u hu⟩
  have hti' : Tendsto (fun k => (σ (φ k), (q (φ k)).1)) atTop
      (𝓝[univ ×ˢ paramDomain (isArc i)] (s₀, t)) :=
    tendsto_nhdsWithin_iff.2 ⟨hs.prodMk_nhds hl.fst_nhds,
      .of_forall fun k => ⟨trivial, hdom i _ (hq _).1⟩⟩
  have htj' : Tendsto (fun k => (σ (φ k), (q (φ k)).2)) atTop
      (𝓝[univ ×ˢ paramDomain (isArc j)] (s₀, u)) :=
    tendsto_nhdsWithin_iff.2 ⟨hs.prodMk_nhds hl.snd_nhds,
      .of_forall fun k => ⟨trivial, hdom j _ (hq _).2⟩⟩
  have hli := ((hΦ i).continuousOn _ hmi).tendsto.comp hti'
  have hlj := ((hΦ j).continuousOn _ hmj).tendsto.comp htj'
  have hlim' : h i s₀ t ≤ h j s₀ u :=
    le_of_tendsto_of_tendsto' ((hh i _ hmi).tendsto.comp hti') ((hh j _ hmj).tendsto.comp htj')
      fun k => hle (φ k)
  have he : Φ i s₀ t = Φ j s₀ u :=
    tendsto_nhds_unique (hli.congr fun k => heq (φ k)) hlj
  rcases mem_innerDomain_or_eq_endParam (hdom i t ht) with hti | ⟨hia, a, rfl⟩
  · rcases mem_innerDomain_or_eq_endParam (hdom j u hu) with huj | ⟨hja, b, rfl⟩
    · exact ⟨t, hti, u, huj, he, hlim'⟩
    · exact absurd (he ▸ (hT s₀).end_mem_marked hja b) ((hT s₀).notMem_marked hti)
  · obtain ⟨hja, b, rfl⟩ := ((hT s₀).mem_marked_iff (i := j) (hdom j u hu)).1
      (he ▸ (hT s₀).end_mem_marked hia a)
    have h3 : Tendsto (fun k => (σ (φ k), (q (φ k)).1, (q (φ k)).2)) atTop
        (𝓝[{q | q.2.1 ∈ innerDomain true ∧ q.2.2 ∈ innerDomain true}]
          (s₀, endParam a, endParam b)) :=
      tendsto_nhdsWithin_iff.2 ⟨hs.prodMk_nhds hl,
        .of_forall fun k => ⟨hia ▸ hqi (φ k), hja ▸ hqj (φ k)⟩⟩
    obtain ⟨k, hk⟩ := (h3.eventually
      (eventually_not_meets_at_end hΦ hT hia hja (fun e => hij e.1) he)).exists
    exact absurd (heq (φ k)) hk

/-- The times at which two curves cross form a closed set. -/
lemma isClosed_meets {i j : Fin n} (hij : i ≠ j) : IsClosed {s | Meets S isArc Φ s i j} := by
  convert isClosed_meets_le hΦ hT hij (h := fun _ _ _ => 0) (fun _ => continuousOn_const)
    (fun _ _ _ _ => rfl) using 2
  ext s
  exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, u, hu, e⟩ => ⟨t, ht, u, hu, e.symm, le_rfl⟩,
    fun ⟨t, ht, u, hu, e, _⟩ => ⟨_, mem_image_of_mem _ ht, u, hu, e.symm⟩⟩

/-- Whether two curves cross does not depend on the time. -/
lemma meets_iff {i j : Fin n} (hij : i ≠ j) (s s' : ℝ) :
    Meets S isArc Φ s i j ↔ Meets S isArc Φ s' i j := by
  rcases isClopen_iff.1 (⟨isClosed_meets hΦ hT hij,
    isOpen_iff_mem_nhds.2 fun s hs => eventually_meets hΦ hT hij hs⟩ :
      IsClopen {s | Meets S isArc Φ s i j}) with h | h
  · exact iff_of_false (eq_empty_iff_forall_notMem.1 h s) (eq_empty_iff_forall_notMem.1 h s')
  · exact iff_of_true (eq_univ_iff_forall.1 h s) (eq_univ_iff_forall.1 h s')

omit hΦ in
/-- The interiors of the curves are connected exactly when the crossings connect the curves. -/
lemma isPreconnected_iUnion_inner_iff (hc : ∀ i, ∀ s, ContinuousOn (Φ i s) (paramDomain (isArc i)))
    (s : ℝ) : IsPreconnected (⋃ i, Φ i s '' innerDomain (isArc i)) ↔
      ∀ i j, Relation.ReflTransGen (fun i j => i ≠ j ∧ Meets S isArc Φ s i j) i j := by
  constructor
  · intro h i₀ j₀
    by_contra hne
    let R := Relation.ReflTransGen (fun i j => i ≠ j ∧ Meets S isArc Φ s i j) i₀
    have hcomp : ∀ k, IsCompact (Φ k s '' paramDomain (isArc k)) := fun k => by
      cases hk : isArc k
      · rw [show Φ k s '' paramDomain false = Φ k s '' Icc (0 : ℝ) (0 + 1) from
          (image_univ.trans (((hT s).periodic hk).image_Icc one_pos 0).symm)]
        exact isCompact_Icc.image_of_continuousOn
          ((hk ▸ hc k s : ContinuousOn _ (paramDomain false)).mono (subset_univ _))
      · have h1 := hc k s
        rw [hk] at h1
        exact isCompact_Icc.image_of_continuousOn h1
    have hclosed : ∀ A : Set (Fin n), IsClosed (⋃ k ∈ A, Φ k s '' paramDomain (isArc k)) :=
      fun A => (A.toFinite.isCompact_biUnion fun k _ => hcomp k).isClosed
    have hinner : ∀ k, ((Φ k s) '' innerDomain (isArc k)).Nonempty := fun k => by
      refine Set.Nonempty.image _ ⟨1 / 2, ?_⟩
      cases isArc k
      · trivial
      · exact ⟨by norm_num, by norm_num⟩
    obtain ⟨x, hxU, hxA, hxB⟩ := isPreconnected_closed_iff.1 h _ _ (hclosed {k | R k})
      (hclosed {k | ¬R k}) (fun x hx => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hx
        by_cases hR : R k
        · exact .inl (mem_biUnion hR (image_mono (innerDomain_subset _) hk))
        · exact .inr (mem_biUnion hR (image_mono (innerDomain_subset _) hk)))
      (by
        obtain ⟨x, hx⟩ := hinner i₀
        exact ⟨x, mem_iUnion.2 ⟨i₀, hx⟩,
          mem_biUnion Relation.ReflTransGen.refl (image_mono (innerDomain_subset _) hx)⟩)
      (by
        obtain ⟨x, hx⟩ := hinner j₀
        exact ⟨x, mem_iUnion.2 ⟨j₀, hx⟩, mem_biUnion hne (image_mono (innerDomain_subset _) hx)⟩)
    obtain ⟨m, tm, htm, hm⟩ := mem_iUnion.1 hxU
    have hnm : x ∉ S.marked := hm ▸ (hT s).notMem_marked htm
    obtain ⟨k, hk, tk, htk, rfl⟩ := mem_iUnion₂.1 hxA
    obtain ⟨l, hl, tl, htl, hxl⟩ := mem_iUnion₂.1 hxB
    rcases mem_innerDomain_or_eq_endParam htk with hk' | ⟨ha, a, rfl⟩
    swap
    · exact hnm ((hT s).end_mem_marked ha a)
    rcases mem_innerDomain_or_eq_endParam htl with hl' | ⟨ha, a, rfl⟩
    swap
    · exact hnm (hxl ▸ (hT s).end_mem_marked ha a)
    exact hl (hk.tail ⟨fun e => hl (e ▸ hk), _, mem_image_of_mem _ hk', tl, hl', hxl⟩)
  · intro h
    have := IsPreconnected.biUnion_of_reflTransGen (t := (univ : Set (Fin n)))
      (s := fun i => Φ i s '' innerDomain (isArc i))
      (fun i _ => (isPreconnected_innerDomain _).image _ ((hc i s).mono (innerDomain_subset _)))
      fun i _ j _ => by
        induction h i j with
        | refl => exact .refl
        | tail _ hab ih => exact (ih trivial).tail ⟨hab.2, trivial⟩
    simpa using this

/-- The connectedness of the interiors of the curves does not depend on the time. -/
lemma isPreconnected_family_iff (s s' : ℝ) :
    IsPreconnected (⋃ i, Φ i s '' innerDomain (isArc i)) ↔
      IsPreconnected (⋃ i, Φ i s' '' innerDomain (isArc i)) := by
  have hc : ∀ i, ∀ s, ContinuousOn (Φ i s) (paramDomain (isArc i)) := fun i s =>
    (hT s).continuousOn i
  rw [isPreconnected_iUnion_inner_iff hT hc, isPreconnected_iUnion_inner_iff hT hc]
  refine forall₂_congr fun i j => ?_
  constructor <;> intro h <;> induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail ⟨hab.1, (meets_iff hΦ hT hab.1 _ _).1 hab.2⟩

omit hΦ hT

namespace CurveDiagram

/-- The points of a diagram other than the marked points are those of the interiors of its
curves. -/
lemma image_sdiff_marked (D : CurveDiagram S) :
    D.image \ S.marked = ⋃ i, D.curve i '' innerDomain (D.isArc i) := by
  ext x
  constructor
  · rintro ⟨hx, hm⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_image.1 hx
    rcases mem_innerDomain_or_eq_endParam ht with h | ⟨hi, b, rfl⟩
    · exact mem_iUnion.2 ⟨i, mem_image_of_mem _ h⟩
    · exact absurd (D.isTransverse.end_mem_marked hi b) hm
  · intro hx
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact ⟨D.apply_mem_image i (innerDomain_subset _ ht), D.isTransverse.notMem_marked ht⟩

/-- Isotopy of diagrams neither connects nor disconnects the diagram away from the marked
points. -/
lemma IsIsotopic.isPreconnected_iff {D D' : CurveDiagram S} (h : D.IsIsotopic D') :
    IsPreconnected (D.image \ S.marked) ↔ IsPreconnected (D'.image \ S.marked) := by
  induction h with
  | rel D D' hstep =>
    obtain ⟨Φ, hΦ, h1⟩ := hstep
    let D₁ : CurveDiagram S := ⟨D.numCurves, D.isArc, fun i => Φ i 1, hΦ.2.1 1⟩
    have e1 : D₁.image = D'.image := h1
    rw [← e1, D.image_sdiff_marked, D₁.image_sdiff_marked]
    refine Iff.trans ?_ (isPreconnected_family_iff hΦ.1 hΦ.2.1 0 1)
    rw [iUnion_congr fun i => image_congr fun t ht => hΦ.2.2 i (innerDomain_subset _ ht)]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end CurveDiagram

/-- A transverse multicurve whose curves are numbered anew. -/
lemma IsTransverseMulticurve.comp_equiv {m k : ℕ} {isArc' : Fin k → Bool}
    {c : Fin k → ℝ → S.carrier}
    (h : IsTransverseMulticurve S isArc' c) (e : Fin m ≃ Fin k) {isArc₀ : Fin m → Bool}
    (hA : ∀ i, isArc' (e i) = isArc₀ i) :
    IsTransverseMulticurve S isArc₀ fun i => c (e i) := by
  obtain rfl : isArc₀ = fun i => isArc' (e i) := funext fun i => (hA i).symm
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  refine ⟨fun i => h₁ _, fun i => h₂ _, fun i => h₃ _, fun i => h₄ _, fun i => h₅ _,
    fun i j s hs t ht he hne => h₆ _ _ s hs t ht he fun h => hne ⟨e.injective h.1, h.2⟩,
    fun i j k r hr s hs t ht hrs hst => ?_,
    fun i j hi hj a b hab hne => h₈ _ _ hi hj a b hab fun h => hne ⟨e.injective h.1, h.2⟩⟩
  simpa only [e.injective.eq_iff] using h₇ _ _ _ r hr s hs t ht hrs hst

/-- Homotopy of links neither connects nor disconnects the link away from the marked points. -/
lemma Link.IsHomotopic.isPreconnected_iff {L L' : Link S} (h : L.IsHomotopic L') :
    IsPreconnected (L.image \ S.marked) ↔ IsPreconnected (L'.image \ S.marked) := by
  induction h with
  | rel L L' hstep =>
    obtain ⟨Φ, e, hA, hc, -, -, h0, -, h1, -⟩ := hstep
    have hT : ∀ s, IsTransverseMulticurve S L.isArc fun i => (Φ s).curve (e s i) := fun s =>
      (Φ s).isTransverse.comp_equiv (e s) (hA s)
    have key : ∀ s, (Φ s).image \ S.marked =
        ⋃ i, (Φ s).curve (e s i) '' innerDomain (L.isArc i) := fun s => by
      rw [(Φ s).image_sdiff_marked, ← (e s).surjective.iUnion_comp]
      exact iUnion_congr fun i => by rw [hA]
    rw [← h1, L.image_sdiff_marked, key 1]
    refine Iff.trans ?_ (isPreconnected_family_iff (Φ := fun i s => (Φ s).curve (e s i)) hc hT 0 1)
    rw [iUnion_congr fun i => image_congr fun t ht => h0 i (innerDomain_subset _ ht)]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Canon.MarkedSurface
