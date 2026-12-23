import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.LensArc
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.LoopLift
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SmoothArcs
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Canon.Other.Proofs.QuantumGroup.Cluster.MarkedSurface

/-!
# Links on the edges of a triangulation

An edge of a triangulation is not arc homotopic into the neighbourhood of one marked point, as
its lifts join two different cusps of the tessellation. So an arc without crossing that is arc
homotopic to an edge bounds no disc free of marked points and is, with simultaneous ends, a link
on that edge; smoothing a lens arc gives such a link on each edge.

## Main results

* `Canon.IdealTriangulation.not_isArcHomotopic_of_mapsTo_cuspNhd`;
* `Canon.IdealTriangulation.isEdgeLink_of_isArcHomotopic`;
* `Canon.IdealTriangulation.exists_isEdgeLink`.
-/

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff Topology unitInterval

namespace Canon.IdealTriangulation

open MarkedSurface ModularWord FareyCusp

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- An edge is not arc homotopic to a path whose interior stays near one marked point. -/
theorem not_isArcHomotopic_of_mapsTo_cuspNhd {i : Fin T.numEdges} {γ : ℝ → S.carrier}
    {v : S.carrier} (hγ : MapsTo γ (Ioo 0 1) (T.cuspNhd T.depth v)) (b : Bool) :
    ¬IsArcHomotopic γ fun t => T.edge i (bif b then 1 - t else t) := by
  let : TopologicalSpace ModularWord := ⊥
  have : DiscreteTopology ModularWord := ⟨rfl⟩
  intro h
  obtain ⟨⟨f, k⟩, rfl⟩ : ∃ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = i := T.exists_side_eq i
  set w := T.fareyCocycle
  obtain ⟨G, c, c', hG, hcc⟩ := (T.cuspPairs_edge (w := w) f k).superset ⟨1, rfl⟩
  have hne : T.cuspFarey c ≠ T.cuspFarey c' := by
    have := (isEdge_corner (1 : ModularWord) ((show ∀ j : Fin 3, j ≠ j + 1 by decide) k)).ne
    rcases Sym2.eq_iff.1 hcc with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [← e₁, ← e₂]
      exact this
    · rw [← e₁, ← e₂]
      exact this.symm
  set m : ℝ → ℝ := fun t => bif b then 1 - t else t with hm
  have hmc : Continuous m := by cases b <;> simp [m] <;> fun_prop
  have hmI : MapsTo m (Ioo 0 1) (Ioo 0 1) := fun t ht => by
    cases b <;> simp [m, ht.1, ht.2]
  obtain ⟨d, d', Gm, hGm, hdd⟩ : ∃ d d' Gm, T.LiftJoins w
      (fun t => T.edge (T.side f k) (m t)) Gm d d' ∧ T.cuspFarey d ≠ T.cuspFarey d' := by
    cases hb : b
    · exact ⟨c, c', G ∘ m, (hG.reparam hmc.continuousOn hmI).1 (by simp [m, hb]) (by simp [m, hb]),
        hne⟩
    · exact ⟨c', c, G ∘ m, (hG.reparam hmc.continuousOn hmI).2 (by simp [m, hb]) (by simp [m, hb]),
        hne.symm⟩
  obtain ⟨H, hc, h₀, h₁, he, hmk⟩ := h.symm
  have hmem : ∀ u, T.edge (T.side f k) (m (endParam u)) ∈ S.marked := fun u => by
    cases u <;> cases b <;>
      simp [m, endParam, (T.edge (T.side f k)).zero_mem, (T.edge (T.side f k)).one_mem]
  obtain ⟨e, e', G', hG₀, hG₁⟩ := exists_lift_family (T := T) (w := w)
    (H := fun p => H ((p.1 : ℝ), p.2))
    (hc.comp (by fun_prop) fun p hp => ⟨p.1.2, hp.2⟩) (hmem false) (hmem true)
    (fun t => (he t t.2).1) (fun t => (he t t.2).2) (fun t s hs => hmk t t.2 s hs) hGm.1
    (fun s hs => (hGm.2.1 s hs).trans (h₀ s (Ioo_subset_Icc_self hs)).symm)
  obtain ⟨rfl, rfl⟩ := (hG₀.congr fun s hs => h₀ s (Ioo_subset_Icc_self hs)).unique hGm
  have hG₁' := hG₁.congr (γ' := γ) fun s hs => h₁ s (Ioo_subset_Icc_self hs)
  obtain ⟨c₀, hc₀⟩ := exists_cusp_of_isPreconnected isPreconnected_Ioo hG₁'.1
    (fun s hs => (hG₁'.2.1 s hs).symm ▸ hγ hs) (nonempty_Ioo.2 zero_lt_one)
  obtain ⟨s, hs, hs'⟩ := (hG₁'.2.2.1.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨t, ht, ht'⟩ := (hG₁'.2.2.2.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  exact hdd (congrArg T.cuspFarey
    ((cusp_unique hs (hc₀ s hs')).trans (cusp_unique ht (hc₀ t ht')).symm))

/-- A simple closed arc that bounds a disc free of marked points is arc homotopic, through arcs
in that disc, to paths as near its end as wished. -/
lemma exists_isArcHomotopic_mapsTo_of_disc {γ : ℝ → S.carrier} {U : Set S.carrier} (hU : IsOpen U)
    (hγc : ContinuousOn γ (Icc 0 1)) (hγ0 : γ 0 ∈ U) (hγ01 : γ 0 = γ 1)
    (hγm : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ S.marked) (hv : γ 0 ∈ S.marked)
    {f : closedBall (0 : ℂ) 1 → S.carrier} (hf : Topology.IsEmbedding f)
    (hbd : f '' {z | ‖(z : ℂ)‖ = 1} = γ '' Icc 0 1)
    (hdisc : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → f z ∉ S.marked) :
    ∃ γ', MapsTo γ' (Ioo 0 1) U ∧ IsArcHomotopic γ' γ := by
  choose φ hφ hφγ using fun t : Icc (0 : ℝ) 1 =>
    (hbd.superset (mem_image_of_mem γ t.2) : γ t ∈ _)
  have hφc : Continuous φ := by
    rw [hf.continuous_iff]
    exact ((continuousOn_iff_continuous_domRestrict.1 hγc).congr fun t => (hφγ t).symm)
  set ψ : ℝ → ℂ := IccExtend zero_le_one fun t => ((φ t : closedBall (0 : ℂ) 1) : ℂ) with hψ
  have hψc : Continuous ψ := (continuous_subtype_val.comp hφc).Icc_extend'
  have hψ_eq : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1), ψ t = φ ⟨t, ht⟩ := fun ht =>
    IccExtend_of_mem _ _ ht
  have hψ1 : ∀ t, ‖ψ t‖ = 1 := fun t => hφ _
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hψ01 : ψ 1 = ψ 0 := by
    rw [hψ_eq h0, hψ_eq h1]
    exact congrArg Subtype.val (hf.injective
      ((hφγ ⟨1, h1⟩).trans (hγ01.symm.trans (hφγ ⟨0, h0⟩).symm)))
  let F : ℂ → S.carrier := Function.extend Subtype.val f fun _ => γ 0
  have hF : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), F z = f ⟨z, hz⟩ := fun z hz =>
    Subtype.val_injective.extend_apply f _ ⟨z, hz⟩
  have hFc : ContinuousOn F (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
    (hf.continuous.congr fun z => (hF z z.2).symm)
  have hFψ : ∀ t ∈ Icc (0 : ℝ) 1, F (ψ t) = γ t := fun t ht => by
    rw [hF _ (mem_closedBall_zero_iff.2 (hψ1 t).le), ← hφγ ⟨t, ht⟩]
    exact congrArg f (Subtype.ext (hψ_eq ht))
  set P : ℝ → ℝ → ℂ := fun r t => (1 - r) • ψ 0 + r • ψ t with hP
  have hPc : Continuous fun q : ℝ × ℝ => P q.1 q.2 := by fun_prop
  have hball : ∀ {r : ℝ} (t : ℝ), r ∈ Icc (0 : ℝ) 1 → P r t ∈ closedBall (0 : ℂ) 1 :=
    fun t hr => convex_closedBall (0 : ℂ) 1 (mem_closedBall_zero_iff.2 (hψ1 0).le)
      (mem_closedBall_zero_iff.2 (hψ1 t).le) (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 _)
  have hne : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → ψ t ≠ ψ 0 := fun {t} ht e => hγm t ht <| by
    rw [← hFψ t (Ioo_subset_Icc_self ht), e, hFψ 0 h0]
    exact hv
  have hfree : ∀ {r t : ℝ}, r ∈ Ioc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 → F (P r t) ∉ S.marked := by
    intro r t hr ht
    rcases hr.2.eq_or_lt with rfl | hr1
    · simpa [P, hFψ t (Ioo_subset_Icc_self ht)] using hγm t ht
    · rw [hF _ (hball t (Ioc_subset_Icc_self hr))]
      exact hdisc _ (norm_combo_lt_of_ne (hψ1 0).le (hψ1 t).le (hne ht).symm (sub_pos.2 hr1) hr.1
        (sub_add_cancel 1 r))
  obtain ⟨δ, hδ, hsub⟩ : ∃ δ > 0, ∀ z ∈ closedBall (0 : ℂ) 1, dist z (ψ 0) < δ → F z ∈ U := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 <|
      (hFc (ψ 0) (mem_closedBall_zero_iff.2 (hψ1 0).le)).preimage_mem_nhdsWithin
        (hU.mem_nhds (show F (ψ 0) ∈ U by rwa [hFψ 0 h0]))
    exact ⟨δ, hδ, fun z hz hd => hsub ⟨mem_ball.2 hd, hz⟩⟩
  set ε := min (1 : ℝ) (δ / 3) with hε
  have hε0 : 0 < ε := lt_min one_pos (by linarith)
  have hεI : ε ∈ Icc (0 : ℝ) 1 := ⟨hε0.le, min_le_left _ _⟩
  refine ⟨fun t => F (P ε t), fun t _ => hsub _ (hball t hεI) ?_,
    fun q => F (P (ε + q.1 * (1 - ε)) q.2), ?_, fun t _ => by simp, fun t ht => ?_, fun s hs => ?_,
    fun s hs t ht => hfree ⟨?_, ?_⟩ ht⟩
  · have hd : ‖ψ t - ψ 0‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hψ1, hψ1]; norm_num)
    rw [dist_eq_norm, show P ε t - ψ 0 = ε • (ψ t - ψ 0) by simp only [P]; module, norm_smul,
      Real.norm_of_nonneg hε0.le]
    calc ε * ‖ψ t - ψ 0‖ ≤ δ / 3 * 2 :=
          mul_le_mul (min_le_right _ _) hd (norm_nonneg _) (by linarith)
      _ < δ := by linarith
  · refine hFc.comp (hPc.comp (f := fun q : ℝ × ℝ => (ε + q.1 * (1 - ε), q.2))
      (by fun_prop)).continuousOn fun q hq => hball _ ⟨?_, ?_⟩ <;>
      nlinarith [hq.1.1, hq.1.2, hεI.2]
  · rw [← hFψ t ht]
    simp [P]
  · have hP0 : ∀ r, P r 0 = ψ 0 := fun r => by simp only [P]; module
    have hP1 : ∀ r, P r 1 = ψ 0 := fun r => by simp only [P, hψ01]; module
    exact ⟨congrArg F ((hP0 _).trans (hP0 _).symm), congrArg F ((hP1 _).trans (hP1 _).symm)⟩
  · nlinarith [hs.1, hεI.2]
  · nlinarith [hs.2, hεI.2]

/-- An arc without crossing, with simultaneous ends, that is arc homotopic to an edge in one of its
directions is a link on this edge. -/
theorem isEdgeLink_of_isArcHomotopic {i : Fin T.numEdges} {L : Link S} (hn : L.numCurves = 1)
    (hcl : L.IsCrossingless)
    (harc : ∀ j, L.isArc j = true ∧ (L.curve j 0 = L.curve j 1 → L.height j 0 = L.height j 1))
    (h : ∀ j, ∃ b : Bool, IsArcHomotopic (L.curve j) fun t => T.edge i (bif b then 1 - t else t)) :
    T.IsEdgeLink i L := by
  refine ⟨⟨hn, ⟨hcl, fun j => ?_⟩, harc⟩, h⟩
  rintro ⟨f, hf, hbd, hcard⟩
  set γ := L.curve j with hγdef
  have hdom : paramDomain (L.isArc j) = Icc 0 1 := by rw [(harc j).1]; rfl
  have hγc : ContinuousOn γ (Icc 0 1) := hdom ▸ (L.isTransverse.2.1 j).continuousOn
  have hγm : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ S.marked := fun t ht =>
    (L.isTransverse.2.2.2.2.1 j t (by simpa [innerDomain, (harc j).1] using ht)).2
  have hmem : γ 0 ∈ S.marked ∧ γ 1 ∈ S.marked :=
    ⟨(L.isTransverse.2.2.2.1 j (harc j).1 false).1, (L.isTransverse.2.2.2.1 j (harc j).1 true).1⟩
  have hfree : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → f z ∉ S.marked := fun z hz hz' => by
    rw [(harc j).1, cond_true, Nat.le_zero,
      ncard_eq_zero (S.marked.finite_toSet.subset inter_subset_right)] at hcard
    exact (hcard.subset ⟨mem_image_of_mem f hz, hz'⟩).elim
  rw [CurveDiagram.component, hdom] at hbd
  rcases eq_or_ne (γ 0) (γ 1) with h01 | h01
  · obtain ⟨γ', hγ', hhom⟩ := exists_isArcHomotopic_mapsTo_of_disc
      (T.isOpen_cuspNhd T.depth (γ 0)) hγc (T.mem_cuspNhd T.isSmallDepth_depth.1 hmem.1) h01 hγm
      hmem.1 hf hbd hfree
    obtain ⟨b, hb⟩ := h j
    exact T.not_isArcHomotopic_of_mapsTo_cuspNhd hγ' b (hhom.trans hb)
  · have hinj : InjOn γ (Icc 0 1) := fun s hs t ht e => by
      rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
      · rfl
      · rcases ht.2.eq_or_lt with rfl | ht1
        exacts [absurd e h01, absurd (e ▸ hmem.1) (hγm t ⟨ht0, ht1⟩)]
      · rcases hs.2.eq_or_lt with rfl | hs1
        exacts [absurd e.symm h01, absurd (e.symm ▸ hmem.1) (hγm s ⟨hs0, hs1⟩)]
      · rcases hs.2.eq_or_lt with rfl | hs1 <;> rcases ht.2.eq_or_lt with rfl | ht1
        · rfl
        · exact absurd (e ▸ hmem.2) (hγm t ⟨ht0, ht1⟩)
        · exact absurd (e.symm ▸ hmem.2) (hγm s ⟨hs0, hs1⟩)
        · obtain ⟨-, n, hk⟩ := hcl j j s (by simpa [innerDomain, (harc j).1] using ⟨hs0, hs1⟩) t
            (by simpa [innerDomain, (harc j).1] using ⟨ht0, ht1⟩) e
          have a : (-1 : ℝ) < n := by linarith
          have a' : (n : ℝ) < 1 := by linarith
          have : (-1 : ℤ) < n := by exact_mod_cast a
          have : n < 1 := by exact_mod_cast a'
          rw [show n = 0 by omega, Int.cast_zero, add_zero] at hk
          exact hk.symm
    have he := ((continuousOn_iff_continuous_domRestrict.1 hγc).isClosedEmbedding
      fun s t e => Subtype.ext (hinj s.2 t.2 e)).isEmbedding
    let c : Circle → S.carrier := fun z => f ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩
    have hcc : Continuous c := hf.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
    have hcm : ∀ z, ∃ t : Icc (0 : ℝ) 1, γ t = c z := fun z => by
      obtain ⟨t, ht, e⟩ := hbd.subset (mem_image_of_mem f (x := ⟨z, mem_closedBall_zero_iff.2
        z.norm_coe.le⟩) z.norm_coe)
      exact ⟨⟨t, ht⟩, e⟩
    choose u hu using hcm
    have huc : Continuous u := he.continuous_iff.2 (hcc.congr fun z => (hu z).symm)
    refine not_injective_of_continuous_circle (v := fun z => (u z : ℝ)) (by fun_prop) ?_
    intro z z' e
    have : c z = c z' := by rw [← hu z, ← hu z', Subtype.ext e]
    exact Subtype.ext (Subtype.mk.inj (hf.injective this))

/-- Every edge of a triangulation has a link on it. -/
theorem exists_isEdgeLink (hb : S.BoundaryMarked) (i : Fin T.numEdges) :
    ∃ L, T.IsEdgeLink i L := by
  obtain ⟨⟨f, k⟩, rfl⟩ := T.exists_side_eq i
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := by norm_num
  set a := T.lensArc f k hhalf with ha
  have hint := T.isInterior_lensArc f k hhalf
  have hmk : ∀ u, a (endParam u) ∈ S.marked := fun u => by
    cases u
    exacts [a.zero_mem, a.one_mem]
  have hcross : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, a s = a t → s = t :=
    fun s hs t ht e => a.injOn hs ht e
  obtain ⟨γ, hγ⟩ := exists_smoothedArcs hb (γ := fun _ : Fin 1 => a.toFun)
    (fun _ => a.continuousOn) (fun _ => a.contMDiffOn) (fun _ => a.immersion)
    (fun _ t ht => hint (mem_image_of_mem _ ht)) (fun _ => hmk)
    (fun j j' t ht s hs e => .inl ⟨Subsingleton.elim _ _, hcross t ht s hs e⟩)
  have hside : ∃ b : Bool, IsArcHomotopic a.toFun
      fun t => T.edge (T.side f k) (bif b then 1 - t else t) := by
    have hσc : ContinuousOn (fun t => T.face f (sidePath k t)) (Icc 0 1) := by
      refine (T.face_continuousOn f).comp (by unfold sidePath; fun_prop) fun t ht => ?_
      exact sidePath_mem_stdTriangle k ht
    have hσI : (fun t => T.face f (sidePath k t)) '' Ioo 0 1 = (T.edge (T.side f k)).inner := by
      rw [← image_image (T.face f) (sidePath k), sidePath_image]
      exact (T.face_side f k).image_eq
    have hσi : InjOn (fun t => T.face f (sidePath k t)) (Ioo 0 1) :=
      (T.face_side f k).injOn.comp (sidePath_injective k).injOn
        fun t ht => sidePath_image k ▸ mem_image_of_mem _ ht
    obtain ⟨b, hb'⟩ := (T.edge (T.side f k)).exists_isArcHomotopic hσc hσi hσI
    refine ⟨b, IsArcHomotopic.trans ?_ hb'⟩
    have hmem : ∀ q : ℝ × ℝ, q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
        lensPath k (1 / 2 * (1 - q.1)) q.2 ∈ stdTriangle := fun q hq => by
      obtain ⟨h, e⟩ := lensPath_eq_diamondPoint k
        (c := 1 / 2 * (1 - q.1)) ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩ hq.2
      rw [e]
      exact (diamondPoint_mem_closedSector k (bijOn_id _) h (by
        have := hq.1.2; have := hq.2.1; have := hq.2.2
        exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_four (by linarith)) hq.2.1)
          (by linarith))).1
    refine ⟨fun q => T.face f (lensPath k (1 / 2 * (1 - q.1)) q.2),
      (T.face_continuousOn f).comp (by unfold lensPath sidePath; fun_prop) hmem,
      fun t _ => by simp [a, lensArc], fun t _ => by simp [lensPath], fun s _ => ?_,
      fun s hs t ht => ?_⟩
    · constructor <;> simp [a, lensArc, lensPath_zero_one]
    · rcases hs.2.eq_or_lt with rfl | hs1
      · simp only [lensPath, sub_self, mul_zero, zero_mul, zero_smul, add_zero]
        intro hmem'
        obtain ⟨u, hu, e⟩ := hσI.subset (mem_image_of_mem _ ht)
        exact (T.edge (T.side f k)).notMem_marked u hu (e ▸ hmem')
      · exact T.notMem_marked f _ (lensPath_mem_sector k
          ⟨by linarith, by linarith [hs.1]⟩ ht).1.1
  have key : ∀ j j' : Fin 1, ∀ s ∈ innerDomain true, ∀ t ∈ innerDomain true, γ j s = γ j' t →
      j = j' ∧ ∃ k : ℤ, t = s + k := fun j j' s hs t ht e => by
    refine ⟨Subsingleton.elim _ _, 0, ?_⟩
    rcases hγ.eq_or_middle j j' s hs t ht e with ⟨-, h⟩ | ⟨-, -, h⟩
    · simp [h]
    · simp [hcross s hs t ht h]
  let L : Link S :=
    { numCurves := 1
      isArc := fun _ => true
      curve := γ
      isTransverse := ⟨fun _ h => absurd h (by simp), hγ.contMDiffOn, hγ.velocity_ne_zero,
        fun j _ u => ⟨hγ.apply_end j u ▸ hmk u, fun _ => hγ.transversal j u⟩,
        fun j t ht => ⟨hγ.isInteriorPoint j t ht, fun hm =>
          ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hγ.isInteriorPoint j t ht)
            (hb hm)⟩,
        fun j j' s hs t ht e hne => ?_, fun j j' _ r hr s hs t ht e _ => ?_,
        fun j j' _ _ u u' e hne => hγ.distinct j j' u u'
          (by rwa [hγ.apply_end, hγ.apply_end] at e) hne⟩
      height := fun _ _ => 0
      continuous_height := fun _ => continuous_const
      periodic_height := fun _ h => absurd h (by simp)
      height_ne := fun j j' s hs t ht e hne => ?_ }
  rotate_left
  · exact absurd (key j j' s hs t ht e) hne
  · exact .inl (key j j' r hr s hs e)
  · exact absurd (key j j' s hs t ht e) hne
  obtain ⟨b, hb'⟩ := hside
  exact ⟨L, T.isEdgeLink_of_isArcHomotopic rfl key (fun _ => ⟨rfl, fun _ => rfl⟩)
    fun j => ⟨b, (hγ.isArcHomotopic hb j).trans hb'⟩⟩

end Canon.IdealTriangulation

end
