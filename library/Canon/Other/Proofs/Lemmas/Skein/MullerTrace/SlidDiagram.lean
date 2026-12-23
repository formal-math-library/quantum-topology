import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryArc
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Discs
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Injective
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.LandingEdge
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Basic
import Canon.Other.Proofs.Lemmas.Topology.DiscArcCollapse
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# Slid simple multicurves

A slid link without crossings is an embedded diagram over the slid curves. If the multicurve is
irreducible, no slid loop bounds a disc, and no slid arc cuts off a half disc along a boundary
edge: undoing the slide shrinks the segment on the edge to a marked point and gives a disc bounded
by the curve.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.not_isTrivialLoop_shiftTangle`
* `Canon.MarkedSurface.ShiftBoxes.false_of_halfDisc`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface.ShiftBoxes

open Skein Skein.Shift

variable {S : MarkedSurface} (B : ShiftBoxes S)

/-- The projection of a slid link to the surface. -/
lemma fst_image_shiftTangle {L : Link S} {h : Fin L.numCurves → ℝ → ℝ}
    (H : IsLinkHeight L h) :
    Prod.fst '' (B.shiftTangle L h H).image = B.slidImage L.toCurveDiagram := by
  rw [Tangle.image, B.support_shiftTangle, slidImage, image_iUnion, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [image_image, image_image]
  rfl

/-- A slid link without crossings is an embedded diagram. -/
theorem isEmbeddedDiagram_shiftTangle {L : Link S} (hL : L.IsCrossingless)
    {h : Fin L.numCurves → ℝ → ℝ} (H : IsLinkHeight L h) :
    (B.shiftTangle L h H).IsEmbeddedDiagram := by
  have key : ∀ i, ∀ s ∈ paramDomain (L.isArc i), ∀ j, ∀ t ∈ paramDomain (L.isArc j),
      B.slidePunctured L.toCurveDiagram i s = B.slidePunctured L.toCurveDiagram j t →
      i = j ∧ ∃ k : ℤ, t = s + k := by
    intro i s hs j t ht e
    rcases B.slideCurve_meet _ hs ht (congrArg Subtype.val e) with ⟨rfl, rfl⟩ | ⟨hs', ht', hc⟩
    · exact ⟨rfl, 0, by simp⟩
    · exact hL i j s hs' t ht' hc
  have hl : ∀ i (t : ℝ), t ∈ paramDomain (L.isArc (loopOf L i)) := fun i t => by
    rw [loopOf_isArc]; exact mem_univ t
  have ha : ∀ i (t : ℝ), t ∈ Icc (0 : ℝ) 1 → t ∈ paramDomain (L.isArc (arcOf L i)) :=
    fun i t ht => by rw [arcOf_isArc]; exact ht
  refine ⟨(B.isVertical_shiftTangle H).1, (B.isVertical_shiftTangle H).2,
    fun (i j : Fin (Fintype.card (LoopIndex L))) s t e => ?_,
    fun (i : Fin (Fintype.card (LoopIndex L))) (j : Fin (Fintype.card (ArcIndex L))) s t ht e => ?_,
    fun (i j : Fin (Fintype.card (ArcIndex L))) s hs t ht e => ?_⟩
  · obtain ⟨hij, hk⟩ := key _ s (hl i s) _ t (hl j t) e
    exact ⟨(Fintype.equivFin (LoopIndex L)).symm.injective (Subtype.ext hij), hk⟩
  · obtain ⟨hij, -⟩ := key _ s (hl i s) _ t (ha j t ht) e
    have h1 := loopOf_isArc L i
    rw [hij, arcOf_isArc] at h1
    exact Bool.noConfusion h1
  · obtain ⟨hij, k, hk⟩ := key _ s (ha i s hs) _ t (ha j t ht) e
    obtain rfl : i = j := (Fintype.equivFin (ArcIndex L)).symm.injective (Subtype.ext hij)
    refine ⟨rfl, ?_⟩
    rcases B.slideCurve_meet _ (ha i s hs) (ha i t ht) (congrArg Subtype.val e) with
      ⟨-, h'⟩ | ⟨hs', ht', -⟩
    · exact h'.symm
    · rw [arcOf_isArc] at hs' ht'
      have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs'.1, ht'.2]
      have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs'.2, ht'.1]
      rw [Int.cast_lt] at h1 h2
      obtain rfl : k = 0 := by omega
      simpa using hk.symm

variable {G : CurveDiagram S}

/-- A slid loop of an irreducible diagram bounds no disc. -/
theorem not_exists_disc_of_isIrreducible (hG : G.IsIrreducible) {i : Fin G.numCurves}
    (hi : G.isArc i = false) :
    ¬∃ g : closedBall (0 : ℂ) 1 → S.carrier, IsEmbedding g ∧
      g '' {z | ‖(z : ℂ)‖ = 1} = B.slideCurve G i '' paramDomain (G.isArc i) := by
  rintro ⟨g, hg, hcirc⟩
  have hin : ∀ t, t ∈ innerDomain (G.isArc i) := fun t => by simp [hi, innerDomain]
  have hnb : ∀ z, g z ∉ S.boundary := fun z => by
    rcases (range_disc_eq (f := g)).le ⟨z, rfl⟩ with h | h
    · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (openDisc_subset_interior hg h)
    · obtain ⟨t, -, ht⟩ := hcirc.le h
      rw [← ht, B.slideCurve_inner G (hin t)]
      exact B.slide_notMem_boundary (notMem_boundary_inner G (hin t))
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hcont : Continuous fun z => B.unslide (g z) := continuous_iff_continuousAt.2 fun z =>
    (B.contMDiffAt_unslide (hnb z)).continuousAt.comp hg.continuous.continuousAt
  refine hG.2 i ⟨fun z => B.unslide (g z), (hcont.isClosedEmbedding fun a b h => hg.injective
    (by rw [← B.slide_unslide (hnb a), ← B.slide_unslide (hnb b)]; exact congrArg B.slide h)
      ).isEmbedding, ?_, ?_⟩
  · rw [← image_image B.unslide g, hcirc, image_image]
    refine image_congr fun t _ => ?_
    rw [B.slideCurve_inner G (hin t), B.unslide_slide (notMem_boundary_inner G (hin t))]
  · rw [show (fun z => B.unslide (g z)) '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked = ∅ from
      eq_empty_iff_forall_notMem.2 fun x ⟨⟨z, _, hz⟩, hm⟩ =>
        B.unslide_notMem_boundary (hnb z) (by
          rw [show B.unslide (g z) = x from hz]; exact B.mem_boundary hm), ncard_empty]
    exact Nat.zero_le _

/-- A slid irreducible link has no trivial loop. -/
theorem not_isTrivialLoop_shiftTangle {L : Link S} (hL : L.IsIrreducible)
    {h : Fin L.numCurves → ℝ → ℝ} (H : IsLinkHeight L h)
    (i : Fin (Fintype.card (LoopIndex L))) :
    ¬(B.shiftTangle L h H).IsTrivialLoop i := by
  rintro ⟨f, hf, hcirc⟩
  refine B.not_exists_disc_of_isIrreducible hL (loopOf_isArc L i)
    ⟨Subtype.val ∘ f, IsEmbedding.subtypeVal.comp hf, ?_⟩
  rw [loopOf_isArc, show paramDomain false = univ from rfl, image_univ, image_comp, hcirc,
    ← range_comp]
  rfl

/-- Near a landing place the undone slide tends to the marked point. -/
theorem tendsto_unslide {p : S.marked} {x : S.carrier} (hx : x ∈ B.landing p) :
    Tendsto B.unslide (𝓝[S.boundaryᶜ] x) (𝓝 (p : S.carrier)) := by
  set K := B.box p
  obtain ⟨hxn, r, hr⟩ := B.mem_landing hx
  obtain ⟨R, hR, hR₀, hev⟩ := exists_unshear r
  have hc : ContinuousAt K.coord x :=
    (K.contMDiffOn_coord.continuousOn _ hxn).continuousAt (K.isOpen_nbhd.mem_nhds hxn)
  let W : S.carrier → EuclideanSpace ℝ (Fin 2) := fun z =>
    !₂[K.coord z 0, K.coord z 0 * R (K.coord z)]
  have hRc : ContinuousAt (fun z => R (K.coord z)) x :=
    ContinuousAt.comp (g := R) (hr ▸ hR.continuousAt) hc
  have hW : Tendsto W (𝓝 x) (𝓝 0) := by
    have h0 : ContinuousAt (fun z => K.coord z 0) x :=
      (PiLp.continuous_apply 2 _ 0).continuousAt.comp hc
    have hW' : ContinuousAt W x := (PiLp.continuous_toLp 2 _).continuousAt.comp
      (continuousAt_pi.2 fun j => by
        fin_cases j
        · simpa using h0
        · simpa [Pi.mul_def] using h0.mul hRc)
    have e : W x = 0 := by
      ext j
      fin_cases j <;> simp [W, K, hr]
    exact e ▸ hW'.tendsto
  have hev' : ∀ᶠ z in 𝓝[S.boundaryᶜ] x,
      B.unslide z = K.point (W z) ∧ W z ∈ K.coord '' K.nbhd := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (K.isOpen_nbhd.mem_nhds hxn),
      nhdsWithin_le_nhds (hc.eventually (show ∀ᶠ v in 𝓝 (K.coord x), _ from hr.symm ▸ hev))]
      with z hzb hzn ⟨hRe, h0, h1⟩
    have hpos : 0 < K.coord z 0 := B.coord_pos hzn hzb
    have hWi : W z ∈ K.coord '' K.nbhd := K.mem_image _ (by simpa [W] using hpos.le) fun j => by
      fin_cases j
      · simpa [W] using h0.le.trans one_le_two
      · simpa [W] using h1.le.trans one_le_two
    obtain ⟨hpn, hpc⟩ := K.point_mem hWi
    have hpb : K.point (W z) ∉ S.boundary := fun h => hpos.ne' <| by
      simpa [hpc, W] using (K.coord_zero_iff _ hpn).2 h
    refine ⟨B.unslide_eq_of_slide_eq hpb ?_, hWi⟩
    rw [B.slide_eq hpn hpb, hpc]
    show K.point (shiftPlane !₂[K.coord z 0, K.coord z 0 * R (K.coord z)]) = z
    rw [shiftPlane_slopePoint hpos.ne' h0.le h1.le, hRe]
    refine Eq.trans (congrArg K.point ?_) (K.point_coord _ hzn)
    ext j
    fin_cases j <;> simp
  have h2 := (K.contMDiffOn_point.continuousOn _ ⟨p, K.mem_nbhd, K.coord_self⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hW.mono_left nhdsWithin_le_nhds, hev'.mono fun z h => h.2⟩)
  rw [show K.point (0 : EuclideanSpace ℝ (Fin 2)) = p by
    rw [← K.coord_self, K.point_coord _ K.mem_nbhd]] at h2
  exact h2.congr' (hev'.mono fun z h => h.1.symm)

/-- A path in an edge between two landing places of one marked point stays in the landing
interval. -/
theorem image_subset_landing {T : IdealTriangulation S} {e : Fin T.numEdges} {p : S.marked}
    {γ : ℝ → S.carrier} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Icc a b)) (hsub : γ '' Icc a b ⊆ (T.edge e).inner)
    (ha : γ a ∈ B.landing p) (hb : γ b ∈ B.landing p) : γ '' Icc a b ⊆ B.landing p := by
  set K := B.box p
  obtain ⟨ra, hra⟩ := ha
  obtain ⟨rb, hrb⟩ := hb
  set g : ℝ → S.carrier := fun r => K.point !₂[0, shiftAngle r]
  have hgm : ∀ r, g r ∈ B.landing p := fun r => ⟨r, rfl⟩
  have hg : Continuous g := by
    refine K.contMDiffOn_point.continuousOn.comp_continuous ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ?_)) fun r => ?_
    · fin_cases i
      · simp; fun_prop
      · simpa using contDiff_shiftAngle.continuous
    · obtain ⟨hn, r', hr'⟩ := B.mem_landing (hgm r)
      refine K.mem_image _ (by simp) fun i => ?_
      fin_cases i
      · simp
      · simpa [abs_of_pos (shiftAngle_mem r).1] using
          (shiftAngle_mem r).2.le.trans (by norm_num)
  obtain ⟨i, hi, -⟩ := T.exists_inner_subset_of_isPreconnected (C := range g)
    ⟨g ra, ra, rfl⟩ (isPreconnected_range hg)
    (by
      rintro _ ⟨r, rfl⟩
      obtain ⟨hn, r', hr'⟩ := B.mem_landing (hgm r)
      exact (K.coord_zero_iff _ hn).1 (by rw [hr']; simp))
    (by
      rintro _ ⟨r, rfl⟩ hm
      obtain ⟨hn, r', hr'⟩ := B.mem_landing (hgm r)
      rw [B.eq_of_mem p _ hm hn, K.coord_self] at hr'
      exact (shiftAngle_mem r').1.ne
        (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hr'))
  obtain rfl : i = e := by
    by_contra hne
    exact (T.edge_disjoint hne).notMem_of_mem_left (hi ⟨ra, hra⟩)
      (hsub ⟨a, left_mem_Icc.2 hab, rfl⟩)
  obtain ⟨φ, hφ, hφm, hφe⟩ := (T.edge i).exists_parameter hγ (mapsTo_iff_image_subset.2 hsub)
  obtain ⟨ψ, hψ, hψm, hψe⟩ := (T.edge i).exists_parameter (A := univ) hg.continuousOn
    fun r _ => hi ⟨r, rfl⟩
  have hend : ∀ {c r}, c ∈ Icc a b → g r = γ c → ψ r = φ c := fun {c r} hc h =>
    (T.edge i).injOn (hψm (mem_univ r)) (hφm hc) ((hψe r trivial).trans (h.trans (hφe c hc).symm))
  have hmono := ContinuousOn.strictMonoOn_of_injOn_Icc' hab hφ fun s hs t ht h =>
    hinj hs ht (by rw [← hφe s hs, h, hφe t ht])
  rintro _ ⟨c, hc, rfl⟩
  have hmem : φ c ∈ uIcc (ψ ra) (ψ rb) := by
    rw [hend (left_mem_Icc.2 hab) hra, hend (right_mem_Icc.2 hab) hrb, mem_uIcc]
    rcases hmono with h | h
    · exact .inl ⟨h.monotoneOn (left_mem_Icc.2 hab) hc hc.1,
        h.monotoneOn hc (right_mem_Icc.2 hab) hc.2⟩
    · exact .inr ⟨h.antitoneOn hc (right_mem_Icc.2 hab) hc.2,
        h.antitoneOn (left_mem_Icc.2 hab) hc hc.1⟩
  obtain ⟨r, -, hr⟩ := intermediate_value_uIcc (hψ.mono (subset_univ _)) hmem
  rw [← hφe c hc, ← hr, hψe r trivial]
  exact hgm r

/-- The two slid ends of an arc on one edge come from one marked point. -/
lemma curve_ends_eq_of_mem_inner {i : Fin G.numCurves} (hi : G.isArc i = true)
    {T : IdealTriangulation S} {e : Fin T.numEdges}
    (h : ∀ b, B.slideCurve G i (endParam b) ∈ (T.edge e).inner) :
    G.curve i (endParam false) = G.curve i (endParam true) := by
  have hl : ∀ b, B.slideCurve G i (endParam b) ∈
      B.landing ⟨_, G.isTransverse.end_mem_marked hi b⟩ := fun b => by
    rw [B.slideCurve_end G hi]
    exact B.edgePlace_mem_landing _ _
  exact congrArg Subtype.val (B.eq_of_landing_mem_inner T (hl false) (hl true) (h false) (h true))

/-- No slid arc of an irreducible diagram bounds a half disc with a segment of a boundary edge. -/
theorem false_of_halfDisc (hG : G.IsIrreducible) {i : Fin G.numCurves} (hi : G.isArc i = true)
    {T : IdealTriangulation S} {e : Fin T.numEdges} (heb : (T.edge e).IsBoundary)
    {g : ℂ → S.carrier} (hg : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1))
    {σ : ℝ → S.carrier} {a b : ℝ} (hab : a ≤ b) (hσ : ContinuousOn σ (Icc a b))
    (hσi : InjOn σ (Icc a b)) (hσe : σ '' Icc a b ⊆ (T.edge e).inner)
    (hends : ({B.slideCurve G i (endParam false), B.slideCurve G i (endParam true)} :
      Set S.carrier) = {σ a, σ b})
    (hsph : g '' sphere 0 1 = B.slideCurve G i '' paramDomain (G.isArc i) ∪ σ '' Icc a b)
    (hball : g '' ball 0 1 ⊆ S.boundaryᶜ) : False := by
  classical
  have hσm : ∀ c ∈ Icc a b, σ c ∈ S.boundary := fun c hc => heb (hσe ⟨c, hc, rfl⟩)
  have hendσ : ∀ c, B.slideCurve G i (endParam c) ∈ σ '' Icc a b := fun c => by
    have h : B.slideCurve G i (endParam c) ∈ ({σ a, σ b} : Set S.carrier) :=
      hends ▸ by cases c <;> simp
    rcases h with h | h
    · exact ⟨a, left_mem_Icc.2 hab, h.symm⟩
    · exact ⟨b, right_mem_Icc.2 hab, (mem_singleton_iff.1 h).symm⟩
  set p : S.marked := ⟨_, G.isTransverse.end_mem_marked hi false⟩
  have hp : ∀ c, (⟨_, G.isTransverse.end_mem_marked hi c⟩ : S.marked) = p := fun c => by
    cases c
    · rfl
    · exact Subtype.ext (B.curve_ends_eq_of_mem_inner hi fun d => hσe (hendσ d)).symm
  have hl : ∀ c, B.slideCurve G i (endParam c) ∈ B.landing p := fun c => by
    rw [B.slideCurve_end G hi, hp c]
    exact B.edgePlace_mem_landing _ _
  have hland : σ '' Icc a b ⊆ B.landing p := by
    have hσl : ∀ x ∈ ({σ a, σ b} : Set S.carrier), x ∈ B.landing p := by
      rw [← hends]
      rintro x (rfl | rfl)
      exacts [hl false, hl true]
    exact B.image_subset_landing hab hσ hσi hσe (hσl _ (.inl rfl)) (hσl _ (.inr rfl))
  -- the points of the circle over the boundary
  have hcball : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    sphere_subset_closedBall hz
  have hcomp : ∀ t ∈ paramDomain (G.isArc i), B.slideCurve G i t ∈ S.boundary →
      B.slideCurve G i t ∈ σ '' Icc a b := fun t ht hb' => by
    rcases mem_innerDomain_or_eq_endParam ht with h | ⟨-, c, rfl⟩
    · rw [B.slideCurve_inner G h] at hb'
      exact absurd hb' (B.slide_notMem_boundary (notMem_boundary_inner G h))
    · exact hendσ c
  have hbd : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ S.boundary →
      z ∈ sphere (0 : ℂ) 1 ∧ g z ∈ σ '' Icc a b := by
    intro z hz hzb
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact absurd hzb (hball ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
    · have hzs := mem_sphere_zero_iff_norm.2 h
      refine ⟨hzs, ?_⟩
      rcases hsph.le ⟨z, hzs, rfl⟩ with ⟨t, ht, e'⟩ | e'
      · rw [← e'] at hzb ⊢
        exact hcomp t ht hzb
      · exact e'
  set K : Set ℂ := sphere 0 1 ∩ g ⁻¹' (σ '' Icc a b)
  have hA : σ '' Icc a b ⊆ g '' sphere 0 1 := hsph.symm ▸ subset_union_right
  have hKeq : K = invFunOn g (sphere 0 1) '' (σ '' Icc a b) := by
    ext z
    refine ⟨fun hz => ⟨g z, hz.2, (hgi.mono hcball).leftInvOn_invFunOn hz.1⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨invFunOn_mem (hA hx), show g _ ∈ _ by rwa [invFunOn_eq (hA hx)]⟩
  have hinv := (Canon.continuousOn_invFunOn (isCompact_sphere (0 : ℂ) 1) (hg.mono hcball)
    (hgi.mono hcball)).mono hA
  have hKc : IsCompact K := hKeq ▸
    (isCompact_Icc.image_of_continuousOn hσ).image_of_continuousOn hinv
  have hKp : IsPreconnected K := hKeq ▸ (isPreconnected_Icc.image σ hσ).image _ hinv
  have hKne : K.Nonempty := hKeq ▸ ((nonempty_Icc.2 hab).image σ).image _
  have hproper : ∃ z ∈ sphere (0 : ℂ) 1, z ∉ K := by
    have hd : (1 / 2 : ℝ) ∈ innerDomain (G.isArc i) := by simp [hi, innerDomain]; norm_num
    obtain ⟨z, hz, hze⟩ := hsph.ge (Or.inl ⟨1 / 2, innerDomain_subset _ hd, rfl⟩)
    refine ⟨z, hz, fun hzK => ?_⟩
    obtain ⟨c, hc, hce⟩ := hzK.2
    refine B.slide_notMem_boundary (notMem_boundary_inner G hd) ?_
    rw [← B.slideCurve_inner G hd, ← hze, ← hce]
    exact hσm c hc
  have hKiff : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ S.boundary ↔ z ∈ K := fun z hz =>
    ⟨fun h => ⟨(hbd z hz h).1, (hbd z hz h).2⟩, fun h => by
      obtain ⟨c, hc, hce⟩ := h.2
      exact hce ▸ hσm c hc⟩
  obtain ⟨c, hcc, hcn, hcs, hciff⟩ :=
    exists_collapse_arc inter_subset_left hKc hKp hKne hproper
  -- the disc with the slide undone
  let h : ℂ → S.carrier := fun z => if g z ∈ S.boundary then (p : S.carrier) else B.unslide (g z)
  have hh : ContinuousOn h (closedBall 0 1) := by
    intro z hz
    have hgc : ContinuousWithinAt g (closedBall 0 1) z := hg z hz
    by_cases hb' : g z ∈ S.boundary
    · show Tendsto h (𝓝[closedBall 0 1] z) (𝓝 (h z))
      rw [show h z = p from if_pos hb']
      refine Tendsto.if tendsto_const_nhds ?_
      exact (B.tendsto_unslide (hland (hbd z hz hb').2)).comp (tendsto_nhdsWithin_iff.2
        ⟨hgc.tendsto.mono_left inf_le_left, eventually_inf_principal.2 (.of_forall fun w hw => hw)⟩)
    · refine ((B.contMDiffAt_unslide hb').continuousAt.comp_continuousWithinAt hgc
        ).congr_of_eventuallyEq ?_ (if_neg hb')
      filter_upwards [hgc.eventually (isOpen_compl_boundary.eventually_mem hb')] with w hw
      exact if_neg hw
  have hheq : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
      h z = h w ↔ z = w ∨ (z ∈ K ∧ w ∈ K) := by
    intro z hz w hw
    refine ⟨fun he => ?_, ?_⟩
    · simp only [h] at he
      split_ifs at he with h1 h2 h3
      · exact .inr ⟨(hKiff z hz).1 h1, (hKiff w hw).1 h2⟩
      · exact absurd (he ▸ B.mem_boundary p.2) (B.unslide_notMem_boundary h2)
      · exact absurd (he.symm ▸ B.mem_boundary p.2) (B.unslide_notMem_boundary h1)
      · refine .inl (hgi hz hw ?_)
        rw [← B.slide_unslide h1, ← B.slide_unslide h3, he]
    · rintro (rfl | ⟨h1, h2⟩)
      · rfl
      · simp only [h, if_pos ((hKiff z hz).2 h1), if_pos ((hKiff w hw).2 h2)]
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let c' : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨c z, by rw [mem_closedBall_zero_iff, hcn]; exact mem_closedBall_zero_iff.1 z.2⟩
  have hc' : Continuous c' := (hcc.comp continuous_subtype_val).subtype_mk _
  have hc's : Surjective c' := fun u => by
    obtain ⟨z, hz, hzu⟩ := hcs u.2
    exact ⟨⟨z, hz⟩, Subtype.ext hzu⟩
  let f : closedBall (0 : ℂ) 1 → S.carrier := fun u => h ((surjInv hc's u).1)
  have hf : ∀ z, f (c' z) = h z := fun z => (hheq _ (surjInv hc's (c' z)).2 _ z.2).2
    ((hciff _ (surjInv hc's (c' z)).2 _ z.2).1 (congrArg Subtype.val (surjInv_eq hc's (c' z))))
  have hfc : Continuous f := by
    refine (hc'.isClosedMap.isQuotientMap hc' hc's).continuous_iff.2 ?_
    exact (hh.domRestrict).congr fun z => (hf z).symm
  have hfi : Injective f := fun u w e' => by
    obtain ⟨z, rfl⟩ := hc's u
    obtain ⟨z', rfl⟩ := hc's w
    rw [hf, hf] at e'
    exact Subtype.ext ((hciff _ z.2 _ z'.2).2 ((hheq _ z.2 _ z'.2).1 e'))
  refine hG.2 i ⟨f, (hfc.isClosedEmbedding hfi).isEmbedding, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨z, rfl⟩ := hc's u
      have hz : (z : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 ((hcn z).symm.trans hu)
      rw [hf]
      by_cases hb' : g z ∈ S.boundary
      · rw [show h z = p from if_pos hb']
        exact ⟨endParam false, by simp [hi, paramDomain, endParam], rfl⟩
      · rw [show h z = B.unslide (g z) from if_neg hb']
        rcases hsph.le ⟨z, hz, rfl⟩ with ⟨t, ht, ht'⟩ | ⟨d, hd, hd'⟩
        · rcases mem_innerDomain_or_eq_endParam ht with ht2 | ⟨-, d, rfl⟩
          · rw [← ht', B.slideCurve_inner G ht2,
              B.unslide_slide (notMem_boundary_inner G ht2)]
            exact ⟨t, ht, rfl⟩
          · refine absurd ?_ hb'
            obtain ⟨d', hd', e'⟩ := hendσ d
            rw [← ht', ← e']
            exact hσm d' hd'
        · exact absurd (hd' ▸ hσm d hd) hb'
    · rintro ⟨t, ht, rfl⟩
      rcases mem_innerDomain_or_eq_endParam ht with ht2 | ⟨-, d, rfl⟩
      · obtain ⟨z, hz, hze⟩ := hsph.ge (Or.inl ⟨t, ht, rfl⟩)
        refine ⟨c' ⟨z, hcball z hz⟩, (hcn z).trans (mem_sphere_zero_iff_norm.1 hz), ?_⟩
        have hb' : g z ∉ S.boundary := by
          rw [hze, B.slideCurve_inner G ht2]
          exact B.slide_notMem_boundary (notMem_boundary_inner G ht2)
        rw [hf, show h z = B.unslide (g z) from if_neg hb', hze, B.slideCurve_inner G ht2,
          B.unslide_slide (notMem_boundary_inner G ht2)]
      · obtain ⟨z, hz⟩ := hKne
        refine ⟨c' ⟨z, hcball z hz.1⟩, (hcn z).trans (mem_sphere_zero_iff_norm.1 hz.1), ?_⟩
        rw [hf, show h z = p from if_pos ((hKiff z (hcball z hz.1)).2 hz)]
        exact (congrArg Subtype.val (hp d)).symm
  · rw [show f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked = ∅ from eq_empty_iff_forall_notMem.2 ?_,
      ncard_empty]
    · exact Nat.zero_le _
    rintro x ⟨⟨u, hu, rfl⟩, hm⟩
    obtain ⟨z, rfl⟩ := hc's u
    have hzb : (z : ℂ) ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 ((hcn z).symm.trans_lt (show ‖(c' z : ℂ)‖ < 1 from hu))
    have hb' : g z ∉ S.boundary := hball ⟨z, hzb, rfl⟩
    rw [hf, show h z = B.unslide (g z) from if_neg hb'] at hm
    exact B.unslide_notMem_boundary hb' (B.mem_boundary hm)

end Canon.MarkedSurface.ShiftBoxes

end
