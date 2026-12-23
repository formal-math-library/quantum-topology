import Canon.Export.Skein.MarkedSurfaceLink.Sanity
import Canon.Lemmas.SharedLemmasB.RelMulticurveClasses
import Canon.Lemmas.Checks.SurfaceCurves.BoundaryDiscs
import Canon.Lemmas.Links2.Skein.EmbeddedArc
import Canon.Lemmas.Skein.DiagramClass.HeightChange
import Canon.Lemmas.Tangle.ArcInCurve
import Canon.Published2.FlatMulticurve
import Canon.Skein.MarkedMulticurve
import Canon.Skein.SimpleIncreasingClasses.Sanity

/-!
# Tests for multicurves and flat links

Lê's simple diagrams are flat, among them a loop of the torus, and smooth closed multicurves, and
the multicurves of a surface without marked points in the sense of link diagrams, are multicurves.
On the half-plane the U-turn, although it is parallel to the boundary, is flat exactly when its ends
have the right order; a round loop is not flat, and two crossing arcs of the bigon are not.  The
links that multicurves represent have states `+` only, and links that differ in their heights are
represented by one multicurve.  When no point is marked, multicurves do not meet the boundary, and
on the half-plane only the empty one is left.  Isotopies of the surface give isotopies of
multicurves; the empty multicurve is isotopic to itself only.
-/

namespace Published2.FlatMulticurveSanity

open Set Skein Topology
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- The empty tangle is flat. -/
theorem isFlat_empty (o : Manifold.Orientation I S) :
    IsFlat o (StatedTangle.empty I (I.boundary S) ℤˣ) :=
  ⟨isInDiagramPosition_empty, SimpleIncreasingClassesSanity.doublePoints_empty,
    fun C hC hb => by
      obtain ⟨f, -, rfl⟩ := hb.isSimpleClosedCurve
      obtain ⟨p, hp, -⟩ := hC (mem_range_self 1)
      exact hp,
    fun p hp => hp.elim⟩

/-- **Lê's simple diagrams are flat.**  They are the flat tangles without trivial arcs. -/
theorem isFlat_of_isSimpleTangleDiagram [T2Space S] {o : Manifold.Orientation I S}
    {D : PositiveDiagram o} (hd : D.1.doublePoints = ∅)
    (hs : IsSimpleTangleDiagram I (Prod.fst '' D.1.1.1)) : IsFlat o D.1 := by
  refine ⟨D.2.1, hd, fun C hC hb => ?_, D.2.2⟩
  obtain ⟨n, m, c, γ, hc, hγ, hcc, hγγ, hcγ, hD⟩ := hs
  have hsc := hb.isSimpleClosedCurve
  obtain ⟨f, hf, hfC⟩ := hsc
  obtain ⟨i | j, h⟩ := TangleB.exists_subset_of_isPreconnected
    (C := Sum.elim c fun j => range (γ j)) (hfC ▸ isPreconnected_range hf.continuous)
    (hfC ▸ range_nonempty f) (by
      rintro (i | j)
      · obtain ⟨g, hg, hgr⟩ := (hc i).1
        change IsClosed (c i)
        exact hgr ▸ (isCompact_range hg.continuous).isClosed
      · exact (isCompact_range (hγ j).1.continuous).isClosed) (by
      rintro (i | j) (i' | j') hne
      · exact hcc fun e => hne (congrArg _ e)
      · exact hcγ i j'
      · exact (hcγ i' j).symm
      · exact hγγ fun e => hne (congrArg _ e)) (by
      rw [iUnion_sum]
      exact hD ▸ hC)
  · exact (hc i).2.2 (Surface.Annulus.eq_of_subset (hc i).1 hb.isSimpleClosedCurve h ▸ hb)
  · exact EmbeddedArc.not_subset_range (hγ j).1 hb.isSimpleClosedCurve h

end General

section Closed

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [T2Space F] in
/-- Over disjoint smooth simple closed curves, none of which bounds a disc, stands a flat tangle
without ends. -/
theorem exists_isFlat_loops (o : Manifold.Orientation (𝓡∂ 2) F) {n : ℕ} {γ : Fin n → ℝ → F}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ i)) (hp : ∀ i t, γ i (t + 1) = γ i t)
    (hi : ∀ i t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t))
    (hs : ∀ i t t', γ i t = γ i t' → ∃ k : ℤ, t' = t + k)
    (hint : ∀ i t, (𝓡∂ 2).IsInteriorPoint (γ i t))
    (hd : Pairwise (Function.onFun Disjoint fun i => range (γ i)))
    (hb : ∀ K ⊆ ⋃ i, range (γ i), ¬ Surface.BoundsDisk K) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) F, IsFlat o T ∧
      T.1 = ((⋃ i, range (γ i)) ×ˢ Icc (-1) 1, fun _ => ∅) ∧
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun i => verticalBand (γ i) (fun _ => 0) 1)
        fun j : Fin 0 => j.elim0 := by
  have h0 : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t ≠ 0 := fun i t h => one_ne_zero (α := ℝ)
    (hi i t ((congrArg (fun L => L (1 : ℝ)) h).trans (map_zero _).symm))
  have hne : ∀ {i j t t'}, γ i t = γ j t' → i = j := fun {i j t t'} h => by
    by_contra hij
    exact disjoint_left.1 (hd hij) (mem_range_self t) (h ▸ mem_range_self t')
  have hB := isBandFamily_verticalBand_const (m := fun _ => 0) (r := fun _ => 1)
    (fun _ => one_pos) hγ hp h0 hs (fun i j hij ⟨t, t', h⟩ => absurd (hne h) hij) hint
  have hset : bandSet (fun i => verticalBand (γ i) (fun _ => 0) 1) =
      (⋃ i, range (γ i)) ×ˢ Icc (-1) 1 := by
    rw [bandSet_verticalBand_const_const γ 0 one_pos]
    simp
  have hkey : ∀ {i j} {t t' : ℝ}, t ∈ Ico (0 : ℝ) 1 → t' ∈ Ico (0 : ℝ) 1 → γ i t = γ j t' →
      (i, t) = (j, t') := fun {i j t t'} ht ht' h => by
    obtain rfl := hne h
    obtain ⟨k, rfl⟩ := hs i t t' h
    have h1 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
    have h2 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
    obtain rfl : k = 0 := by
      norm_cast at h1 h2
      omega
    simp
  refine ⟨linkTangle _ ℤˣ hB, ⟨⟨n, 0, _, fun j => j.elim0, fun j => j.elim0,
    RibbonGrid.isDiagramPosition_closedBands _ γ (isTangleParam_of_isBandFamily hB _)
      (fun _ _ _ _ => rfl) ?_ ?_ ?_, ?_⟩, ?_, ?_, ?_⟩, Prod.ext hset rfl,
    isTangleParam_of_isBandFamily hB _⟩
  · intro i t ht h
    rw [mfderivWithin_eq_mfderiv ((uniqueDiffOn_Icc zero_lt_one) t
      (Ico_subset_Icc_self ht)).uniqueMDiffWithinAt ((hγ i).mdifferentiableAt (by simp))] at h
    exact h0 i t (ContinuousLinearMap.ext_ring h)
  · exact finite_empty.subset fun z ⟨i, j, t, ht, t', ht', hn, hz, hz'⟩ =>
      hn (hkey ht ht' (hz.trans hz'.symm))
  · exact fun i j t ht t' ht' hn h => absurd (hkey ht ht' h) hn
  · exact Prod.ext (bandSystemSet_fin_zero_right _ _).symm
      (funext fun l => (bandEnds_fin_zero _ _ l).symm)
  · refine eq_empty_of_forall_notMem ?_
    rintro z ⟨h₁, h, h₂, hlt, hlt', m₁, hn, m₂⟩
    change (z, h₁) ∈ bandSet _ at m₁
    change (z, h) ∉ bandSet _ at hn
    change (z, h₂) ∈ bandSet _ at m₂
    rw [hset] at m₁ hn m₂
    exact hn ⟨m₁.1, m₁.2.1.trans hlt.le, hlt'.le.trans m₂.2.2⟩
  · refine fun D hD => hb D fun z hz => ?_
    obtain ⟨p, hp, rfl⟩ := hD hz
    exact (hset.subset hp).1
  · rintro p hp - - ⟨ψ, hψ, x, -, -, -, hx, -, -, hxp, -⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 (hset.subset hp).1
    exact absurd (hxp ▸ (hψ.2.2.2 x).2 hx : p.1 ∈ (𝓡∂ 2).boundary F)
      (ht ▸ (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint i t))

/-- **Closed multicurves.**  Over a smooth multicurve of a surface, in the sense of links in the
surface without trivial components, stands a flat tangle without ends. -/
theorem exists_isFlat_of_isSmoothMulticurve (o : Manifold.Orientation (𝓡∂ 2) F) {C : Set F}
    (hC : Surface.IsSmoothMulticurve C) (hb : ∀ K ⊆ C, ¬ Surface.BoundsDisk K) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) F, IsFlat o T ∧ T.1 = (C ×ˢ Icc (-1) 1, fun _ => ∅) := by
  obtain ⟨n, K, hK, hd, rfl⟩ := hC
  choose γ hγ hp hi hs hint hr using fun i => (hK i).1
  obtain rfl : (fun i => range (γ i)) = K := funext hr
  obtain ⟨T, hT, e, -⟩ := exists_isFlat_loops o hγ hp hi hs hint hd hb
  exact ⟨T, hT, e⟩

/-- **Multicurves without marked points.**  Over every multicurve of a surface without marked points
stands a flat tangle without ends. -/
theorem exists_isFlat_of_multicurve (o : Manifold.Orientation (𝓡∂ 2) F)
    (D : Skein.Multicurve (∅ : Set F)) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) F, IsFlat o T ∧
      T.1 = (D.carrier ×ˢ Icc (-1) 1, fun _ => ∅) := by
  have h0 : D.carrier ∩ (𝓡∂ 2).boundary F = ∅ := eq_empty_of_forall_notMem fun p hp =>
    (D.end_mem p hp.1 hp.2).2.choose_spec.1
  have h1 := SharedLemmasB.isSmoothRelMulticurve_carrier D.isMulticurve
  rw [h0] at h1
  obtain ⟨n, m, c, γ, hc, -, hd, -, -, hC, hP⟩ := h1
  have hm : IsEmpty (Fin m) := ⟨fun j => (hP.ge ⟨j, Or.inl rfl⟩).elim⟩
  rw [iUnion_of_empty fun j => γ j '' Icc 0 1, union_empty] at hC
  have hs (i) : Surface.IsSimpleClosedCurve (c i) := (hc i).1.isSimpleClosedCurve
  refine exists_isFlat_of_isSmoothMulticurve o ⟨n, c, hc, hd, hC⟩ fun K hK hb => ?_
  obtain ⟨f, hf, hfK⟩ := hb.isSimpleClosedCurve
  obtain ⟨i, hi⟩ := TangleB.exists_subset_of_isPreconnected (C := c)
    (hfK ▸ isPreconnected_range hf.continuous) (hfK ▸ range_nonempty f)
    (fun i => (Surface.IsSimpleClosedCurve.isCompact (hs i)).isClosed) hd (hC ▸ hK)
  have := Surface.Annulus.eq_of_subset (hs i) hb.isSimpleClosedCurve hi
  subst this
  exact (hc i).2 ((Checks.boundsSmoothDisk_iff_isContractibleCurve (hc i).1).2
    (Checks.boundsDisk_iff_isContractibleCurve.1 hb))

/-- The multicurves of a surface without marked points, in the sense of link diagrams without
crossings and contractible loops, are multicurves. -/
theorem exists_carrier_eq_of_multicurve {U : TopologicalSpace.Opens F}
    (o : Manifold.Orientation (𝓡∂ 2) U) (D : Skein.Multicurve (∅ : Set U)) :
    ∃ X : FlatMulticurve o, X.carrier = D.carrier := by
  obtain ⟨T, hT, e⟩ := exists_isFlat_of_multicurve o D
  have he (l) : T.1.2 l = ∅ := congrFun (congrArg Prod.snd e) l
  exact ⟨⟨_, T, ⟨he _, fun p hp => ((he 1).subset hp).elim⟩, hT, rfl⟩,
    (congrArg (Prod.fst '' ·) (congrArg Prod.fst e)).trans
      (fst_image_prod _ (nonempty_Icc.2 (by norm_num)))⟩

/-- **Isotopy of surfaces.**  Closed multicurves which an isotopy of the surface carries to each
other are isotopic. -/
theorem exists_isIsotopic_of_smoothIsotopic {U : TopologicalSpace.Opens F}
    (o : Manifold.Orientation (𝓡∂ 2) U) {C D : Set U} (hC : Surface.IsSmoothMulticurve C)
    (hb : ∀ K ⊆ C, ¬ Surface.BoundsDisk K) (h : Surface.SmoothIsotopic C D) :
    ∃ X Y : FlatMulticurve o, X.carrier = C ∧ Y.carrier = D ∧ X.IsIsotopic Y := by
  obtain ⟨n, K, hK, hd, rfl⟩ := hC
  choose γ hγ hp hi hs hint hr using fun i => (hK i).1
  obtain rfl : (fun i => range (γ i)) = K := funext hr
  obtain ⟨Φ, h1, h0, rfl⟩ := h
  let φ (u : ℝ) : U ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ U := SurfaceDiagram.timeDiffeo Φ h1 u
  have hφ (u) : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) (φ u) := (φ u).contMDiff.mdifferentiable (by simp)
  have hφ' (u) : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) (φ u).symm :=
    (φ u).symm.contMDiff.mdifferentiable (by simp)
  have himg (u) : ⋃ i, range (fun t => φ u (γ i t)) = φ u '' ⋃ i, range (γ i) := by
    rw [image_iUnion]
    exact iUnion_congr fun i => range_comp (φ u) (γ i)
  have key (u) := exists_isFlat_loops o (γ := fun i t => φ u (γ i t))
    (fun i => (φ u).contMDiff.comp (hγ i)) (fun i t => congrArg (φ u) (hp i t))
    (fun i t => by
      have h : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => φ u (γ i t)) t = _ :=
        mfderiv_comp t (hφ u (γ i t)) ((hγ i).mdifferentiableAt (by simp))
      rw [h]
      exact (injective_mfderiv_of_leftInverse (hφ u _) (hφ' u _) (φ u).symm_apply_apply).comp
        (hi i t))
    (fun i t t' h => hs i t t' ((φ u).injective h))
    (fun i t => isInteriorPoint_of_rightInverse (hφ u) (hφ' u) (φ u).symm_apply_apply
      (φ u).apply_symm_apply (hint i t))
    (fun i j hij => by
      have := (disjoint_image_iff (φ u).injective).2 (hd hij)
      rwa [← range_comp, ← range_comp] at this)
    (fun K hK hKb => hb _ (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨z, hz, rfl⟩ := (himg u).subset (hK hy)
      exact ((φ u).symm_apply_apply z).symm ▸ hz) (hKb.image (φ u).symm.toHomeomorph.isEmbedding))
  choose T hT eT hparam using key
  have hends (u l) : (T u).1.2 l = ∅ := congrFun (congrArg Prod.snd (eT u)) l
  let Z (u : ℝ) : FlatMulticurve o :=
    ⟨_, T u, ⟨hends u _, fun p hp => ((hends u 1).subset hp).elim⟩, hT u, rfl⟩
  have hZ (u) : (Z u).carrier = φ u '' ⋃ i, range (γ i) :=
    (congrArg (Prod.fst '' ·) (congrArg Prod.fst (eT u))).trans
      ((fst_image_prod _ (nonempty_Icc.2 (by norm_num))).trans (himg u))
  refine ⟨Z 0, Z 1, ?_, hZ 1, n, 0, fun u i => verticalBand (fun t => φ u (γ i t)) (fun _ => 0) 1,
    fun _ j => j.elim0, Z, T, ⟨fun i => ?_, fun j => j.elim0⟩, fun u _ => ⟨hparam u, ?_,
      ⟨hends u _, fun p hp => ((hends u 1).subset hp).elim⟩, hT u, rfl⟩, rfl, rfl⟩
  · exact (hZ 0).trans ((image_congr fun p _ => congrArg Prod.snd (h0 p)).trans (image_id' _))
  · refine (contMDiff_snd.comp (Φ.contMDiff.comp (contDiff_fst.contMDiff.prodMk
      ((hγ i).comp (contDiff_fst.comp contDiff_snd).contMDiff)))).prodMk (ContDiff.contMDiff ?_)
    fun_prop
  · refine (eT u).trans (Prod.ext ?_ (funext fun l =>
      (bandEnds_fin_zero (fun j => j.elim0) (fun _ _ => (1 : ℤˣ)) l).symm))
    refine Eq.trans ?_ (bandSystemSet_fin_zero_right _ _).symm
    rw [bandSet_verticalBand_const_const _ 0 one_pos]
    simp

end Closed

/-- **A loop.**  A flat tangle of the torus need not be empty. -/
theorem exists_isFlat_torus :
    ∃ T : StatedSurfaceTangle ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
      IsFlat Surface.torusOrientation T ∧ T.1.1.Nonempty := by
  obtain ⟨D, -, -, hD, ⟨D', e, hd, hs, -⟩, -⟩ :=
    SimpleIncreasingClassesSanity.mk_torusLoop_mem fun _ => 1
  refine ⟨D'.1, isFlat_of_isSimpleTangleDiagram hd hs, nonempty_iff_ne_empty.2 fun h => ?_⟩
  have h0 := (PositiveDiagram.Class.iff_of_mk_eq (P := fun D => D.1.1.1 = ∅)
    (fun _ _ h => h.bands_eq_empty_iff) e).1 h
  rw [h0, image_empty] at hD
  exact (range_nonempty _).ne_empty hD.symm

section HalfPlane

variable {h₀ h₁ : ℝ}

/-- **The order of the ends.**  The U-turn of the half-plane, an arc parallel to the boundary, is
flat if and only if the end which comes first along the boundary is the lower one. -/
theorem isFlat_uTurn_iff (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ) :
    IsFlat halfPlaneOrientation (uTurnTangle h₀ h₁ hh ε₀ ε₁) ↔ h₁ < h₀ := by
  have : T2Space (EuclideanHalfSpace 2) := IsEmbedding.subtypeVal.t2Space
  refine ⟨fun h => (MullerBasisSanity.isPositivelyOrdered_uTurn_iff h₀ h₁ hh ε₀ ε₁).1 h.2.2.2,
    fun h => ?_⟩
  obtain ⟨hp, hd, hC⟩ := EmbeddedArc.isInDiagramPosition_arcTangle (isTangleParam_uTurn hh)
    (contMDiffOn_arch contDiff_id).continuousOn
    (fun t ht => mfderivWithin_arch_ne_zero contDiff_id ht (Or.inr (by simp)))
    injective_arch_id.injOn ε₀ ε₁
  exact ⟨hp, hd, hC, (MullerBasisSanity.isPositivelyOrdered_uTurn_iff h₀ h₁ hh ε₀ ε₁).2 h⟩

/-- **A trivial loop.**  The vertical ribbon over a round loop of the half-plane is not flat. -/
theorem not_isFlat_roundLoop : ¬ IsFlat halfPlaneOrientation (roundLoop ℤˣ) := by
  have : T2Space (EuclideanHalfSpace 2) := IsEmbedding.subtypeVal.t2Space
  intro h
  let f : Metric.closedBall (0 : ℂ) 1 → EuclideanHalfSpace 2 := fun z =>
    HalfPlaneBand.pt (Real.exp (3 / 2 * (z : ℂ).re)) (3 / 2 * (z : ℂ).im)
  have h0 : ∀ z, (f z).1 0 = Real.exp (3 / 2 * (z : ℂ).re) := fun z => by
    rw [HalfPlaneBand.pt_val_zero, max_eq_left (Real.exp_pos _).le]
  have h1 : ∀ z, (f z).1 1 = 3 / 2 * (z : ℂ).im := fun z => HalfPlaneBand.pt_val_one _ _
  have hf : Continuous f := by
    refine IsInducing.subtypeVal.continuous_iff.2 ?_
    simp only [Function.comp_def, f, HalfPlaneBand.pt_val]
    fun_prop
  have hi : Function.Injective f := fun z w e => Subtype.ext (Complex.ext
    (by
      have := (h0 z).symm.trans ((congrArg (fun x => x.1 0) e).trans (h0 w))
      linarith [Real.exp_injective this])
    (by
      have := (h1 z).symm.trans ((congrArg (fun x => x.1 1) e).trans (h1 w))
      linarith))
  refine h.2.2.1 _ ?_ ⟨f, (hf.isClosedEmbedding hi).isEmbedding, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(f z, 0), ?_, rfl⟩
  change _ ∈ roundLoopDiagram.1.1.1
  rw [roundLoopDiagram_bands]
  refine ⟨3 / 2 * (z : ℂ).re, 3 / 2 * (z : ℂ).im, ?_, h0 z, h1 z, by norm_num⟩
  have : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, show ‖(z : ℂ)‖ = 1 from hz, one_pow]
  linear_combination 9 / 4 * this

end HalfPlane

/-- **A crossing.**  Two crossing arcs of the bigon are not flat. -/
theorem not_isFlat_crossDiagram (σ : Fin 2 → Bool → ℤˣ) :
    ¬ IsFlat Bigon.orientation (Bigon.crossDiagram σ).1 := fun h =>
  ((Bigon.isCrossedTangle_crossDiagram σ).doublePoints_nonempty (Bigon.crossDiagram σ).2.1).ne_empty
    h.2.1

section Multicurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {U : TopologicalSpace.Opens S} {o : Manifold.Orientation I U}

/-- **States.**  A link that a multicurve represents has no end with the state `-`. -/
theorem ends_neg {X : FlatMulticurve o} {T : StatedSurfaceTangle I U} (h : X.Represents T) :
    T.1.2 (-1) = ∅ :=
  h.1.1

/-- On a surface without marked points the links have no ends. -/
theorem ends_eq_empty {T : StatedSurfaceTangle I (⊤ : TopologicalSpace.Opens S)}
    (h : Export.IsMarkedSurfaceLink T) (l : ℤˣ) : T.1.2 l = ∅ := by
  obtain rfl | rfl := Int.units_eq_one_or l
  · refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨y, -, hy⟩ := h.2 p hp
    exact hy trivial
  · exact h.1

/-- **No marked points.**  On a surface without marked points the multicurves do not meet the
boundary. -/
theorem disjoint_boundary {o : Manifold.Orientation I (⊤ : TopologicalSpace.Opens S)}
    (X : FlatMulticurve o) : Disjoint X.carrier (I.boundary _) := by
  obtain ⟨_, T, hT, -, rfl⟩ := X
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hb
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  have hall := h.setOf_exists_mem_bandEnds σ
  rw [← he, ← hB] at hall
  obtain ⟨l, hl⟩ := hall.ge ⟨hp, KRel.mem_boundary_prod_line_iff.2 hb⟩
  exact (ends_eq_empty hT l).subset hl

/-- The empty set is a multicurve. -/
theorem exists_empty (o : Manifold.Orientation I U) : ∃ X : FlatMulticurve o, X.carrier = ∅ :=
  ⟨⟨_, StatedTangle.empty I (I.boundary U) ℤˣ, ⟨rfl, fun _ hp => hp.elim⟩, isFlat_empty o, rfl⟩,
    image_empty _⟩

/-- A parametrisation of a flat link by bands, all of whose ends have the state `+`. -/
theorem exists_isDiagramPosition {X : FlatMulticurve o} {T : StatedSurfaceTangle I U}
    (hT : X.Represents T) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → U × ℝ) (a : Fin m → ℝ × ℝ → U × ℝ),
      IsDiagramPosition I (I.boundary U) c a ∧
        T.1 = (bandSystemSet c a, bandEnds a fun _ _ => 1) := by
  obtain ⟨n, m, c, a, σ, h, e⟩ := hT.2.1.1
  obtain rfl : σ = fun _ _ => 1 := by
    funext j b
    by_contra hne
    have : (bandEnds a σ (-1)).Nonempty := (PositiveDiagram.bandEnds_nonempty_iff a σ (-1)).2
      ⟨(j, b), (Int.units_eq_one_or _).resolve_left hne⟩
    exact this.ne_empty ((congrFun (congrArg Prod.snd e) (-1)).symm.trans (ends_neg hT))
  exact ⟨n, m, c, a, h, e⟩

/-- **Heights.**  A multicurve that represents a link represents the link lifted by the height `k`
too. -/
theorem exists_represents_lift {X : FlatMulticurve o} {T : StatedSurfaceTangle I U}
    (hT : X.Represents T) (k : ℝ) : ∃ T' : StatedSurfaceTangle I U,
      T'.1.1 = (fun p => (p.1, p.2 + k)) '' T.1.1 ∧ X.Represents T' := by
  obtain ⟨n, m, c, a, h, e⟩ := exists_isDiagramPosition hT
  have e1 : T.1.1 = bandSystemSet c a := congrArg Prod.fst e
  have e2 : T.1.2 = bandEnds a fun _ _ => 1 := congrArg Prod.snd e
  have hset : bandSystemSet (fun i x => ((c i x).1, (c i x).2 + k))
      (fun j x => ((a j x).1, (a j x).2 + k)) = (fun p => (p.1, p.2 + k)) '' T.1.1 :=
    e1 ▸ TangleStack.bandSystemSet_comp (fun p : U × ℝ => (p.1, p.2 + k)) c a
  have hmem {z : U} {y : ℝ} : (z, y) ∈ bandSystemSet (fun i x => ((c i x).1, (c i x).2 + k))
      (fun j x => ((a j x).1, (a j x).2 + k)) ↔ (z, y - k) ∈ T.1.1 := by
    rw [hset]
    exact ⟨by rintro ⟨p, hp, rfl, rfl⟩; simpa using hp, fun hp => ⟨_, hp, by simp⟩⟩
  have hpos : IsDiagramPosition I (I.boundary U) (fun i x => ((c i x).1, (c i x).2 + k))
      fun j x => ((a j x).1, (a j x).2 + k) :=
    h.comp_heightChange (f := fun p => p.2 + k) (contMDiff_snd.add contMDiff_const)
      (fun z t => by simp) fun p hp q hq hpb hqb hpq hr => h.1.2.2.2 p hp q hq
        (KRel.mem_boundary_prod_line_iff.2 hpb) (KRel.mem_boundary_prod_line_iff.2 hqb) hpq
        (add_right_cancel hr)
  refine ⟨⟨(_, _), _, _, _, _, fun _ _ => 1, hpos.1, rfl, rfl⟩, hset, ⟨?_, ?_⟩,
    ⟨⟨_, _, _, _, fun _ _ => 1, hpos, rfl⟩, ?_, ?_, ?_⟩, ?_⟩
  · refine eq_empty_of_forall_notMem ?_
    rintro p ⟨j, s, -, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> exact absurd (show (1 : ℤˣ) = -1 from h) (by decide)
  · rintro p ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact hT.1.2 (a j (0, s)) (e2 ▸ ⟨j, s, hs, Or.inl ⟨rfl, rfl⟩⟩)
    · exact hT.1.2 (a j (1, s)) (e2 ▸ ⟨j, s, hs, Or.inr ⟨rfl, rfl⟩⟩)
  · refine eq_empty_of_forall_notMem ?_
    rintro z ⟨h₁, h, h₂, hlt, hlt', m₁, hn, m₂⟩
    exact hT.2.1.2.1.subset (⟨h₁ - k, h - k, h₂ - k, by linarith, by linarith,
      hmem.1 m₁, fun hh => hn (hmem.2 hh), hmem.1 m₂⟩ : z ∈ T.doublePoints)
  · refine fun C hC => hT.2.1.2.2.1 C fun z hz => ?_
    obtain ⟨⟨z, y⟩, hp, rfl⟩ := hC hz
    exact ⟨_, hmem.1 hp, rfl⟩
  · intro p hp q hq hpq
    have := hT.2.1.2.2.2 _ (hmem.1 hp) _ (hmem.1 hq) hpq
    linarith
  · exact ((congrArg (Prod.fst '' ·) hset).trans (image_image _ _ _)).trans hT.2.2

/-- A link is represented by one multicurve at most. -/
theorem eq_of_represents {X Y : FlatMulticurve o} {T : StatedSurfaceTangle I U}
    (hX : X.Represents T) (hY : Y.Represents T) : X = Y :=
  FlatMulticurve.ext (hX.2.2.symm.trans hY.2.2)

/-- Every multicurve is isotopic to itself. -/
theorem isIsotopic_refl (X : FlatMulticurve o) : X.IsIsotopic X := by
  obtain ⟨T, hT⟩ := X.exists_isFlat
  obtain ⟨n, m, c, a, h, e⟩ := exists_isDiagramPosition (X := X) hT
  exact ⟨n, m, fun _ => c, fun _ => a, fun _ => X, fun _ => T,
    HalfPlaneBand.isSmoothBandDeformation_const (fun i => h.1.1.1.1 i) h.1.1.2.1,
    fun _ _ => ⟨h.1, e, hT⟩, rfl, rfl⟩

/-- **The empty multicurve** is isotopic to itself only. -/
theorem eq_empty_of_isIsotopic {X Y : FlatMulticurve o} (h : X.IsIsotopic Y) :
    X.carrier = ∅ ↔ Y.carrier = ∅ := by
  obtain ⟨n, m, c, a, Z, T, -, hZ, rfl, rfl⟩ := h
  obtain ⟨-, e, h⟩ := hZ 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨-, e', h'⟩ := hZ 1 (right_mem_Icc.2 zero_le_one)
  rw [← h.2.2, ← h'.2.2, image_eq_empty, image_eq_empty, e, e']
  exact (HalfPlaneBand.bandSystemSet_eq_empty_iff _ _).trans
    (HalfPlaneBand.bandSystemSet_eq_empty_iff _ _).symm

/-- Isotopic multicurves represent isotopic links. -/
theorem exists_isotopic_of_isIsotopic {X Y : FlatMulticurve o} (h : X.IsIsotopic Y) :
    ∃ T T' : StatedSurfaceTangle I U, X.Represents T ∧ Y.Represents T' ∧ T.IsotopicB T' := by
  obtain ⟨n, m, c, a, Z, T, hs, hZ, rfl, rfl⟩ := h
  obtain ⟨-, e, h⟩ := hZ 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨-, e', h'⟩ := hZ 1 (right_mem_Icc.2 zero_le_one)
  exact ⟨T 0, T 1, h, h', n, m, c, a, fun _ _ => 1, hs, fun u hu => (hZ u hu).1, e, e'⟩

end Multicurves

/-- **The half-plane.**  Without marked points its only multicurve is the empty one: there are no
arcs, and every loop bounds a disc. -/
theorem eq_empty_halfPlane
    (o : Manifold.Orientation (𝓡∂ 2) (⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 2)))
    (X : FlatMulticurve o) : X.carrier = ∅ := by
  obtain ⟨_, T, hl, hf, rfl⟩ := X
  rw [image_eq_empty]
  have : T2Space (EuclideanHalfSpace 2) := IsEmbedding.subtypeVal.t2Space
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} := fun x hx y hy a b ha hb _ =>
    add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have : ContractibleSpace (EuclideanHalfSpace 2) := hconv.contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 2)) :=
    (Homeomorph.Set.univ _).contractibleSpace
  obtain ⟨n, m, c, a, σ, h, e⟩ := hf.1
  have e1 : T.1.1 = bandSystemSet c a := congrArg Prod.fst e
  refine eq_empty_of_forall_notMem fun p hp => ?_
  rw [e1] at hp
  rcases hp with ⟨i, -⟩ | hp
  · have hcore : ∀ t, (c i (t, 0)).1 ∈ Prod.fst '' T.1.1 := fun t =>
      ⟨_, e1 ▸ Or.inl ⟨i, t, 0, by simp, rfl⟩, rfl⟩
    have hS : Surface.IsSimpleClosedCurve (range fun t => (c i (t, 0)).1) := by
      refine EmbeddedArc.isSimpleClosedCurve_range
        (continuous_fst.comp ((h.1.1.1.1 i).continuous.comp (by fun_prop)))
        (fun t => congrArg Prod.fst (h.1.1.1.2.1 i t 0)) fun s hs t ht hst => ?_
      by_contra hne
      have hd : (c i (s, 0)).1 ∈ T.doublePoints := by
        rw [h.doublePoints_eq e1]
        exact ⟨Sum.inl i, Sum.inl i, s, hs, t, ht, fun hh => hne (Prod.ext_iff.1 hh).2, rfl,
          hst.symm⟩
      exact (hf.2.1.subset hd).elim
    obtain ⟨γ, hγ, hr⟩ := hS
    let g : C(Circle, (⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 2))) := ⟨γ, hγ.continuous⟩
    exact hf.2.2.1 _ (range_subset_iff.2 hcore) (Checks.boundsDisk_iff_isContractibleCurve.2
      ⟨g, hγ, hr, g.id_comp ▸ (id_nullhomotopic _).comp_left g⟩)
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    have : (bandEnds a σ (σ j false)).Nonempty :=
      (PositiveDiagram.bandEnds_nonempty_iff a σ _).2 ⟨(j, false), rfl⟩
    exact this.ne_empty ((congrFun (congrArg Prod.snd e) _).symm.trans (ends_eq_empty hl _))

section MarkedHalfPlane

variable (o : Manifold.Orientation (𝓡∂ 2) MarkedHalfPlane.opens)

/-- **An arc.**  In the half-plane with two marked points the U-turn slid off them is a
multicurve. -/
theorem exists_uTurn :
    ∃ X : FlatMulticurve o, X.carrier = Prod.fst '' (Export.ShiftedUTurn.lifted 1).1.1 := by
  have : T2Space (EuclideanHalfSpace 2) := IsEmbedding.subtypeVal.t2Space
  obtain ⟨hp, hd, hC⟩ := EmbeddedArc.isInDiagramPosition_arcTangle
    Export.ShiftedUTurn.isTangleParam_shift Export.ShiftedUTurn.contMDiffOn_shift.continuousOn
    (fun t ht => Export.ShiftedUTurn.mfderivWithin_shift_ne_zero ht)
    Export.ShiftedUTurn.injOn_shift (1 : ℤˣ) 1
  exact ⟨⟨_, _, Export.MarkedSurfaceLinkSanity.isMarkedSurfaceLink_lifted,
    ⟨hp, hd, hC, Export.ShiftedUTurn.isPositivelyOrdered_lifted 1 o⟩, rfl⟩, rfl⟩

/-- With the state `-` on its ends it is represented by no multicurve. -/
theorem not_represents_uTurn (X : FlatMulticurve o) :
    ¬ X.Represents (Export.ShiftedUTurn.lifted (-1)) :=
  fun h => Export.ShiftedUTurn.not_isPlusStated_lifted h.1.1

/-- The U-turn is not isotopic to the empty multicurve. -/
theorem not_isIsotopic_uTurn (X Y : FlatMulticurve o) (hX : X.carrier = ∅)
    (hY : Y.carrier = Prod.fst '' (Export.ShiftedUTurn.lifted 1).1.1) : ¬ X.IsIsotopic Y := by
  intro h
  have := (eq_empty_of_isIsotopic h).1 hX
  rw [hY, image_eq_empty, Export.ShiftedUTurn.lifted, arcTangle_bands, image_eq_empty] at this
  exact (this.subset (⟨by norm_num, by norm_num⟩ : ((0 : ℝ), (0 : ℝ)) ∈ bandRect)).elim

end MarkedHalfPlane

end Published2.FlatMulticurveSanity
