import Canon.Other.Proofs.Lemmas.Skein.Finiteness.LevelResolution
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.MiddleLevel
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ModelBandGraph
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ModelStar
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.RegularLevels
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProducts

/-!
# Links of bounded variation and weights of diagrams

A link of the thickened middle surface of a graph model along which the test functions of the
middle parts vary boundedly crosses some levels in the middle parts proportionally often. Resolving
its crossings away from these levels leaves products of simple closed curves crossing the levels
transversally and no more often. So if such a curve is a combination of diagrams with proportionally
many chords, then so is the link.
-/

noncomputable section

open Set Function Filter Asymptotics
open scoped Manifold ContDiff Topology

namespace Canon

/-- A plane curve with non-zero velocity that runs, near a time, inside any short arc of a graph
over the first coordinate has non-zero first speed there. -/
lemma deriv_apply_ne_zero_of_eventually_mem_image {K G : ℝ → EuclideanSpace ℝ (Fin 2)} {u₀ t₀ : ℝ}
    (hK : DifferentiableAt ℝ K u₀) (hK₀ : deriv (fun u => K u 0) u₀ ≠ 0)
    (hG : DifferentiableAt ℝ G t₀) (hG₀ : deriv G t₀ ≠ 0) (h₀ : G t₀ = K u₀)
    (hmem : ∀ U ∈ 𝓝 u₀, ∀ᶠ s in 𝓝 t₀, G s ∈ K '' U) :
    deriv (fun s => G s 0) t₀ ≠ 0 := by
  intro hz
  have hrev : (fun u => u - u₀) =O[𝓝 u₀] fun u => K u 0 - K u₀ 0 :=
    ((differentiableAt_of_deriv_ne_zero hK₀).hasDerivAt.isTheta_sub hK₀).isBigO_symm.comp_tendsto
      (k := fun u => (u, u₀)) (tendsto_id.prodMk tendsto_const_pure)
  obtain ⟨C, hC⟩ := (hK.hasDerivAt.isBigO_sub.trans hrev).bound
  have hbig : (fun s => G s - G t₀) =O[𝓝 t₀] fun s => G s 0 - G t₀ 0 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hmem _ hC] with s hs
    obtain ⟨u, hu, hus⟩ := hs
    rw [← hus, h₀]
    exact hu
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t₀
    hG.hasDerivAt).differentiableAt.hasDerivAt
  rw [show (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ G = fun s => G s 0 from rfl, hz,
    hasDerivAt_iff_isLittleO] at h
  simp only [smul_zero, sub_zero] at h
  refine hG₀ (HasDerivAt.deriv (hasDerivAt_iff_isLittleO.2 ?_))
  simpa only [smul_zero, sub_zero] using hbig.trans_isLittleO h

namespace FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F]

/-- Near a point of the shadow that is no crossing, the shadow is that of any interval around its
time. -/
lemma eventually_mem_shadow_image (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    {j : Fin L.numComponents} {u₀ : ℝ}
    (hx : (L.curve j u₀).1 ∉ L.shadowCrossings (Prod.fst : F × openUnitInterval → F))
    {U : Set ℝ} (hU : U ∈ 𝓝 u₀) :
    ∀ᶠ y in 𝓝 (L.curve j u₀).1,
      y ∈ Prod.fst '' L.image → y ∈ (fun u => (L.curve j u).1) '' U := by
  classical
  obtain ⟨V, hVU, hV, hu₀⟩ := mem_nhds_iff.1 hU
  set T : Set F := ⋃ i, (fun u => (L.curve i u).1) ''
    (Icc (u₀ - 1 / 2) (u₀ + 1 / 2) \ if i = j then V else ∅)
  have hT : IsClosed T := by
    refine (isCompact_iUnion fun i => (IsCompact.diff isCompact_Icc ?_).image
      (contMDiff_fst.comp (L.contMDiff_curve i)).continuous).isClosed
    split
    exacts [hV, isOpen_empty]
  have hxT : (L.curve j u₀).1 ∉ T := by
    intro h
    obtain ⟨i, u, ⟨hu, huV⟩, hux⟩ := mem_iUnion.1 h
    have heq : L.curve j u₀ = L.curve i u := by
      by_contra hne
      exact hx ⟨_, FramedLink.mem_image_iff.2 ⟨j, u₀, rfl⟩, _,
        FramedLink.mem_image_iff.2 ⟨i, u, rfl⟩, hne, rfl, hux⟩
    obtain ⟨rfl, m, hm⟩ := L.isFramedLinkBand.injective j i u₀ u heq
    obtain rfl : m = 0 := by
      have h₁ : |(m : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
      rwa [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h₁
    simp only [Int.cast_zero, add_zero] at hm
    simp only [if_true] at huV
    exact huV (hm ▸ hu₀)
  filter_upwards [hT.isOpen_compl.mem_nhds hxT] with y hy hyim
  obtain ⟨_, hz, rfl⟩ := hyim
  obtain ⟨i, u, rfl⟩ := FramedLink.mem_image_iff.1 hz
  set u' := Int.fract (u - (u₀ - 1 / 2)) + (u₀ - 1 / 2)
  have hper : L.curve i u' = L.curve i u := by
    have := Periodic.int_mul (L.periodic_curve i) ⌊u - (u₀ - 1 / 2)⌋ u'
    rw [mul_one, show u' + ⌊u - (u₀ - 1 / 2)⌋ = u by simp only [u', Int.fract]; ring] at this
    exact this.symm
  have hu' : u' ∈ Icc (u₀ - 1 / 2) (u₀ + 1 / 2) :=
    ⟨by simp only [u']; linarith [Int.fract_nonneg (u - (u₀ - 1 / 2))],
      by simp only [u']; linarith [Int.fract_lt_one (u - (u₀ - 1 / 2))]⟩
  by_contra hn
  refine hy (mem_iUnion.2 ⟨i, u', ⟨hu', ?_⟩, by simp only [hper]⟩)
  split
  · subst i
    exact fun hV' => hn ⟨u', hVU hV', by simp only [hper]⟩
  · exact notMem_empty _

end FramedLink

namespace Skein.GraphModel

open BandModel (Plane weightSpan)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o)

/-- The levels in the middle parts are the union of their slices. -/
theorem levelSet_eq_iUnion_middleSlice {c : Γ.Edge → ℝ} (hc : ∀ e, |c e| < 1 / 2) :
    Γ.levelSet c = ⋃ e, Γ.middleSlice e (c e) := by
  refine subset_antisymm (iUnion_mono fun e => ?_) (iUnion_mono fun e => fun x hx => ?_)
  · rintro _ ⟨p, ⟨hp, hpc⟩, rfl⟩
    refine ⟨liftPlane p 0, ⟨Γ.liftPlane_mem_closedSlab hp (h := 0) (by simp), ?_⟩, ?_⟩
    · simpa [liftPlane_apply] using hpc
    · rw [Γ.val_pieceAt hp]
      rfl
  · obtain ⟨⟨q, hq⟩, rfl, hqc⟩ := Γ.exists_pieceIncl_of_mem_middleSlice (hc e) hx
    exact ⟨q, ⟨hq, hqc⟩, Γ.middleChart_symm hq⟩

variable [T2Space M]

/-- Near a slice, a curve with non-zero velocity inside the shadow of a link crossing the slice
transversally, off the double points, crosses it transversally. -/
lemma deriv_middleChart_ne_zero {e : Γ.Edge} {t : ℝ} (ht : |t| < 1 / 4)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Γ.middleSurface × openUnitInterval))
    (hcr : Disjoint (Γ.middleSlice e t) (L.shadowCrossings Prod.fst))
    {g : Γ.middleSurface × openUnitInterval → ℝ}
    (hg : ∀ (q : Γ.middleDomain (.inr e)) h, |(q : Plane) 0| ≤ 1 / 4 →
      g (Γ.pieceIncl (.inr e) q, h) = (q : Plane) 0)
    (hder : ∀ i x, (L.curve i x).1 ∈ Γ.middleSlice e t → deriv (fun s => g (L.curve i s)) x ≠ 0)
    (γ : SimpleClosedCurve (𝓡 2) Γ.middleSurface) {s₀ : ℝ} (hs₀ : γ s₀ ∈ Γ.middleSlice e t)
    (hmem : ∀ᶠ s in 𝓝 s₀, γ s ∈ Prod.fst '' L.image) :
    deriv (fun s => Γ.middleChart (.inr e) (γ s) 0) s₀ ≠ 0 := by
  obtain ⟨z, hz, hzx⟩ := hmem.self_of_nhds
  obtain ⟨j, u₀, rfl⟩ := FramedLink.mem_image_iff.1 hz
  set χ := Γ.middleChart (.inr e)
  have hsrc : γ s₀ ∈ χ.source := by
    obtain ⟨q, hq, -⟩ := Γ.exists_pieceIncl_of_mem_middleSlice (by linarith) hs₀
    rw [middleChart_source, hq]
    exact mem_range_self _
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Γ.middleSurface :=
    IsManifold.subset_maximalAtlas (mem_range_self _)
  have hdiff : ∀ (c : ℝ → Γ.middleSurface) (a : ℝ), ContMDiff 𝓘(ℝ) (𝓡 2) ∞ c → c a = γ s₀ →
      DifferentiableAt ℝ (fun s => χ (c s)) a := fun c a hc ha =>
    (contMDiffAt_iff_contDiffAt.1 (((contMDiffOn_of_mem_maximalAtlas hχ).contMDiffAt
      (χ.open_source.mem_nhds (ha ▸ hsrc))).comp a (hc a))).differentiableAt (by simp)
  have hLsm : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ fun u => (L.curve j u).1 :=
    contMDiff_fst.comp (L.contMDiff_curve j)
  refine deriv_apply_ne_zero_of_eventually_mem_image
    (K := fun u => χ (L.curve j u).1) (u₀ := u₀) (hdiff _ _ hLsm hzx) ?_
    (hdiff _ _ γ.contMDiff_toFun rfl) (fun h0 => ?_) (by simp only [hzx]) fun U hU => ?_
  · have hev : (fun u => χ (L.curve j u).1 0) =ᶠ[𝓝 u₀] fun u => g (L.curve j u) :=
      (L.contMDiff_curve j).continuous.continuousAt.eventually
        (Γ.eventuallyEq_of_mem_middleSlice (f := fun y => χ y.1 0)
          (fun q h _ => by simp only [χ, middleChart_pieceIncl]) hg ht
          (show (L.curve j u₀).1 ∈ Γ.middleSlice e t from hzx ▸ hs₀))
    rw [hev.deriv_eq]
    exact hder j u₀ (hzx ▸ hs₀)
  · have hev : γ.toFun =ᶠ[𝓝 s₀] χ.symm ∘ fun s => χ (γ s) := by
      filter_upwards [γ.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
        (χ.open_source.mem_nhds hsrc)] with s hs
      exact (χ.left_inv hs).symm
    have hd := hdiff _ _ γ.contMDiff_toFun rfl
    have hsm : MDifferentiableAt (𝓡 2) (𝓡 2) χ.symm (χ (γ s₀)) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffAt
        (χ.open_target.mem_nhds (χ.map_source hsrc))).mdifferentiableAt (by simp)
    have hzero : fderiv ℝ (fun s => χ (γ s)) s₀ 1 = (0 : Plane) :=
      fderiv_apply_one_eq_deriv.trans h0
    refine γ.immersion s₀ ?_
    rw [hev.mfderiv_eq, mfderiv_comp s₀ hsm hd.mdifferentiableAt]
    show mfderiv (𝓡 2) (𝓡 2) χ.symm _ (mfderiv 𝓘(ℝ) (𝓡 2) (fun s => χ (γ s)) s₀ (1 : ℝ)) = 0
    rw [mfderiv_eq_fderiv]
    exact (congrArg (mfderiv (𝓡 2) (𝓡 2) χ.symm _)
      hzero).trans (map_zero _)
  · filter_upwards [hmem, γ.contMDiff_toFun.continuous.continuousAt.eventually
      (hzx ▸ L.eventually_mem_shadow_image (disjoint_left.1 hcr (hzx.symm ▸ hs₀)) hU)]
      with s hs himp
    obtain ⟨u, hu, hus⟩ := himp hs
    exact ⟨u, hu, congrArg χ hus⟩

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- If simple closed curves crossing levels transversally are combinations of diagrams with
proportionally many chords, so are the links of bounded variation. -/
theorem exists_mk_mem_weightSpan {m : ℕ}
    (hcurve : ∀ c : Γ.Edge → ℝ, (∀ e, |c e| ≤ 1) →
      ∀ γ : SimpleClosedCurve (𝓡 2) Γ.middleSurface, (γ.range ∩ Γ.levelSet c).Finite →
      (∀ e t, γ t ∈ Γ.middleRect e → Γ.middleChart (.inr e) (γ t) 0 = c e →
        deriv (fun s => Γ.middleChart (.inr e) (γ s) 0) t ≠ 0) →
      SkeinAlgebra.mk Γ.middleOrientation R A γ.flatLift ∈
        weightSpan Γ.middleOrientation R A Γ.bandGraph (m * (γ.range ∩ Γ.levelSet c).ncard)) :
    ∃ C, ∀ (N : ℕ) (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Γ.middleSurface × openUnitInterval)),
      (∀ e, L.variation (fun x => Γ.middleLevel e (Γ.thickMap x)) ≤ N) →
        SkeinAlgebra.mk Γ.middleOrientation R A L ∈
          weightSpan Γ.middleOrientation R A Γ.bandGraph (C * (N + 1)) := by
  classical
  refine ⟨m * (2 * Fintype.card Γ.Edge), fun N L hL => ?_⟩
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  set g : Γ.Edge → Γ.middleSurface × openUnitInterval → ℝ := fun e x =>
    Γ.middleLevel e (Γ.thickMap x)
  have hg : ∀ e (q : Γ.middleDomain (.inr e)) h, |(q : Plane) 0| ≤ 1 / 4 →
      g e (Γ.pieceIncl (.inr e) q, h) = (q : Plane) 0 := fun e q h hq =>
    Γ.apply_thickMap_pieceIncl (fun p hp h0 => Γ.middleLevel_tube e hp h0) q h hq
  obtain ⟨L₂, t, hiso, hreg, ht, hcr, hcount, hder⟩ := Γ.exists_regular_levels L
    (fun e => (Γ.contMDiff_middleLevel e).comp Γ.contMDiff_thickMap) hg hL
  have ht2 : ∀ e, |t e| < 1 / 2 := fun e => (ht e).trans (by norm_num)
  have hSset := Γ.levelSet_eq_iUnion_middleSlice ht2
  -- a closed neighbourhood of the slices without crossings
  have : LocallyCompactSpace Γ.middleSurface := ChartedSpace.locallyCompactSpace Plane _
  obtain ⟨U, V, hU, hV, hUc, hVS, hUV⟩ : SeparatedNhds
      (L₂.shadowCrossings Prod.fst) (Γ.levelSet t) := by
    refine SeparatedNhds.of_isCompact_isClosed
      (FramedLink.finite_shadowCrossings contMDiff_fst hE hreg).isCompact ?_ ?_
    · rw [hSset]
      exact isClosed_iUnion_of_finite fun e => Γ.isClosed_middleSlice e _
    · rw [hSset]
      exact disjoint_iUnion_right.2 fun e => (hcr e).symm
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ R A hiso]
  refine Submodule.span_le.2 ?_ (SkeinAlgebra.mk_mem_span_crossingless Γ.middleOrientation R A hE
    hU.isClosed_compl L₂ hreg (disjoint_compl_left.mono_right hUc))
  rintro _ ⟨L', ⟨hr', h0', hsame⟩, rfl⟩
  obtain ⟨r, n, σ, γ, hγ, hd, hprod⟩ :=
    SkeinAlgebra.exists_mk_eq_smul_prod_of_crossingless Γ.middleOrientation R A hE hr' h0'
  rw [SetLike.mem_coe, hprod]
  refine Submodule.smul_mem _ r ?_
  -- points of the curves over the levels are points of the shadow of the given link
  have hpts : ∀ i s, γ i s ∈ Uᶜ → γ i s ∈ Prod.fst '' L₂.image := fun i s hs =>
    have h : L'.curve (σ i) s ∈ L'.image ∩ Prod.fst ⁻¹' Uᶜ :=
      ⟨FramedLink.mem_image_iff.2 ⟨_, _, rfl⟩, by simpa [← hγ] using hs⟩
    ⟨_, (hsame ▸ h).1, (hγ i s).symm⟩
  have hVU : V ⊆ Uᶜ := hUV.symm.subset_compl_right
  set S := Prod.fst '' L₂.image ∩ Γ.levelSet t
  have hSfin : S.Finite := by
    simp only [S, hSset, inter_iUnion]
    exact finite_iUnion fun e => (hcount e).1
  have hS : S.ncard ≤ 2 * Fintype.card Γ.Edge * (N + 1) := by
    simp only [S, hSset, inter_iUnion]
    refine (ncard_iUnion_le_of_fintype _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 * (N + 1)) fun e _ => ?_).trans
      (le_of_eq (by simp; ring))
    exact_mod_cast (hcount e).2
  have hsub : ∀ i, (γ i).range ∩ Γ.levelSet t ⊆ S := by
    rintro i _ ⟨⟨s, rfl⟩, hs⟩
    exact ⟨hpts i s (hVU (hVS hs)), hs⟩
  have hw : ∀ i, SkeinAlgebra.mk Γ.middleOrientation R A (γ i).flatLift ∈
      weightSpan Γ.middleOrientation R A Γ.bandGraph
        (m * ((γ i).range ∩ Γ.levelSet t).ncard) := fun i =>
    hcurve t (fun e => (ht e).le.trans (by norm_num)) (γ i) (hSfin.subset (hsub i))
      fun e s hmem hlev => by
        have hslice : γ i s ∈ Γ.middleSlice e (t e) := by
          obtain ⟨p, hp, he⟩ := hmem
          have hps : p 0 = t e := by
            rw [← hlev, ← he]
            exact congrArg (fun q : Plane => q 0)
              ((Γ.middleChart _).right_inv (by rwa [Γ.middleChart_target])).symm
          refine ⟨liftPlane p 0, ⟨Γ.liftPlane_mem_closedSlab hp (h := 0) (by simp),
            by simpa [liftPlane_apply] using hps⟩, ?_⟩
          rw [← he, Γ.val_pieceAt hp]
          rfl
        refine Γ.deriv_middleChart_ne_zero (ht e) L₂ (hcr e) (hg e) (hder e) (γ i) hslice ?_
        filter_upwards [(γ i).contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
          (hV.mem_nhds (hVS (hSset.symm ▸ mem_iUnion_of_mem e hslice)))] with u hu
        exact hpts i u (hVU hu)
  rw [List.ofFn_eq_map]
  refine BandModel.weightSpan_mono ?_ (BandModel.prod_mem_weightSpan Γ.isBandGraph_bandGraph _
    fun i _ => hw i)
  rw [← Fin.sum_univ_def, ← Finset.mul_sum, mul_assoc]
  refine Nat.mul_le_mul_left m ?_
  rw [← finsum_eq_sum_of_fintype, ← ncard_iUnion_of_finite
    (fun i => hSfin.subset (hsub i)) fun i j hij =>
      ((hd hij).mono inter_subset_left inter_subset_left)]
  exact (ncard_le_ncard (iUnion_subset hsub) hSfin).trans hS

end Skein.GraphModel

end Canon
