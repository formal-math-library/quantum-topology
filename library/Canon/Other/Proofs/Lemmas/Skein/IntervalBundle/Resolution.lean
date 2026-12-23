import Canon.Other.Proofs.Lemmas.Skein.Homotopy.Smoothing
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.CrossingChart

/-!
# Resolving a crossing of a shadow

The two smoothings at a crossing of a regular shadow have regular shadows, and their crossings are
crossings of the link other than the one resolved.
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon.FramedLink

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [FiniteDimensional ℝ E'] in
/-- A link with the curves of a link with regular shadow has regular shadow. -/
lemma IsRegularShadow.of_curve_eq {L L' : FramedLink J M} (hr : L.IsRegularShadow I p)
    (e : Fin L'.numComponents ≃ Fin L.numComponents)
    (h : ∀ i t, L'.curve i t = L.curve (e i) t) : L'.IsRegularShadow I p := by
  have hv : ∀ i t, L'.shadowVelocity I p i t = L.shadowVelocity I p (e i) t := fun i t =>
    congrArg (fun f : ℝ → F => (curveVelocity I f t : E))
      (funext fun u => congrArg p (h i u))
  have hi : L'.image = L.image := by
    ext y
    simp only [mem_image_iff, h]
    exact ⟨fun ⟨i, t, hy⟩ => ⟨e i, t, hy⟩, fun ⟨i, t, hy⟩ => ⟨e.symm i, t, by simpa using hy⟩⟩
  exact ⟨fun i t => h i t ▸ hr.isInteriorPoint (e i) t, fun i t => hv i t ▸ hr.immersed (e i) t,
    fun i j a b hp hne => by
      rw [hv, hv]
      simp only [h] at hp hne
      exact hr.transverse _ _ a b hp hne,
    hi ▸ hr.noTriple⟩

variable [T2Space M] {W : FibreWindow I o p} {L L' : FramedLink J M}
  {K : Set (TangentBundle J M)} {S : Set (EuclideanSpace ℝ (Fin 3))}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A flat model that is the crossing near the sides, put in place of the crossing of a box
that contains the whole link over it, leaves a regular shadow and adds no crossing. -/
theorem isRegularShadow_of_agreesWith (hp : ContMDiff J I ∞ p) (hS₀ : ∀ q ∈ S, q 2 = 0)
    (hS₁ : ∀ q ∈ S ∩ modelBox, q ∉ smoothingCore → q ∈ crossingModel)
    (hr : L.IsRegularShadow I p) (hL : AgreesWith W.space K crossingModel L)
    (hiso : ∀ y ∈ L.image, p y ∈ range W.base → y ∈ W.space '' crossingModel)
    (hL' : AgreesWith W.space K S L') :
    L'.IsRegularShadow I p ∧ L'.shadowCrossings p ⊆ L.shadowCrossings p \ {W.base 0} := by
  have hinj := W.isPositiveEmbedding.1.injective
  have hKout : ∀ y ∈ TotalSpace.proj '' K, y ∉ W.space '' modelBox :=
    fun y hy => hL.1.notMem_of_mem_left hy
  have hKL : TotalSpace.proj '' K ⊆ L.image := by
    rw [image_of_agreesWith hL]; exact subset_union_left
  -- two points over one point are equal or both outside the box
  have hpair : ∀ y ∈ L'.image, ∀ z ∈ L'.image, p y = p z → y ≠ z →
      y ∈ TotalSpace.proj '' K ∧ z ∈ TotalSpace.proj '' K := by
    have key : ∀ y ∈ L'.image, ∀ z ∈ L'.image, p y = p z → y ≠ z →
        y ∈ TotalSpace.proj '' K := by
      intro y hy z hz he hne
      rw [image_of_agreesWith hL'] at hy hz
      refine hy.resolve_right ?_
      rintro ⟨q, ⟨hqS, hqb⟩, rfl⟩
      have hzr : p z ∈ range W.base := ⟨planeProj q, by rw [← he, W.proj_space]⟩
      have hq2 := hS₀ q hqS
      rcases hz with hz | ⟨q', ⟨hq'S, hq'b⟩, rfl⟩
      · obtain ⟨q', hq', rfl⟩ := hiso z (hKL hz) hzr
        refine hKout _ hz (mem_image_of_mem _ fun k => ?_)
        have h01 : planeProj q' = planeProj q :=
          W.planeProj_eq (by rw [← he, W.proj_space])
        simp only [planeProj, Prod.ext_iff] at h01
        fin_cases k
        · simpa [h01.1] using hqb 0
        · simpa [h01.2] using hqb 1
        · show |q' 2| < 1
          rcases hq' with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
          · rw [abs_of_nonneg (bend_nonneg _)]; linarith [bend_le (q' 0 ^ 2)]
          · norm_num
      · have h01 : planeProj q' = planeProj q := W.planeProj_eq (by rw [← he, W.proj_space])
        simp only [planeProj, Prod.ext_iff] at h01
        refine hne (congrArg W.space ?_)
        ext k; fin_cases k
        exacts [h01.1.symm, h01.2.symm, hq2.trans (hS₀ q' hq'S).symm]
    exact fun y hy z hz he hne => ⟨key y hy z hz he hne, key z hz y hy he.symm (Ne.symm hne)⟩
  -- near a point outside the box the new link runs inside the old one
  have hnear : ∀ i t, L'.curve i t ∈ TotalSpace.proj '' K →
      ∀ᶠ u in 𝓝 t, L'.curve i u ∈ L.image := by
    intro i t ht
    set Q : Set (EuclideanSpace ℝ (Fin 3)) :=
      {q | |q 0| ≤ 3 / 4} ∩ ({q | |q 1| ≤ 3 / 4} ∩ {q | |q 2| ≤ 1 / 2}) with hQ
    set C := W.space '' Q
    have hQbox : Q ⊆ modelBox := fun q hq k => by
      fin_cases k
      exacts [lt_of_le_of_lt hq.1 (by norm_num), lt_of_le_of_lt hq.2.1 (by norm_num),
        lt_of_le_of_lt hq.2.2 (by norm_num)]
    have hcl : ∀ (k : Fin 3) (c : ℝ), IsClosed {q : EuclideanSpace ℝ (Fin 3) | |q k| ≤ c} :=
      fun k c => isClosed_le (by fun_prop) continuous_const
    have hC : IsClosed C := by
      refine ((Metric.isCompact_of_isClosed_isBounded
        ((hcl 0 _).inter ((hcl 1 _).inter (hcl 2 _))) ?_).image
          W.isPositiveEmbedding.1.continuous).isClosed
      refine isBounded_iff_forall_norm_le.2 ⟨2, fun q hq => ?_⟩
      obtain ⟨h0 : |q 0| ≤ _, h1 : |q 1| ≤ _, h2 : |q 2| ≤ _⟩ := hq
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg (q 2)]
    have hn : L'.curve i t ∉ C := fun h => hKout _ ht (image_mono hQbox h)
    filter_upwards [(L'.continuous_curve i).continuousAt.eventually_mem
      (hC.isOpen_compl.mem_nhds hn)] with u hu
    have := L'.proj_band_mem_image i u
    rw [image_of_agreesWith hL'] at this
    rcases this with h | ⟨q, hq, e⟩
    · exact hKL h
    · rw [image_of_agreesWith hL]
      refine .inr ⟨q, ⟨hS₁ q hq fun hc => hu ?_, hq.2⟩, e⟩
      exact ⟨q, ⟨hc.1, hc.2.1, show |q 2| ≤ 1 / 2 by rw [hS₀ q hq.1]; norm_num⟩, e⟩
  refine ⟨⟨fun i t => ?_, fun i t => ?_, fun i j a b he hne => ?_,
    fun y hy z hz w hw hyz hyw => ?_⟩, ?_⟩
  · have h := L'.proj_band_mem_image i t
    rw [image_of_agreesWith hL'] at h
    rcases h with h | ⟨q, -, e⟩
    · obtain ⟨j, u, e⟩ := mem_image_iff.1 (hKL h)
      rw [show L'.curve i t = L.curve j u from e.symm]
      exact hr.isInteriorPoint j u
    · rw [show L'.curve i t = W.space q from e.symm, W.proj_space]
      exact (W.isSurfaceWindow.2.2 _).1
  · have h := L'.proj_band_mem_image i t
    rw [image_of_agreesWith hL'] at h
    rcases h with h | ⟨q, hq, e⟩
    · obtain ⟨j, u, -, c, hc, hv⟩ := exists_shadowVelocity_smul hp (hnear i t h)
      exact hv ▸ smul_ne_zero hc (hr.immersed j u)
    · have hopen : IsOpen (W.space '' modelBox) :=
        W.isPositiveEmbedding.1.isOpenMap _ isOpen_modelBox
      have hin : ∀ᶠ u in 𝓝 t, L'.curve i u ∈ W.space '' modelBox :=
        (L'.continuous_curve i).continuousAt.eventually_mem
          (hopen.mem_nhds ⟨q, hq.2, e⟩)
      have hb : ∀ᶠ u in 𝓝 t, p (L'.curve i u) ∈ range W.base :=
        hin.mono fun u ⟨q', _, e'⟩ => ⟨planeProj q', by rw [← e', W.proj_space]⟩
      have h2 : (fun u => W.coord L' i u 2) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := hin.mono fun u hu => by
        have h := L'.proj_band_mem_image i u
        rw [image_of_agreesWith hL'] at h
        obtain ⟨q', hq', e'⟩ := h.resolve_left fun h' => hKout _ h' hu
        show invFun W.space (L'.curve i u) 2 = 0
        rw [show L'.curve i u = W.space q' from e'.symm, leftInverse_invFun hinj]
        exact hS₀ q' hq'.1
      intro hv
      have hd : DifferentiableAt ℝ (W.coord L' i) t :=
        (W.contDiffAt_coord L' hb.self_of_nhds).differentiableAt (by simp)
      have hpl : deriv (fun u => planeProj (W.coord L' i u)) t = 0 := by
        refine (W.isSurfaceWindow.2.2 (planeProj (W.coord L' i t))).2 ?_
        refine (W.shadowVelocity_eq L' hb).symm.trans (hv.trans ?_)
        exact (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base _)).symm
      have hproj : ∀ k : Fin 3, deriv (fun u => W.coord L' i u k) t = deriv (W.coord L' i) t k :=
        fun k => ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
          hd.hasDerivAt).deriv
      have hzero : deriv (W.coord L' i) t = 0 := by
        have hp01 := ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).hasFDerivAt).comp_hasDerivAt t
          hd.hasDerivAt).deriv
        have h01 : ((deriv (W.coord L' i) t 0, deriv (W.coord L' i) t 1) : ℝ × ℝ) = 0 :=
          hp01.symm.trans hpl
        rw [Prod.ext_iff] at h01
        ext k; fin_cases k
        exacts [h01.1, h01.2, by simpa [h2.deriv_eq] using (hproj 2).symm]
      refine L'.curveVelocity_ne_zero i t ?_
      have hev : L'.curve i =ᶠ[𝓝 t] W.space ∘ W.coord L' i :=
        hb.mono fun u hu => (W.space_coord L' hu).symm
      have := mfderiv_comp t (W.isPositiveEmbedding.2.1.mdifferentiable (by simp) _)
        hd.mdifferentiableAt
      rw [← fderiv_apply_one_eq_deriv (𝕜 := ℝ)] at hzero
      simp only [curveVelocity, hev.mfderiv_eq, this]
      refine (congrArg (mfderiv (𝓡 3) J W.space _) ?_).trans (map_zero (mfderiv (𝓡 3) J W.space _))
      rw [mfderiv_eq_fderiv]
      exact hzero
  · obtain ⟨hy, hz⟩ := hpair _ (L'.proj_band_mem_image i a) _ (L'.proj_band_mem_image j b) he hne
    obtain ⟨i', a', ea, c, hc, hva⟩ := exists_shadowVelocity_smul hp (hnear i a hy)
    obtain ⟨j', b', eb, d, hd, hvb⟩ := exists_shadowVelocity_smul hp (hnear j b hz)
    rw [hva, hvb]
    have h := hr.transverse i' j' a' b' (by rw [ea, eb, he]) (by rwa [ea, eb])
    rw [LinearIndependent.pair_iff] at h ⊢
    intro u v huv
    obtain ⟨hu, hv⟩ := h (u * c) (v * d) (by simpa [smul_smul] using huv)
    exact ⟨(mul_eq_zero.1 hu).resolve_right hc, (mul_eq_zero.1 hv).resolve_right hd⟩
  · by_contra hne
    push Not at hne
    obtain ⟨hy', hz'⟩ := hpair y hy z hz hyz hne.1
    obtain ⟨-, hw'⟩ := hpair y hy w hw hyw hne.2.1
    rcases hr.noTriple y (hKL hy') z (hKL hz') w (hKL hw') hyz hyw with h | h | h
    exacts [hne.1 h, hne.2.1 h, hne.2.2 h]
  · rintro x ⟨y, hy, z, hz, hne, rfl, hpz⟩
    obtain ⟨hy', hz'⟩ := hpair y hy z hz hpz.symm hne
    refine ⟨⟨y, hKL hy', z, hKL hz', hne, rfl, hpz⟩, fun h0 => ?_⟩
    obtain ⟨q, hq, rfl⟩ := hiso y (hKL hy') ⟨0, (mem_singleton_iff.1 h0).symm⟩
    refine hKout _ hy' (mem_image_of_mem _ fun k => ?_)
    have h01 : planeProj q = 0 := W.planeProj_eq (mem_singleton_iff.1 h0)
    simp only [planeProj, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h01
    fin_cases k
    · simp [h01.1]
    · simp [h01.2]
    · show |q 2| < 1
      rcases hq with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
      · rw [abs_of_nonneg (bend_nonneg _)]; linarith [bend_le (q 0 ^ 2)]
      · norm_num

/-- Outside the core the B-smoothing runs along the crossing. -/
lemma _root_.Canon.Skein.smoothingModelB_subset_crossingModel :
    ∀ q ∈ smoothingModelB ∩ modelBox, q ∉ smoothingCore → q ∈ crossingModel := by
  rintro q ⟨⟨h01, h2⟩, hb⟩ hc
  set m : EuclideanSpace ℝ (Fin 3) := !₂[q 0, -q 1, q 2]
  have hm : m ∈ (smoothingModelA ∩ modelBox) \ smoothingCore := by
    refine ⟨⟨⟨?_, by simpa [m] using h2⟩, fun k => ?_⟩, fun h => hc ?_⟩
    · simp only [m, Matrix.cons_val]
      rw [show q 0 + -q 1 = q 0 - q 1 by ring]
      linarith
    · fin_cases k <;> simpa [m] using hb _
    · simpa [smoothingCore, m] using h
  rcases (crossingModel_diff_core.symm.subset hm).1.1 with ⟨h1, h2'⟩ | ⟨h0, h2'⟩
  · exact .inl ⟨by simpa [m] using h1, by simpa [m] using h2'⟩
  · exact .inr ⟨by simpa [m] using h0, h2⟩

/-- A crossing of a regular shadow is resolved by a Kauffman triple over a given neighbourhood of
it: the first link is isotopic to the given one, the other two have regular shadows without that
crossing and the same points as the given one outside the neighbourhood. -/
theorem exists_resolution_within [T2Space F] (hE : finrank ℝ E = 2) (o : ManifoldOrientation J M)
    {s : F → M} (hps : IsIntervalBundleWithZeroSection I J p s) (hr : L.IsRegularShadow I p)
    {x : F} (hx : x ∈ L.shadowCrossings p) {N : Set F} (hN : N ∈ 𝓝 x) :
    ∃ L₁ LA LB : FramedLink J M, L.IsIsotopic L₁ ∧ IsKauffmanTriple o L₁ LA LB ∧
      (LA.IsRegularShadow I p ∧ LA.shadowCrossings p ⊆ L.shadowCrossings p \ {x} ∧
        LA.image ∩ p ⁻¹' Nᶜ = L.image ∩ p ⁻¹' Nᶜ) ∧
      (LB.IsRegularShadow I p ∧ LB.shadowCrossings p ⊆ L.shadowCrossings p \ {x} ∧
        LB.image ∩ p ⁻¹' Nᶜ = L.image ∩ p ⁻¹' Nᶜ) := by
  obtain ⟨W, Ψ, hΨ, K, hW0, hWN, hisot, hproj, -, -, hbox, hiso⟩ :=
    exists_crossing_box hE o hps hr hx hN
  set L₁ := hΨ.member 1
  have hcurve : ∀ i t, L₁.curve i t = L.curve i t := fun i t => hproj i (1, t)
  have hr₁ : L₁.IsRegularShadow I p := hr.of_curve_eq (Equiv.refl _) hcurve
  have himg : L₁.image = L.image := by
    ext y
    simp only [mem_image_iff, hcurve]
    rfl
  have hc : L₁.shadowCrossings p = L.shadowCrossings p := by simp only [shadowCrossings, himg]
  obtain ⟨LA, LB, hA, hB⟩ := exists_kauffmanTriple W.isPositiveEmbedding hbox
  have hiso₁ : ∀ y ∈ L₁.image, p y ∈ range W.base → y ∈ W.space '' crossingModel := himg ▸ hiso
  -- outside the neighbourhood all three links consist of the points off the box
  have hout : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))} {L' : FramedLink J M},
      AgreesWith W.space K S L' →
      L'.image ∩ p ⁻¹' Nᶜ = TotalSpace.proj '' K ∩ p ⁻¹' Nᶜ := fun {S L'} h => by
    rw [image_of_agreesWith h, union_inter_distrib_right, union_eq_left]
    rintro y ⟨⟨q, -, rfl⟩, hy⟩
    exact absurd (hWN ⟨planeProj q, (W.proj_space q).symm⟩) hy
  refine ⟨L₁, LA, LB, hisot, ⟨W.space, K, W.isPositiveEmbedding, hbox, hA, hB⟩, ?_, ?_⟩
  · have := isRegularShadow_of_agreesWith hps.1 (fun q hq => hq.2)
      (fun q hq hc => ((crossingModel_diff_core.symm.subset ⟨hq, hc⟩).1).1) hr₁ hbox hiso₁ hA
    rw [hc, hW0] at this
    exact ⟨this.1, this.2, (hout hA).trans (himg ▸ (hout hbox).symm)⟩
  · have := isRegularShadow_of_agreesWith hps.1 (fun q hq => hq.2)
      smoothingModelB_subset_crossingModel hr₁ hbox hiso₁ hB
    rw [hc, hW0] at this
    exact ⟨this.1, this.2, (hout hB).trans (himg ▸ (hout hbox).symm)⟩

/-- A crossing of a regular shadow is resolved by a Kauffman triple of links with regular shadows,
the first isotopic to the link and the other two without that crossing. -/
theorem exists_resolution [T2Space F] (hE : finrank ℝ E = 2) (o : ManifoldOrientation J M)
    {s : F → M} (hps : IsIntervalBundleWithZeroSection I J p s) (hr : L.IsRegularShadow I p)
    {x : F} (hx : x ∈ L.shadowCrossings p) :
    ∃ L₁ LA LB : FramedLink J M, L.IsIsotopic L₁ ∧ IsKauffmanTriple o L₁ LA LB ∧
      (LA.IsRegularShadow I p ∧ LA.shadowCrossings p ⊆ L.shadowCrossings p \ {x}) ∧
      (LB.IsRegularShadow I p ∧ LB.shadowCrossings p ⊆ L.shadowCrossings p \ {x}) := by
  obtain ⟨L₁, LA, LB, h₁, h₂, ⟨hA, hAs, -⟩, hB, hBs, -⟩ :=
    exists_resolution_within hE o hps hr hx univ_mem
  exact ⟨L₁, LA, LB, h₁, h₂, ⟨hA, hAs⟩, hB, hBs⟩

end Canon.FramedLink
