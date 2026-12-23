/-
Tests for holomorphic strips.
-/
import Canon.Published2.HolomorphicStrip
import Canon.FloerAnalysis.DiskRegularity.Sanity
import Canon.HeegaardFloer.Holomorphic.Moduli.Sanity
import Canon.Lemmas.FurtherTheory.VectorBundleCharts
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Canon.Lemmas.Links2.HolomorphicStrip.Derivative

/-!
# Tests for holomorphic strips

* The source's form: for a path of almost complex structures, the holomorphic strips on
  `[0, 1] × ℝ` from `x` to `y`, two points of both subsets, are the elements of the moduli spaces
  `HeegaardFloer.moduliSpace` that are smooth up to the boundary, read on the strip.  On the open
  strip they are the elements of these moduli spaces, without condition at the boundary.
* Properties: on open sets the usual derivatives enter; restriction to an open part; only the
  values on `U` matter; on the closed strip the equation follows from that inside.
* Examples in the plane: the inclusion of the unit disk is a strip from `-i` to `i`; the identity
  `s + i t` is one for the complex structure of the plane and for no other multiplication, and its
  edges are the lines of real part `1` and `0`, in this order; `e^s + i t` is one for a path of
  complex structures that depends on `s`.
* Values: for the zero family the map `arctan t` is a strip from `-π / 2` to `π / 2`, and between
  no other points.
-/

namespace Published2.HolomorphicStripSanity

open Complex Filter FloerAnalysis HeegaardFloer HolomorphicStrip Set Topology

open scoped Manifold ContDiff

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p} {Tα Tβ : Set X} {x y : X}
  {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → X} {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- On an open set the derivatives in the equation are the usual ones. -/
theorem isStripOn_iff_of_isOpen (hU : IsOpen U) :
    IsStripOn I J Tα Tβ U f ↔ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f U ∧ ∀ p ∈ U,
      mfderiv 𝓘(ℝ, ℝ × ℝ) I f p ((1, 0) : ℝ × ℝ) +
          J p.1 (f p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p ((0, 1) : ℝ × ℝ)) = 0 ∧
        (p.1 = 1 → f p ∈ Tα) ∧ (p.1 = 0 → f p ∈ Tβ) := by
  rw [IsStripOn, and_iff_right hU.uniqueDiffOn]
  refine and_congr_right fun _ => forall₂_congr fun p hp => ?_
  rw [mfderivWithin_of_isOpen hU hp]

/-- A strip on `U` is a strip on every open part of `U`. -/
theorem isStripOn_of_subset (h : IsStripOn I J Tα Tβ U f) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hVU : V ⊆ U) : IsStripOn I J Tα Tβ V f := by
  refine (isStripOn_iff_of_isOpen hV).2 ⟨h.2.1.mono hVU, fun p hp => ?_⟩
  rw [← mfderivWithin_of_mem_nhds (mem_of_superset (hV.mem_nhds hp) hVU)]
  exact h.2.2 p (hVU hp)

/-- A Whitney disk, read on the strip, has the limits `x` and `y`, uniformly in `s`. -/
theorem tendsto_stripForm (hu : IsWhitneyDisk Tα Tβ x y u) (hU : U ⊆ Icc (0 : ℝ) 1 ×ˢ univ) :
    Tendsto (stripForm u) (comap Prod.snd atBot ⊓ 𝓟 U) (𝓝 x) ∧
      Tendsto (stripForm u) (comap Prod.snd atTop ⊓ 𝓟 U) (𝓝 y) := by
  refine ⟨fun W hW => ?_, fun W hW => ?_⟩
  · obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu hW
    refine mem_inf_of_inter (preimage_mem_comap (Iic_mem_atBot (-R))) (mem_principal_self U) ?_
    rintro ⟨s, t⟩ ⟨ht, hp⟩
    simpa using hR (x := (s, -t)) ⟨(hU hp).1, (le_neg.2 (mem_Iic.1 ht) : R ≤ -t)⟩
  · obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top hu hW
    refine mem_inf_of_inter (preimage_mem_comap (Ici_mem_atTop R)) (mem_principal_self U) ?_
    exact fun p hp => hR ⟨(hU hp.2).1, hp.1⟩

/-- The holomorphic disks of the library are the strips on the open strip `(0, 1) × ℝ`: a Whitney
disk is holomorphic if and only if it is one when it is read on the strip. -/
theorem isStripBetween_openStrip_iff
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : X) (v : TangentSpace I p), J s p (J s p v) = -v)
    (hu : IsWhitneyDisk Tα Tβ x y u) :
    IsStripBetween I J Tα Tβ x y (Ioo 0 1 ×ˢ univ) (stripForm u) ↔ IsHolomorphicDisk I J u := by
  have ho : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨h1, h2⟩ := (isStripOn_iff_of_isOpen ho).1 h
    have hfun : diskExtension u ∘ stripMap = stripForm u ∘ equivRealProdCLM := funext fun w => by
      rw [Function.comp_apply, Function.comp_apply, StripDisc.stripForm_eq,
        ContinuousLinearEquiv.symm_apply_apply]
    have hmem : ∀ w : ℂ, 0 < w.re → w.re < 1 →
        equivRealProdCLM w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun w h0 h1 => ⟨⟨h0, h1⟩, trivial⟩
    refine (ModuliSanity.isHolomorphicDisk_iff_strip (fun s hs => hJ s (Ioo_subset_Icc_self hs))
      u).2 ⟨?_, fun w h0 h1' => ?_⟩
    · rw [hfun]
      exact h1.comp equivRealProdCLM.contDiff.contMDiff.contMDiffOn fun w hw => hmem w hw.1 hw.2
    · have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (stripForm u) (equivRealProdCLM w) :=
        (h1.contMDiffAt (ho.mem_nhds (hmem w h0 h1'))).mdifferentiableAt (by simp)
      have hder : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) I (stripForm u ∘ equivRealProdCLM) w v =
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripForm u) (equivRealProdCLM w) (equivRealProdCLM v) := by
        intro v
        rw [mfderiv_comp w hd equivRealProdCLM.differentiableAt.mdifferentiableAt,
          mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
        rfl
      rw [hfun, hder, hder]
      simpa using (h2 _ (hmem w h0 h1')).1
  · intro h
    refine ⟨(isStripOn_iff_of_isOpen ho).2 ⟨StripDisc.contMDiffOn_stripForm h.1, fun p hp =>
      ⟨StripDisc.mfderiv_stripForm_equation hJ h hp.1, fun h1 => absurd h1 hp.1.2.ne,
        fun h0 => absurd h0 hp.1.1.ne'⟩⟩, tendsto_stripForm hu ?_⟩
    exact prod_mono Ioo_subset_Icc_self subset_rfl

/-- For a path of almost complex structures the equation holds on the closed strip as soon as it
holds inside. -/
theorem equation_of_interior [IsManifold I ∞ X] [T2Space X] (hJ : IsAlmostComplexPath I J)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f (Icc (0 : ℝ) 1 ×ˢ univ))
    (h : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → mfderiv 𝓘(ℝ, ℝ × ℝ) I f p ((1, 0) : ℝ × ℝ) +
      J p.1 (f p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p ((0, 1) : ℝ × ℝ)) = 0)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f (Icc (0 : ℝ) 1 ×ˢ univ) p ((1, 0) : ℝ × ℝ) +
      J p.1 (f p) (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f (Icc (0 : ℝ) 1 ×ˢ univ) p ((0, 1) : ℝ × ℝ)) =
        0 := by
  set U : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hU
  have hUd : UniqueDiffOn ℝ U := uniqueDiffOn_strip
  have : T2Space (TangentBundle I X) :=
    FurtherTheory.VectorBundleCharts.t2Space_totalSpace E (TangentSpace I : X → Type _)
  have hT : ∀ v : ℝ × ℝ, ContinuousOn (fun q : ℝ × ℝ =>
      (⟨f q, mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f U q v⟩ : TangentBundle I X)) U := by
    intro v
    have hc : Continuous fun q : ℝ × ℝ => (⟨q, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact (hf.continuousOn_tangentMapWithin (by simp) hUd.uniqueMDiffOn).comp hc.continuousOn
      fun q hq => hq
  have key : EqOn (fun q : ℝ × ℝ => (⟨f q, J q.1 (f q)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f U q ((1, 0) : ℝ × ℝ))⟩ : TangentBundle I X))
      (fun q => ⟨f q, mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f U q ((0, 1) : ℝ × ℝ)⟩) U := by
    refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ univ) (fun q hq => ?_)
      (hJ.2.continuousOn.comp (continuousOn_fst.prodMk (hT _)) fun q hq => ⟨hq.1, trivial⟩) (hT _)
      (prod_mono Ioo_subset_Icc_self subset_rfl) ?_
    · have hn : U ∈ 𝓝 q := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
        (prod_mono Ioo_subset_Icc_self subset_rfl)
      have h1 := congrArg (J q.1 (f q)) (h q hq.1)
      rw [map_add, map_zero, hJ.1 _ (Ioo_subset_Icc_self hq.1), add_neg_eq_zero] at h1
      simp only [mfderivWithin_of_mem_nhds hn]
      rw [h1]
    · rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
  have h1 := congrArg (J p.1 (f p)) (Bundle.TotalSpace.mk_inj.1 (key hp))
  rw [hJ.1 _ hp.1] at h1
  rw [← h1, add_neg_cancel]

/-- Only the values on `U` matter. -/
theorem isStripBetween_congr {g : ℝ × ℝ → X} (h : EqOn f g U) :
    IsStripBetween I J Tα Tβ x y U f ↔ IsStripBetween I J Tα Tβ x y U g := by
  have key : ∀ {f g : ℝ × ℝ → X}, EqOn f g U → IsStripBetween I J Tα Tβ x y U f →
      IsStripBetween I J Tα Tβ x y U g := fun {f g} h hf => by
    have he : ∀ l : Filter (ℝ × ℝ), f =ᶠ[l ⊓ 𝓟 U] g := fun l =>
      mem_inf_of_right (mem_principal.2 h)
    refine ⟨⟨hf.1.1, hf.1.2.1.congr fun p hp => (h hp).symm, fun p hp => ?_⟩,
      hf.2.1.congr' (he _), hf.2.2.congr' (he _)⟩
    have h1 := hf.1.2.2 p hp
    rw [mfderivWithin_congr h (h hp)] at h1
    rwa [h hp] at h1
  exact ⟨key h, key h.symm⟩

/-- A continuous map of the closed strip with limits `x` and `y` at its ends, `x` and `y` in both
subsets, which sends the edges into the subsets, is a Whitney disk. -/
theorem exists_isWhitneyDisk (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ univ))
    (hα : ∀ t, f (1, t) ∈ Tα) (hβ : ∀ t, f (0, t) ∈ Tβ)
    (hbot : Tendsto f (comap Prod.snd atBot ⊓ 𝓟 (Icc (0 : ℝ) 1 ×ˢ univ)) (𝓝 x))
    (htop : Tendsto f (comap Prod.snd atTop ⊓ 𝓟 (Icc (0 : ℝ) 1 ×ˢ univ)) (𝓝 y))
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) :
    ∃ u : C(Metric.closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y u ∧
      EqOn (stripForm u) f (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hc : ContinuousOn (f ∘ equivRealProdCLM) {w : ℂ | w.re ∈ Icc (0 : ℝ) 1} :=
    hf.comp equivRealProdCLM.continuous.continuousOn fun w hw => ⟨hw, trivial⟩
  have hl : ∀ l : Filter ℝ, Tendsto equivRealProdCLM
      (comap im l ⊓ 𝓟 {w : ℂ | w.re ∈ Icc (0 : ℝ) 1})
      (comap Prod.snd l ⊓ 𝓟 (Icc (0 : ℝ) 1 ×ˢ univ)) := fun l => by
    refine tendsto_inf.2 ⟨(tendsto_comap_iff.2 tendsto_comap).mono_left inf_le_left,
      tendsto_principal.2 (mem_inf_of_right ?_)⟩
    exact fun w hw => ⟨hw, trivial⟩
  have hI : ∀ z : ℂ, ‖z‖ = 1 → z ≠ -I → z ≠ I → z.re ≠ 0 := fun z hz h h' h0 => by
    have h1 : z.im * z.im = 1 := by
      have := normSq_apply z
      rw [normSq_eq_norm_sq, hz, h0] at this
      linarith
    rcases mul_self_eq_one_iff.1 h1 with h2 | h2
    · exact h' (Complex.ext (by simpa using h0) (by simpa using h2))
    · exact h (Complex.ext (by simpa using h0) (by simpa using h2))
  obtain ⟨u, h1, h2, h3, h4⟩ := exists_continuousMap_of_ends (f := f ∘ equivRealProdCLM)
    (x := x) (v := y) (y := f (equivRealProdCLM 0)) (hc.mono sdiff_subset) (hbot.comp (hl _))
    (htop.comp (hl _)) ((hc 0 (by simp)).mono_left (nhdsWithin_mono _ sdiff_subset))
  have h5 : ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) ≠ -I → (z : ℂ) ≠ I →
      u z = f ((stripInv z).re, (stripInv z).im) := by
    intro z hz hz'
    by_cases h : (z : ℂ) = -1
    · rw [h2 z h, h, ← stripMap_zero_eq, stripInv_stripMap (by simp)]
      rfl
    · exact h4 z hz h hz'
  refine ⟨u, ⟨h1, h3, fun z hz hre => ?_, fun z hz hre => ?_⟩, fun p hp => ?_⟩
  · by_cases h : (z : ℂ) = -I
    · exact h1 z h ▸ hx.1
    by_cases h' : (z : ℂ) = I
    · exact h3 z h' ▸ hy.1
    rw [h5 z h h', re_stripInv_eq_one hz (hre.lt_of_ne' (hI z hz h h'))]
    exact hα _
  · by_cases h : (z : ℂ) = -I
    · exact h1 z h ▸ hx.2
    by_cases h' : (z : ℂ) = I
    · exact h3 z h' ▸ hy.2
    rw [h5 z h h', re_stripInv_eq_zero hz (hre.lt_of_ne (hI z hz h h'))]
    exact hβ _
  · have hw : (equivRealProdCLM.symm p).re ∈ Icc (0 : ℝ) 1 := by
      rw [StripDisc.re_equivRealProdCLM_symm]
      exact hp.1
    rw [StripDisc.stripForm_eq, StripDisc.diskExtension_apply (StripDisc.stripMap_mem_closedBall hw),
      h5 _ (stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2)) (stripMap_ne_I hw)]
    simp only [stripInv_stripMap hw, StripDisc.re_equivRealProdCLM_symm,
      StripDisc.im_equivRealProdCLM_symm]

/-- **The source's form.**  For a path of almost complex structures, the holomorphic strips on
`[0, 1] × ℝ` from `x` to `y` are the holomorphic disks from `x` to `y` that are smooth up to the
boundary, read on the strip. -/
theorem isStripBetween_closedStrip_iff [IsManifold I ∞ X] [T2Space X]
    (hJ : IsAlmostComplexPath I J) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) :
    IsStripBetween I J Tα Tβ x y (Icc 0 1 ×ˢ univ) f ↔
      ∃ (φ : WhitneyClass Tα Tβ x y) (u : C(Metric.closedBall (0 : ℂ) 1, X)),
        u ∈ moduliSpace I J Tα Tβ x y φ ∧ IsSmoothUpToBoundary I u ∧
          EqOn (stripForm u) f (Icc 0 1 ×ˢ univ) := by
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := exists_isWhitneyDisk h.1.2.1.continuousOn
      (fun t => (h.1.2.2 (1, t) ⟨by simp, trivial⟩).2.1 rfl)
      (fun t => (h.1.2.2 (0, t) ⟨by simp, trivial⟩).2.2 rfl) h.2.1 h.2.2 hx hy
    have h' := (isStripBetween_congr he).2 h
    have ho : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ Icc 0 1 ×ˢ univ :=
      prod_mono Ioo_subset_Icc_self subset_rfl
    exact ⟨_, u, ⟨hJ, hu, rfl, (isStripBetween_openStrip_iff hJ.1 hu).1
      ⟨isStripOn_of_subset h'.1 (isOpen_Ioo.prod isOpen_univ) ho, tendsto_stripForm hu ho⟩⟩,
      StripDisc.isSmoothUpToBoundary_of_stripForm h'.1.2.1, he⟩
  · rintro ⟨φ, u, ⟨-, hu, -, hol⟩, hs, he⟩
    refine (isStripBetween_congr he).1 ⟨?_, tendsto_stripForm hu subset_rfl⟩
    have hsm := DiskRegularitySanity.contMDiffOn_stripForm hs
    refine ⟨uniqueDiffOn_strip, hsm, fun p hp =>
      ⟨equation_of_interior hJ hsm (fun q hq => StripDisc.mfderiv_stripForm_equation hJ.1 hol hq) hp,
        fun h1 => ?_, fun h0 => ?_⟩⟩
    · obtain ⟨s, t⟩ := p
      subst h1
      exact StripDisc.stripForm_mem_of_one hu t
    · obtain ⟨s, t⟩ := p
      subst h0
      exact StripDisc.stripForm_mem_of_zero hu t

end Manifold

/-! ### Examples -/

/-- For multiplication by `c` in the plane, the identity `(s, t) ↦ s + i t` solves the equation on
the closed strip if and only if `c = i`; it sends the edge `s = 1` to the line of real part `1` and
the edge `s = 0` to the line of real part `0`. -/
theorem isStripOn_identity_iff {c : ℂ} {Tα Tβ : Set ℂ} :
    IsStripOn 𝓘(ℝ, ℂ) (X := ℂ) (fun _ _ => (c • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)) Tα Tβ
      (Icc 0 1 ×ˢ univ) equivRealProdCLM.symm ↔
        c = I ∧ {z | z.re = 1} ⊆ Tα ∧ {z | z.re = 0} ⊆ Tβ := by
  let K : ℝ → ∀ z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z :=
    fun _ _ => (c • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)
  have he : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) equivRealProdCLM.symm (Icc (0 : ℝ) 1 ×ˢ univ) p
          ((1, 0) : ℝ × ℝ) + K p.1 (equivRealProdCLM.symm p)
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) equivRealProdCLM.symm (Icc (0 : ℝ) 1 ×ˢ univ) p
          ((0, 1) : ℝ × ℝ)) = 0) ↔ c = I := fun p hp => by
    rw [mfderivWithin_strip equivRealProdCLM.symm.hasFDerivAt hp]
    have h1 : equivRealProdCLM.symm (1, 0) + c * equivRealProdCLM.symm (0, 1) = 0 ↔ c = I := by
      simp only [equivRealProdCLM_symm_apply, ofReal_one, ofReal_zero, zero_mul, add_zero, one_mul,
        zero_add]
      constructor
      · intro h
        linear_combination (-I) * h + c * I_mul_I
      · rintro rfl
        simp
    exact h1
  have hm : ∀ z : ℂ, z.re = 1 ∨ z.re = 0 →
      equivRealProdCLM z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun z hz => by
    rcases hz with hz | hz <;> simp [hz]
  constructor
  · rintro ⟨-, -, h⟩
    refine ⟨(he _ (hm 0 (by simp))).1 (h _ (hm 0 (by simp))).1, fun z hz => ?_, fun z hz => ?_⟩
    · rw [← equivRealProdCLM.symm_apply_apply z]
      exact (h _ (hm z (.inl hz))).2.1 hz
    · rw [← equivRealProdCLM.symm_apply_apply z]
      exact (h _ (hm z (.inr hz))).2.2 hz
  · rintro ⟨hc, hα, hβ⟩
    exact ⟨uniqueDiffOn_strip,
      equivRealProdCLM.symm.contDiff.contMDiff.contMDiffOn, fun p hp =>
        ⟨(he p hp).2 hc, fun h => hα (by simpa using h), fun h => hβ (by simpa using h)⟩⟩

/-- The structure at the point `(s, t)` is `J_s`: for the path `J_s (x + i y) = -e^s y + i e^{-s} x`
of complex structures of the plane the map `e^s + i t` solves the equation. -/
theorem isStripOn_exp :
    IsStripOn 𝓘(ℝ, ℂ) (X := ℂ) (fun s _ => ((-Real.exp s) • imCLM.smulRight (1 : ℂ) +
        Real.exp (-s) • reCLM.smulRight I : ℂ →L[ℝ] ℂ)) univ univ
      (Icc 0 1 ×ˢ univ) (fun p => equivRealProdCLM.symm (Real.exp p.1, p.2)) := by
  refine ⟨uniqueDiffOn_strip,
    (equivRealProdCLM.symm.contDiff.comp ((Real.contDiff_exp.comp contDiff_fst).prodMk
      contDiff_snd)).contMDiff.contMDiffOn, fun p hp => ⟨?_, fun _ => trivial, fun _ => trivial⟩⟩
  have h := equivRealProdCLM.symm.hasFDerivAt.comp p
    (((Real.hasDerivAt_exp p.1).comp_hasFDerivAt p (hasFDerivAt_fst (p := p))).prodMk
      (hasFDerivAt_snd (p := p)))
  rw [show mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun p : ℝ × ℝ => equivRealProdCLM.symm
    (Real.exp p.1, p.2)) (Icc 0 1 ×ˢ univ) p = _ from mfderivWithin_strip h hp]
  have h1 : equivRealProdCLM.symm (Real.exp p.1 * 1, 0) +
      ((-Real.exp p.1) • (equivRealProdCLM.symm (Real.exp p.1 * 0, 1)).im • (1 : ℂ) +
        Real.exp (-p.1) • (equivRealProdCLM.symm (Real.exp p.1 * 0, 1)).re • I) = 0 := by
    simp [equivRealProdCLM_symm_apply]
  exact h1

/-- The inclusion of the unit disk in the plane, read on the strip, is a holomorphic strip from
`-i` to `i`: the edge `s = 1` goes to the right half of the unit circle, the edge `s = 0` to the
left half. -/
theorem isStripBetween_incl :
    IsStripBetween 𝓘(ℝ, ℂ) (ModuliSanity.mulStructure I) {z | ‖z‖ = 1 ∧ 0 ≤ z.re}
      {z | ‖z‖ = 1 ∧ z.re ≤ 0} (-I) I (Icc 0 1 ×ˢ univ) (stripForm ModelDisk.incl) :=
  (isStripBetween_closedStrip_iff (ModuliSanity.isAlmostComplexPath_mulStructure I_mul_I)
    (by simp) (by simp)).2 ⟨_, ModelDisk.incl,
      ⟨ModuliSanity.isAlmostComplexPath_mulStructure I_mul_I, isWhitneyDisk_incl,
        rfl, ModuliSanity.isHolomorphicDisk_incl⟩,
      DiskRegularitySanity.isSmoothUpToBoundary_incl, fun _ _ => rfl⟩

/-- For the zero family the equation says that a map does not depend on `s`.  The map `arctan t` is
then a strip from `-π / 2` to `π / 2`, and between no other points. -/
theorem isStripBetween_arctan_iff {x y : ℝ} :
    IsStripBetween 𝓘(ℝ, ℝ) (fun _ _ => 0) univ univ x y (Icc 0 1 ×ˢ univ)
      (fun p => Real.arctan p.2) ↔ x = -(Real.pi / 2) ∧ y = Real.pi / 2 := by
  have hl : ∀ l : Filter ℝ, Tendsto (fun t : ℝ => ((0 : ℝ), t)) l
      (comap Prod.snd l ⊓ 𝓟 (Icc (0 : ℝ) 1 ×ˢ univ)) := fun l =>
    tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id,
      tendsto_principal.2 (Eventually.of_forall fun t => ⟨by simp, trivial⟩)⟩
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨tendsto_nhds_unique (h1.comp (hl _))
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot),
      tendsto_nhds_unique (h2.comp (hl _))
        (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop)⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨uniqueDiffOn_strip,
      (Real.contDiff_arctan.comp contDiff_snd).contMDiff.contMDiffOn, fun p hp =>
        ⟨?_, fun _ => trivial, fun _ => trivial⟩⟩, ?_, ?_⟩
    · have h := (Real.hasDerivAt_arctan p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
      rw [show mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => Real.arctan p.2)
        (Icc 0 1 ×ˢ univ) p = _ from mfderivWithin_strip h hp]
      have h1 : 1 / (1 + p.2 ^ 2) * (0 : ℝ) + 0 = 0 := by simp
      exact h1
    · exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
        (tendsto_comap.mono_left inf_le_left)
    · exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (tendsto_comap.mono_left inf_le_left)

end Published2.HolomorphicStripSanity
