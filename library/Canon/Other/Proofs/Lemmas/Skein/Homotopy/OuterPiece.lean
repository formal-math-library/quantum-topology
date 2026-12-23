import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.BandPath
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothingPoint

/-!
# Outer pieces of a crossing closed by the arcs of a smoothing

An outer piece of a link runs outside the middle of a crossing between two ends of the middle.
Near an end it runs along an arc of the smoothing, so an arc joins two pieces smoothly, and two
outer pieces close up to one loop or to two.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {φ : EuclideanSpace ℝ (Fin 3) → M} {K : Set (TangentBundle I M)}
  {L : FramedLink I M} {σ σ' ε ε' : ℝ} {X Y : ℝ → TangentBundle I M} {S T : ℝ}

variable (φ) in
/-- An arc of the smoothing in the manifold, framed vertically. -/
def smoothingBand (σ w : ℝ) : TangentBundle I M :=
  tangentMap (𝓡 3) I φ ⟨smoothingPoint σ w, vertical⟩

lemma isBandAt_smoothingBand (hs : ContMDiff (𝓡 3) I ∞ φ)
    (hi : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) (σ w : ℝ) :
    IsBandAt (smoothingBand (I := I) φ σ) w := by
  have hlift : ContMDiff 𝓘(ℝ) (𝓡 3).tangent ∞
      fun v => (⟨smoothingPoint σ v, vertical⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
      (contMDiff_iff_contDiff.2 ((contDiff_smoothingPoint σ).prodMk contDiff_const) :
        ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞
          fun v => (smoothingPoint σ v, vertical))
  refine ⟨(hs.contMDiff_tangentMap (by simp)).comp hlift w, ?_⟩
  have hd := (contDiff_smoothingPoint σ).differentiable (by simp) w
  set d := deriv (smoothingPoint σ) w with hd'
  have hsum : d 0 + d 1 = 1 := by
    have := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt w
      hd.hasDerivAt).add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt w
      hd.hasDerivAt)
    rw [show (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) ∘ smoothingPoint σ +
        ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) ∘ smoothingPoint σ) = id by
      funext v; simp; ring] at this
    simpa using this.unique (hasDerivAt_id w)
  have hv : curveVelocity (𝓡 3) (smoothingPoint σ) w = d := by
    rw [curveVelocity, mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := smoothingPoint σ) (x := w)
  have hvI : curveVelocity I (φ ∘ smoothingPoint σ) w =
      mfderiv (𝓡 3) I φ (smoothingPoint σ w) d := by
    rw [curveVelocity, mfderiv_comp w (hs.mdifferentiableAt (by simp))
      hd.mdifferentiableAt, ← hv]
    rfl
  show LinearIndependent ℝ (M := TangentSpace I (φ (smoothingPoint σ w)))
    ![curveVelocity I (φ ∘ smoothingPoint σ) w, mfderiv (𝓡 3) I φ (smoothingPoint σ w) vertical]
  rw [hvI, LinearIndependent.pair_iff]
  intro a b hab
  have hz : a • d + b • vertical = 0 := by
    apply hi (smoothingPoint σ w)
    erw [map_add, map_smul, map_smul, map_zero]
    exact hab
  have e0 := congrArg (· 0) hz
  have e1 := congrArg (· 1) hz
  have e2 := congrArg (· 2) hz
  simp [vertical] at e0 e1 e2
  have ha : a = 0 := by
    rcases e0 with e0 | e0
    · exact e0
    rcases e1 with e1 | e1
    · exact e1
    linarith
  exact ⟨ha, by simpa [ha] using e2⟩

/-- In the cube a framed point of the link is the vertical one over a point of the model. -/
lemma eq_tangentMap_of_mem_support {N : Set (EuclideanSpace ℝ (Fin 3))} (hφ : IsOpenEmbedding φ)
    (hL : AgreesWith φ K N L) {z : TangentBundle I M} (hz : z ∈ L.support)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ modelBox) (h : z.proj = φ q) :
    q ∈ N ∧ z = tangentMap (𝓡 3) I φ ⟨q, vertical⟩ := by
  rcases hL.2.subset hz with hK | ⟨q', hq', rfl⟩
  · exact absurd (h ▸ mem_image_of_mem φ hq) (hL.1.notMem_of_mem_left (mem_image_of_mem _ hK))
  · obtain rfl : q' = q := hφ.injective h
    exact ⟨hq'.1, rfl⟩

variable (φ L) in
/-- A piece of the link outside the middle of the crossing, from the point `x` to the point
`y`. -/
structure IsOuterPiece (x y : M) (X : ℝ → TangentBundle I M) (T : ℝ) : Prop where
  pos : 0 < T
  band : ∀ t, IsBandAt X t
  mem : ∃ i, ¬Disjoint (range (L.curve i)) (φ '' smoothingCore) ∧ ∀ t, X t ∈ range (L.band i)
  source : (X 0).proj = x
  target : (X T).proj = y
  injOn : InjOn (fun t => (X t).proj) (Icc 0 T)
  avoid : ∀ t ∈ Ioo 0 T, (X t).proj ∉ φ '' smoothingCore

namespace IsOuterPiece

variable {x y : M}

lemma mem_support (h : IsOuterPiece φ L x y X T) (t : ℝ) : X t ∈ L.support := by
  obtain ⟨i, -, hX⟩ := h.mem
  exact mem_iUnion.2 ⟨i, hX t⟩

lemma reverse (h : IsOuterPiece φ L x y X T) : IsOuterPiece φ L y x (fun t => X (T - t)) T where
  pos := h.pos
  band t := (h.band (T - t)).comp (u := fun τ => T - τ) (contDiffAt_const.sub contDiffAt_id)
    (by simp)
  mem := h.mem.imp fun i hi => ⟨hi.1, fun t => hi.2 _⟩
  source := by simpa using h.target
  target := by simpa using h.source
  injOn := fun s hs t ht e => by
    have := h.injOn ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ e
    linarith
  avoid t ht := h.avoid _ ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Near its start an outer piece runs outwards along the arc of a smoothing. -/
lemma exists_germ (hφ : IsOpenEmbedding φ) (hs : ContMDiff (𝓡 3) I ∞ φ)
    (hi : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) (hL : AgreesWith φ K crossingModel L)
    (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1)
    (h : IsOuterPiece φ L (φ (smoothingPoint σ (ε * (3 / 4)))) y X T) :
    ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ g t) ∧ g 0 = ε * (3 / 4) ∧ 0 < ε * deriv g 0 ∧
      X =ᶠ[𝓝 0] fun t => smoothingBand φ σ (g t) := by
  set e := smoothingPoint σ (ε * (3 / 4)) with he
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => invFun φ (X t).proj
  have hc : Continuous fun t => (X t).proj :=
    continuous_iff_continuousAt.2 fun t =>
      (FiberBundle.continuous_proj E _).continuousAt.comp (h.band t).smooth.continuousAt
  have huc : ∀ t, (X t).proj ∈ range φ → ContinuousAt u t := fun t ht => by
    refine hφ.isInducing.continuousAt_iff.2 (hc.continuousAt.congr ?_)
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hφ.isOpen_range.mem_nhds ht)] with s hs'
    exact (invFun_eq hs').symm
  have hu0 : u 0 = e := by simp only [u, h.source]; exact leftInverse_invFun hφ.injective e
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ i, |p i - e i| < 1 / 4}
  have hU : IsOpen U := by
    rw [show U = ⋂ i, {p | |p i - e i| < 1 / 4} from by ext p; simp [U]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hecore : e ∈ smoothingCore :=
    smoothingPoint_mem_core hσ (by rcases hε with rfl | rfl <;> norm_num)
  have hUbox : U ⊆ modelBox := fun p hp i => by
    have he' : |e i| ≤ 3 / 4 := by
      fin_cases i
      exacts [hecore.1, hecore.2.1, (abs_zero.trans_le (by norm_num) : |(0 : ℝ)| ≤ 3 / 4)]
    linarith [abs_sub_abs_le_abs_sub (p i) (e i), hp i]
  let g : ℝ → ℝ := fun t => u t 0 + u t 1
  have hnear : ∀ᶠ t in 𝓝 0, (X t).proj ∈ range φ ∧ u t = smoothingPoint σ (g t) ∧
      X t = smoothingBand φ σ (g t) := by
    have h0 : (X 0).proj ∈ range φ := h.source ▸ mem_range_self e
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hφ.isOpen_range.mem_nhds h0),
      (huc 0 h0).preimage_mem_nhds (hU.mem_nhds (x := u 0) (by rw [hu0]; simp [U]))] with t ht htU
    obtain ⟨hq, hX⟩ := eq_tangentMap_of_mem_support hφ hL (h.mem_support t) (hUbox htU)
      (invFun_eq ht).symm
    have := eq_smoothingPoint_of_near_end hσ hε hq htU
    exact ⟨ht, this, hX.trans (by rw [smoothingBand, ← this])⟩
  have hsmooth : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ g t := by
    filter_upwards [eventually_eventually_nhds.2 hnear] with t ht
    let c : ℝ → M := fun w => φ (smoothingPoint σ w)
    obtain ⟨ψ, hψ, hleft⟩ := exists_contMDiffAt_leftInverse (γ := c)
      (hs.comp (contMDiff_iff_contDiff.2 (contDiff_smoothingPoint σ))) (u₀ := g t)
      ((isBandAt_smoothingBand hs hi σ (g t)).independent.ne_zero 0)
    have hgc : ContinuousAt g t :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.comp
        (huc t ht.self_of_nhds.1)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousAt.comp
          (huc t ht.self_of_nhds.1))
    have hpt : c (g t) = (X t).proj :=
      (congrArg (fun p => p.proj) ht.self_of_nhds.2.2).symm
    rw [hpt] at hψ
    refine (contMDiffAt_iff_contDiffAt.1 (hψ.comp t
      (((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)) _).comp t
        (h.band t).smooth))).congr_of_eventuallyEq ?_
    filter_upwards [hgc.eventually hleft, ht] with s hs' hs''
    simp only [comp_apply, hs''.2.2]
    exact hs'.symm
  have hX : X =ᶠ[𝓝 0] fun t => smoothingBand φ σ (g t) := hnear.mono fun t ht => ht.2.2
  have hg0 : g 0 = ε * (3 / 4) := by
    simp only [g, hu0, e, smoothingPoint_zero, smoothingPoint_one]; ring
  have hd : DifferentiableAt ℝ g 0 := hsmooth.self_of_nhds.differentiableAt (by simp)
  have hne : deriv g 0 ≠ 0 := fun hz => by
    refine ((h.band 0).congr hX.symm).independent.ne_zero 0 ?_
    have hγ : MDifferentiableAt 𝓘(ℝ) I (fun w => φ (smoothingPoint σ w)) (g 0) :=
      (hs.comp (contMDiff_iff_contDiff.2 (contDiff_smoothingPoint σ))).mdifferentiableAt (by simp)
    show curveVelocity I ((fun w => φ (smoothingPoint σ w)) ∘ g) 0 = 0
    rw [curveVelocity_comp hγ hd, hz, zero_smul]
  refine ⟨g, hsmooth, hg0, lt_of_le_of_ne ?_ (mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num)
    hne).symm, hX⟩
  -- after the start the piece is outside the middle, so it moves outwards
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hd.hasDerivAt.const_mul ε)).mono_left
    (nhdsGT_le_nhdsNE 0)) ?_
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds h.pos),
    nhdsWithin_le_nhds (hd.continuousAt.eventually (Metric.ball_mem_nhds (g 0)
      (show (0 : ℝ) < 1 / 4 by norm_num)))] with t ⟨_, _, ht⟩ htpos htT htg
  have hout : 3 / 4 < |g t| := lt_of_not_ge fun hle => h.avoid t ⟨htpos, htT⟩
    ⟨_, smoothingPoint_mem_core hσ hle, (congrArg (fun p => p.proj) ht).symm⟩
  rw [slope_def_field, sub_zero]
  refine div_nonneg ?_ (le_of_lt htpos)
  rw [Real.dist_eq, hg0, abs_lt] at htg
  rw [hg0]
  rcases hε with rfl | rfl <;> rcases lt_abs.1 hout with h' | h' <;> linarith [htg.1, htg.2]

end IsOuterPiece

/-- An arc of the smoothing joins the end of one outer piece smoothly to the start of another. -/
lemma exists_bridge (hφ : IsOpenEmbedding φ) (hs : ContMDiff (𝓡 3) I ∞ φ)
    (hi : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) (hL : AgreesWith φ K crossingModel L)
    (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) {x y : M}
    (hX : IsOuterPiece φ L x (φ (smoothingPoint σ (ε * (3 / 4)))) X S)
    (hY : IsOuterPiece φ L (φ (smoothingPoint σ (-ε * (3 / 4)))) y Y T) :
    ∃ (P : ℝ → TangentBundle I M) (U : ℝ), IsBandPath P U ∧
      InjOn (fun t => (P t).proj) (Icc 0 U) ∧ (P U).proj = φ (smoothingPoint σ (-ε * (3 / 4))) ∧
      P '' Icc 0 U = smoothingBand φ σ '' Icc (-(3 / 4)) (3 / 4) ∧
      P =ᶠ[𝓝 0] (fun t => X (S + t)) ∧ (fun t => P (U + t)) =ᶠ[𝓝 0] Y := by
  have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> norm_num
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨g, hg, hg0, hg', hXg⟩ := hX.reverse.exists_germ hφ hs hi hL hσ hε
  obtain ⟨f, hf, hf0, hf', hYf⟩ := hY.exists_germ hφ hs hi hL hσ hε'
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : ℝ)
  have hdG : HasDerivAt (fun t => -ε * g (-t)) (ε * deriv g 0) 0 := by
    have := ((hg.self_of_nhds.differentiableAt (by simp)).hasDerivAt.comp_of_eq 0
      (hasDerivAt_neg (0 : ℝ)) neg_zero.symm).const_mul (-ε)
    simpa [comp_def] using this
  have hdF : HasDerivAt (fun t => -ε * f t) (-ε * deriv f 0) 0 :=
    (hf.self_of_nhds.differentiableAt (by simp)).hasDerivAt.const_mul _
  obtain ⟨U, hU, h, hh, hh0, hhU⟩ := exists_increasing_blend
    (g := fun t => -ε * g (-t)) (f := fun t => -ε * f t)
    ((hneg.eventually hg).mono fun t ht => contDiffAt_const.mul (ht.comp t contDiffAt_id.neg))
    (hf.mono fun t ht => contDiffAt_const.mul ht) (by rwa [hdG.deriv]) (by rwa [hdF.deriv])
    (by simp only [neg_zero, hg0, hf0]; nlinarith)
  have hstart : h 0 = -(3 / 4) := by
    rw [hh0.self_of_nhds]; simp only [neg_zero, hg0]; linear_combination -(3 / 4) * hεε
  have hend : h U = 3 / 4 := by
    have := hhU.self_of_nhds
    simp only [add_zero] at this
    rw [this, hf0]; linear_combination (3 / 4) * hεε
  have hmono : StrictMonoOn h (Icc 0 U) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hh t ht).1.continuousAt.continuousWithinAt)
      fun t ht => (hh t (interior_subset ht)).2
  have himg : h '' Icc 0 U = Icc (-(3 / 4)) (3 / 4) := by
    rw [ContinuousOn.image_Icc_of_monotoneOn hU.le
      (fun t ht => (hh t ht).1.continuousAt.continuousWithinAt) hmono.monotoneOn, hstart, hend]
  have hinj : InjOn (fun t => (smoothingBand (I := I) φ σ (-ε * h t)).proj) (Icc 0 U) :=
    fun s hs' t ht e => hmono.injOn hs' ht (mul_left_cancel₀
      (by rcases hε with rfl | rfl <;> norm_num)
      (smoothingPoint_injective σ (hφ.injective e)))
  refine ⟨fun t => smoothingBand φ σ (-ε * h t), U,
    ⟨hU, fun t ht => ?_, hinj.mono Ico_subset_Icc_self⟩,
    hinj, by simp only [hend]; rfl, ?_, ?_, ?_⟩
  · exact (isBandAt_smoothingBand hs hi σ _).comp (u := fun t => -ε * h t)
      (contDiffAt_const.mul (hh t ht).1)
      (by
        rw [deriv_const_mul_field]
        exact mul_ne_zero (neg_ne_zero.2 (left_ne_zero_of_mul_eq_one hεε)) (hh t ht).2.ne')
  · show (smoothingBand φ σ ∘ (fun w => -ε * w) ∘ h) '' _ = _
    rw [image_comp, image_comp, himg]
    rcases hε with rfl | rfl <;> simp
  · filter_upwards [hh0, hneg.eventually hXg] with t h1 h2
    rw [h1, show -ε * (-ε * g (-t)) = g (-t) by linear_combination g (-t) * hεε, ← h2,
      sub_neg_eq_add]
  · filter_upwards [hhU, hYf] with t h1 h2
    rw [h1, show -ε * (-ε * f t) = f t by linear_combination f t * hεε, ← h2]

/-- A bridge followed by the outer piece at which it ends. -/
lemma exists_step (hφ : IsOpenEmbedding φ) (hs : ContMDiff (𝓡 3) I ∞ φ)
    (hi : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) (hL : AgreesWith φ K crossingModel L)
    (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) {x y : M}
    (hX : IsOuterPiece φ L x (φ (smoothingPoint σ (ε * (3 / 4)))) X S)
    (hY : IsOuterPiece φ L (φ (smoothingPoint σ (-ε * (3 / 4)))) y Y T) :
    ∃ (P : ℝ → TangentBundle I M) (U : ℝ), IsBandPath P U ∧
      P '' Icc 0 U = smoothingBand φ σ '' Icc (-(3 / 4)) (3 / 4) ∪ Y '' Icc 0 T ∧
      (fun t => (P t).proj) '' Ico 0 U ⊆
        φ '' (smoothingPoint σ '' Icc (-(3 / 4)) (3 / 4)) ∪ (fun t => (Y t).proj) '' Ico 0 T ∧
      P =ᶠ[𝓝 0] (fun t => X (S + t)) ∧
      (fun t => P (U + t)) =ᶠ[𝓝 0] fun t => Y (T + t) := by
  obtain ⟨P, U, hP, hinj, hend, himg, hstart, hj⟩ := exists_bridge hφ hs hi hL hσ hε hX hY
  have hproj : ∀ t ∈ Icc 0 U, (P t).proj ∈ φ '' (smoothingPoint σ '' Icc (-(3 / 4)) (3 / 4)) :=
    fun t ht => by
      obtain ⟨w, hw, e⟩ := himg ▸ mem_image_of_mem P ht
      exact ⟨_, mem_image_of_mem _ hw, congrArg (fun p => p.proj) e⟩
  have hQ : IsBandPath Y T := ⟨hY.pos, fun t _ => hY.band t, hY.injOn.mono Ico_subset_Icc_self⟩
  refine ⟨pathTrans U P Y, U + T, hP.trans hQ hj ?_, ?_, ?_,
    (pathTrans_eventuallyEq_start hP.pos).trans hstart, pathTrans_eventuallyEq_end hY.pos⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, hs', rfl⟩ ⟨t, ht, e⟩
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · refine (hinj (Ico_subset_Icc_self hs') ⟨hP.pos.le, le_rfl⟩ ?_ ▸ hs'.2).false
      exact e.symm.trans (hY.source.trans hend.symm)
    · obtain ⟨q, ⟨w, hw, rfl⟩, hq⟩ := hproj s (Ico_subset_Icc_self hs')
      exact hY.avoid t ⟨htpos, ht.2⟩
        ⟨_, smoothingPoint_mem_core hσ (abs_le.2 hw), hq.trans e.symm⟩
  · rw [image_pathTrans hP.pos.le hY.pos.le (by simpa using hj.self_of_nhds), himg]
  · rintro _ ⟨t, ht, rfl⟩
    simp only [pathTrans]
    split_ifs with h
    · exact .inl (hproj t ⟨ht.1, h.le⟩)
    · exact .inr ⟨t - U, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩

/-- Two outer pieces that go from one arc of the smoothing to the other close up to one loop. -/
lemma exists_loop (hφ : IsOpenEmbedding φ) (hs : ContMDiff (𝓡 3) I ∞ φ)
    (hi : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) (hL : AgreesWith φ K crossingModel L)
    (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (hX : IsOuterPiece φ L (φ (smoothingPoint σ (-ε * (3 / 4))))
      (φ (smoothingPoint (-σ) (ε' * (3 / 4)))) X S)
    (hY : IsOuterPiece φ L (φ (smoothingPoint (-σ) (-ε' * (3 / 4))))
      (φ (smoothingPoint σ (ε * (3 / 4)))) Y T)
    (hXY : Disjoint ((fun t => (X t).proj) '' Icc 0 S) ((fun t => (Y t).proj) '' Icc 0 T)) :
    ∃ (P : ℝ → TangentBundle I M) (U : ℝ), IsBandPath P U ∧
      (fun t => P (U + t)) =ᶠ[𝓝 0] P ∧
      P '' Icc 0 U = (smoothingBand φ (-1) '' Icc (-(3 / 4)) (3 / 4) ∪
        smoothingBand φ 1 '' Icc (-(3 / 4)) (3 / 4)) ∪ (X '' Icc 0 S ∪ Y '' Icc 0 T) := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨P, U, hP, hPi, hPp, hP0, hP1⟩ := exists_step hφ hs hi hL hσ hε hY hX
  obtain ⟨Q, V, hQ, hQi, hQp, hQ0, hQ1⟩ := exists_step hφ hs hi hL hσ' hε' hX hY
  have hj : (fun t => P (U + t)) =ᶠ[𝓝 0] Q := hP1.trans hQ0.symm
  refine ⟨pathTrans U P Q, U + V, hP.trans hQ hj ?_, ?_, ?_⟩
  · refine Disjoint.mono hPp hQp (Disjoint.union_left (Disjoint.union_right ?_ ?_)
      (Disjoint.union_right ?_ (hXY.mono (image_mono Ico_subset_Icc_self)
        (image_mono Ico_subset_Icc_self))))
    · refine (disjoint_image_iff hφ.injective).2 (Set.disjoint_left.2 ?_)
      rintro _ ⟨w, -, rfl⟩ ⟨v, -, e⟩
      exact smoothingPoint_ne hσ w v e.symm
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ ⟨t, ht, e⟩
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · exact smoothingPoint_ne hσ w _ (hφ.injective (e.symm.trans hY.source))
      · exact hY.avoid t ⟨htpos, ht.2⟩ ⟨_, smoothingPoint_mem_core hσ (abs_le.2 hw), e.symm⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, e⟩
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · exact smoothingPoint_ne hσ _ w (hφ.injective (hX.source.symm.trans e.symm))
      · exact hX.avoid t ⟨htpos, ht.2⟩ ⟨_, smoothingPoint_mem_core hσ' (abs_le.2 hw), e⟩
  · exact ((pathTrans_eventuallyEq_end hQ.pos).trans hQ1).trans
      (hP0.symm.trans (pathTrans_eventuallyEq_start hP.pos).symm)
  · rw [image_pathTrans hP.pos.le hQ.pos.le (by simpa using hj.self_of_nhds), hPi, hQi,
      union_union_union_comm]
    rcases hσ with rfl | rfl <;> simp [union_comm]

omit [IsManifold I ∞ M] in
/-- The reversed piece has the same framed points. -/
lemma image_reverse (X : ℝ → TangentBundle I M) (T : ℝ) :
    (fun t => X (T - t)) '' Icc 0 T = X '' Icc 0 T := by
  rw [← image_image X (fun t => T - t), image_const_sub_Icc, sub_self, sub_zero]

lemma disjoint_arc_piece (hφ : IsOpenEmbedding φ) (hσ : σ = 1 ∨ σ = -1) {w v : ℝ}
    (hX : IsOuterPiece φ L (φ (smoothingPoint (-σ) w)) (φ (smoothingPoint (-σ) v)) X S) :
    Disjoint (φ '' (smoothingPoint σ '' Icc (-(3 / 4)) (3 / 4)))
      ((fun t => (X t).proj) '' Icc 0 S) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨t, ht, e⟩
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact smoothingPoint_ne hσ u w (hφ.injective (e.symm.trans hX.source))
  rcases eq_or_lt_of_le ht.2 with rfl | hS
  · exact smoothingPoint_ne hσ u v (hφ.injective (e.symm.trans hX.target))
  exact hX.avoid t ⟨h0, hS⟩ ⟨_, smoothingPoint_mem_core hσ (abs_le.2 hu), e.symm⟩

/-- Two outer pieces that each return to the arc that they left close up to two loops. -/
lemma exists_two_loops (hφ : IsOpenEmbedding φ) (hs : ContMDiff (𝓡 3) I ∞ φ)
    (hi : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) (hL : AgreesWith φ K crossingModel L)
    (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (hX : IsOuterPiece φ L (φ (smoothingPoint σ (-ε * (3 / 4))))
      (φ (smoothingPoint σ (ε * (3 / 4)))) X S)
    (hY : IsOuterPiece φ L (φ (smoothingPoint (-σ) (-ε' * (3 / 4))))
      (φ (smoothingPoint (-σ) (ε' * (3 / 4)))) Y T)
    (hXY : Disjoint ((fun t => (X t).proj) '' Icc 0 S) ((fun t => (Y t).proj) '' Icc 0 T)) :
    ∃ (n : ℕ) (P : Fin n → ℝ → TangentBundle I M) (U : Fin n → ℝ), (∀ k, IsBandPath (P k) (U k)) ∧
      (∀ k, (fun t => P k (U k + t)) =ᶠ[𝓝 0] P k) ∧
      (Pairwise fun k l => Disjoint ((fun t => (P k t).proj) '' Icc 0 (U k))
        ((fun t => (P l t).proj) '' Icc 0 (U l))) ∧
      ⋃ k, P k '' Icc 0 (U k) = (smoothingBand φ (-1) '' Icc (-(3 / 4)) (3 / 4) ∪
        smoothingBand φ 1 '' Icc (-(3 / 4)) (3 / 4)) ∪ (X '' Icc 0 S ∪ Y '' Icc 0 T) := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨P, U, hP, hPi, -, hP0, hP1⟩ := exists_step hφ hs hi hL hσ hε hX hX
  obtain ⟨Q, V, hQ, hQi, -, hQ0, hQ1⟩ := exists_step hφ hs hi hL hσ' hε' hY hY
  have hproj : ∀ {R Z : ℝ → TangentBundle I M} {W A a : ℝ},
      R '' Icc 0 W = smoothingBand φ a '' Icc (-(3 / 4)) (3 / 4) ∪ Z '' Icc 0 A →
      (fun t => (R t).proj) '' Icc 0 W =
        φ '' (smoothingPoint a '' Icc (-(3 / 4)) (3 / 4)) ∪ (fun t => (Z t).proj) '' Icc 0 A := by
    intro R Z W A a e
    rw [← image_image Bundle.TotalSpace.proj R, e, image_union, image_image, image_image,
      image_image]
    rfl
  refine ⟨2, ![P, Q], ![U, V], ?_, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]; exact ⟨hP, hQ⟩
  · rw [Fin.forall_fin_two]; exact ⟨hP1.trans hP0.symm, hQ1.trans hQ0.symm⟩
  · have h : Disjoint ((fun t => (P t).proj) '' Icc 0 U) ((fun t => (Q t).proj) '' Icc 0 V) := by
      rw [hproj hPi, hproj hQi]
      refine Disjoint.union_left (Disjoint.union_right ?_ (disjoint_arc_piece hφ hσ hY))
        (Disjoint.union_right ?_ hXY)
      · refine (disjoint_image_iff hφ.injective).2 (Set.disjoint_left.2 ?_)
        rintro _ ⟨w, -, rfl⟩ ⟨v, -, e⟩
        exact smoothingPoint_ne hσ w v e.symm
      · rw [← neg_neg σ] at hX
        exact (disjoint_arc_piece hφ hσ' hX).symm
    intro k l hkl
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | exact h | exact h.symm
  · rw [show ⋃ k, (![P, Q] k) '' Icc 0 (![U, V] k) = P '' Icc 0 U ∪ Q '' Icc 0 V by
      ext; simp [Fin.exists_fin_two], hPi, hQi, union_union_union_comm]
    rcases hσ with rfl | rfl <;> simp [union_comm]

end Canon.Skein
