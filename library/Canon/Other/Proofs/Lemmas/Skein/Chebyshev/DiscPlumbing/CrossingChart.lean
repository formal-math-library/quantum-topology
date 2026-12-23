import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.DiscPlumbing.CrossingSupport
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.DiscPlumbing.WindowLift
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.CrossingData
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.LocalReparam

/-!
# A chart in which a self-crossing runs as the figure eight

At a crossing of a component of a link with itself, the trimmed chart, turned by a right angle if
the component runs along the second branch backwards, carries the component, in a suitable
parameter, as the figure eight of the disc with one or the other branch raised.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Module Filter Function

namespace Canon.Skein.DiscPlumbing

open Closure TwicePuncturedDisc Plumbing

lemma quarterTurn_symm_apply (p : EuclideanSpace ℝ (Fin 3)) :
    quarterTurn.symm p = !₂[p 1, -p 0, p 2] := rfl

lemma quarterTurn_symm_vertical : quarterTurn.symm vertical = vertical := by
  rw [ContinuousLinearEquiv.symm_apply_eq, quarterTurn_vertical]

lemma isPositiveEmbedding_quarterTurn_symm :
    IsPositiveEmbedding (standardOrientation 3) quarterTurn.symm := by
  have hdet : 0 <
      Matrix.det (Matrix.of fun i j => quarterTurn.symm (EuclideanSpace.single j 1) i) := by
    simp [Matrix.det_fin_three, quarterTurn_symm_apply]
  refine ⟨quarterTurn.symm.toHomeomorph.isOpenEmbedding, quarterTurn.symm.contDiff.contMDiff,
    finrank_euclideanSpace_fin, fun p => ?_⟩
  have := Closure.isPositiveFrame_affine 0 quarterTurn.symm hdet finrank_euclideanSpace_fin p
  simpa using this

/-- The figure eight of space is the closed crossing. -/
lemma kinkSet_zcoord : kinkSet zcoord = kink.image := by
  ext p
  rw [exists_pt p, mem_kink_image, kinkSet, mem_range]
  exact exists_congr fun t => pt_eq_iff

/-- With the other branch raised the figure eight is its transpose. -/
lemma kinkSet_switched : kinkSet (fun t => zcoord (t + 1 / 2)) = transpose '' kink.image := by
  have hz : Periodic zcoord 1 := fun t => by simp [zcoord, wcoord, sn_add_one, cn_add_one]
  rw [← kinkSet_zcoord, kinkSet, kinkSet, ← range_comp,
    ← (Equiv.addRight (1 / 2 : ℝ)).surjective.range_comp]
  refine congrArg range (funext fun t => ?_)
  simp only [comp_apply, Equiv.coe_addRight, transpose_pt, ucoord_add_half, wcoord_add_half,
    add_assoc, add_halves, hz t]

/-- The part outside the cube does not depend on the raised branch. -/
lemma kinkSet_diff_modelBox {ζ : ℝ → ℝ} (h : ζ = zcoord ∨ ζ = fun t => zcoord (t + 1 / 2)) :
    kinkSet ζ \ modelBox = outer := by
  rcases h with rfl | rfl
  · rw [kinkSet_zcoord, kink_image_diff_modelBox]
  · rw [kinkSet_switched, ← transpose_image_outer, ← kink_image_diff_modelBox,
      image_sdiff transpose_involutive.injective]
    congr 1
    ext p
    rw [mem_transpose_image, transpose_mem_modelBox]

/-- The cube meets the figure eight of space in the crossing model. -/
lemma crossingModel_inter_modelBox : crossingModel ∩ modelBox = kinkSet zcoord ∩ modelBox := by
  rw [kinkSet_zcoord, kink_image_inter_modelBox]
  rfl

/-- With the other branch raised the cube meets the figure eight in the turned crossing model. -/
lemma turned_inter_modelBox : quarterTurn '' crossingModel ∩ modelBox =
    kinkSet (fun t => zcoord (t + 1 / 2)) ∩ modelBox := by
  have hbox : transpose '' modelBox = modelBox := Set.ext fun p => by
    rw [mem_transpose_image, transpose_mem_modelBox]
  have hinj := transpose_involutive.injective
  rw [kinkSet_switched, ← transpose_image_crossingModel, ← hbox, ← image_inter hinj,
    ← image_inter hinj, kink_image_inter_modelBox]
  rfl

/-- Outside the window the figure eight is at middle height. -/
lemma zcoord_eq_zero_outside {t : ℝ} (h : 3 / 4 < |ucoord t| ∨ 3 / 4 < |wcoord t|) :
    zcoord t = 0 := by
  by_contra hz
  have hb : bend (wcoord t ^ 2) ≠ 0 := fun h0 => hz (by rw [zcoord, h0, zero_mul])
  have hw := lt_of_bend_ne_zero hb
  have hc : 1 / 2 < cn t := by
    by_contra hc
    exact hz (by rw [zcoord, smoothTransition.zero_of_nonpos (by linarith), mul_zero])
  have hq : sn t ^ 2 ≤ 1 / 4 := by
    have := wcoord_sq t
    have := sn_sq_add_cn_sq t
    nlinarith [sq_nonneg (sn t)]
  have hu : ucoord t ^ 2 = wcoord t ^ 2 := by rw [ucoord_sq, gsq_of_le hq, wcoord_sq]
  rcases h with h | h <;> nlinarith [sq_abs (ucoord t), sq_abs (wcoord t)]

/-- With either branch raised, outside the window the height is the middle one. -/
lemma height_eq_zero_outside {ζ : ℝ → ℝ} (hζ : ζ = zcoord ∨ ζ = fun t => zcoord (t + 1 / 2))
    {t : ℝ} (h : 3 / 4 < |ucoord t| ∨ 3 / 4 < |wcoord t|) : ζ t = 0 := by
  rcases hζ with rfl | rfl
  · exact zcoord_eq_zero_outside h
  · exact zcoord_eq_zero_outside (by rwa [ucoord_add_half, wcoord_add_half, abs_neg])

/-- A small parameter is near `0` or `1/2` modulo one. -/
lemma exists_near_window {t : ℝ} (h : sn t ^ 2 < 1 / 8) :
    ∃ k : ℤ, |t - k| ≤ 3 / 32 ∧ 0 < cn t ∨ |t - 1 / 2 - k| ≤ 3 / 32 ∧ cn t < 0 := by
  set n := round (2 * t)
  set s := t - n / 2 with hs
  have hs4 : |s| ≤ 1 / 4 := by
    have := abs_le.1 (abs_sub_round (2 * t))
    rw [abs_le, hs]
    constructor <;> linarith [this.1, this.2]
  have hsn : sn t ^ 2 = sn s ^ 2 ∧ cn t = (-1) ^ n * cn s := by
    have e : 2 * π * t = 2 * π * s + n * π := by rw [hs]; ring
    simp only [sn, cn, e, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi, mul_pow, and_true]
    rcases n.even_or_odd with h | h <;> simp [h.neg_one_zpow]
  have hsmall : |s| ≤ 3 / 32 := by
    by_contra hlt
    have hj := Real.mul_abs_le_abs_sin (x := 2 * π * s) (by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.pi_pos])
    rw [abs_mul, abs_of_pos Real.two_pi_pos, show 2 / π * (2 * π * |s|) = 4 * |s| by
      field_simp; ring] at hj
    have h2 : (4 * |s|) ^ 2 ≤ sn s ^ 2 := by
      rw [← sq_abs (sn s)]
      exact pow_le_pow_left₀ (by positivity) hj 2
    nlinarith [hsn.1]
  have hc : 0 < cn s := Real.cos_pos_of_mem_Ioo (by
    have := abs_le.1 hsmall
    constructor <;> nlinarith [Real.pi_pos])
  rcases n.even_or_odd with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k, .inl ⟨?_, ?_⟩⟩
    · rwa [show t - k = s by rw [hs, hk]; push_cast; ring]
    · rw [hsn.2, Even.neg_one_zpow ⟨k, hk⟩, one_mul]
      exact hc
  · refine ⟨k, .inr ⟨?_, ?_⟩⟩
    · rwa [show t - 1 / 2 - k = s by rw [hs, hk]; push_cast; ring]
    · rw [hsn.2, Odd.neg_one_zpow ⟨k, hk⟩]
      linarith

/-- On the straight part with the first branch raised the figure eight is the two lines of a
crossing. -/
lemma pt_kink_eq {t : ℝ} (h : sn t ^ 2 < 1 / 8) :
    (0 < cn t → pt (ucoord t) (wcoord t) (zcoord t) = overLine (wcoord t) ∧
      pt (ucoord t) (wcoord t) (zcoord (t + 1 / 2)) = wcoord t • EuclideanSpace.single 0 1) ∧
    (cn t < 0 → pt (ucoord t) (wcoord t) (zcoord t) = underLine (wcoord t) ∧
      pt (ucoord t) (wcoord t) (zcoord (t + 1 / 2)) =
        wcoord t • EuclideanSpace.single 1 1 + bend (wcoord t ^ 2) • vertical) := by
  have hu : ucoord t = 8 * sn t * |cn t| := by
    rw [ucoord, push_eq_zero (by linarith), add_zero,
      show 64 * cn t ^ 2 = (8 * |cn t|) ^ 2 by rw [mul_pow, sq_abs]; norm_num,
      sqrt_sq (by positivity)]
    ring
  have hcn : cn (t + 1 / 2) = -cn t := by
    simp only [cn, show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring, Real.cos_add_pi]
  have hone : ∀ {r}, r ^ 2 + sn t ^ 2 = 1 → 0 < r → smoothTransition (4 * r - 2) = 1 :=
    fun {r} hr hr0 => smoothTransition.one_of_one_le (by nlinarith)
  have hzero : ∀ {r}, r ≤ 0 → smoothTransition (4 * r - 2) = 0 :=
    fun {r} hr => smoothTransition.zero_of_nonpos (by linarith)
  have h1 := sn_sq_add_cn_sq t
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hw : ucoord t = wcoord t := by rw [hu, abs_of_pos hc, wcoord]
    simp only [zcoord, wcoord_add_half, hcn, hone (r := cn t) (by linarith) hc,
      hzero (r := -cn t) (by linarith), mul_one, mul_zero, hw]
    constructor <;> ext k <;> fin_cases k <;> simp [overLine, vertical]
  · have hw : ucoord t = -wcoord t := by rw [hu, abs_of_neg hc, wcoord]; ring
    simp only [zcoord, wcoord_add_half, hcn, hzero (r := cn t) hc.le,
      hone (r := -cn t) (by nlinarith) (by linarith), mul_one, mul_zero, hw]
    constructor <;> ext k <;> fin_cases k <;> simp [underLine, vertical]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A turned chart frames the turned points as the chart does. -/
lemma tangentMap_comp_quarterTurn_symm {f : EuclideanSpace ℝ (Fin 3) → M}
    (hf : ContMDiff (𝓡 3) I ∞ f) (p : EuclideanSpace ℝ (Fin 3)) :
    tangentMap (𝓡 3) I (f ∘ quarterTurn.symm) ⟨p, vertical⟩ =
      tangentMap (𝓡 3) I f ⟨quarterTurn.symm p, vertical⟩ := by
  rw [tangentMap_comp_at _ (hf.mdifferentiableAt (by simp))
    (quarterTurn.symm.differentiableAt.mdifferentiableAt)]
  refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show mfderiv (𝓡 3) (𝓡 3) quarterTurn.symm p vertical = vertical
  rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
  exact quarterTurn_symm_vertical

omit [FiniteDimensional ℝ E] in
/-- Agreement with a model becomes agreement with the turned model in the turned chart. -/
lemma _root_.Canon.Skein.AgreesWith.comp_quarterTurn_symm {f : EuclideanSpace ℝ (Fin 3) → M}
    (hf : ContMDiff (𝓡 3) I ∞ f) {K : Set (TangentBundle I M)}
    {T : Set (EuclideanSpace ℝ (Fin 3))} {L : FramedLink I M} (h : AgreesWith f K T L) :
    AgreesWith (f ∘ quarterTurn.symm) K (quarterTurn '' T) L := by
  have hmem : ∀ p, quarterTurn.symm p ∈ modelBox ↔ p ∈ modelBox := fun p => by
    rw [← quarterTurn_mem_modelBox, quarterTurn.apply_symm_apply]
  refine ⟨h.1.mono_right ?_, h.2.trans (congrArg (K ∪ ·) ?_)⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, (hmem p).2 hp, rfl⟩
  · simp only [localPiece, ← image_quarterTurn_inter_modelBox, image_image,
      tangentMap_comp_quarterTurn_symm hf]
    exact image_congr fun p _ => by rw [quarterTurn.symm_apply_apply]

variable [T2Space M]

/-- **The chart of a self-crossing.** Where the two strands of a crossing lie on one component,
there are a chart and a parameter of the component in which it runs as the figure eight with the
first branch raised, and then the smoothings keep their types, or with the second branch raised,
and then the smoothings are exchanged; the other components keep out of the chart. -/
theorem exists_crossingChart {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsPositiveEmbedding o φ)
    {K : Set (TangentBundle I M)} {L LA LB : FramedLink I M}
    (hL : AgreesWith φ K crossingModel L) (hA : AgreesWith φ K smoothingModelA LA)
    (hB : AgreesWith φ K smoothingModelB LB) {i : Fin L.numComponents}
    (htop : φ (overLine 0) ∈ range (L.curve i)) (hbot : φ 0 ∈ range (L.curve i)) :
    ∃ (χ : EuclideanSpace ℝ (Fin 3) → M) (K' : Set (TangentBundle I M)) (ζ : ℝ → ℝ)
      (b : ℝ → TangentBundle I M),
      IsPositiveEmbedding o χ ∧ IsFramedLinkBand (fun _ : Fin 1 => b) ∧
      range b = range (L.band i) ∧
      (∀ t, sn t ^ 2 < 1 / 8 →
        b t = tangentMap (𝓡 3) I χ ⟨pt (ucoord t) (wcoord t) (ζ t), vertical⟩) ∧
      (∀ p, χ p ∈ L.image → χ p ∈ range (L.curve i)) ∧
      (ζ = zcoord ∧ AgreesWith χ K' crossingModel L ∧ AgreesWith χ K' smoothingModelA LA ∧
          AgreesWith χ K' smoothingModelB LB ∨
        (ζ = fun t => zcoord (t + 1 / 2)) ∧ AgreesWith χ K' (quarterTurn '' crossingModel) L ∧
          AgreesWith χ K' smoothingModelB LA ∧ AgreesWith χ K' smoothingModelA LB) := by
  set f := φ ∘ trimMap with hfdef
  set K' := K ∪ outerPiece I φ
  have hf := isPositiveEmbedding_trimmed hφ
  have hL' := hL.trimmed hφ isStandardModel_crossingModel
  have hA' := hA.trimmed hφ isStandardModel_smoothingModelA
  have hB' := hB.trimmed hφ isStandardModel_smoothingModelB
  have hmemX : ∀ x, tangentMap (𝓡 3) I f ⟨overLine x, vertical⟩ ∈ L.support := fun x =>
    mem_support_trimmed hφ hL (overLine_mem_crossingModel x)
  have hmemY : ∀ x, tangentMap (𝓡 3) I f ⟨underLine x, vertical⟩ ∈ L.support := fun x =>
    mem_support_trimmed hφ hL (underLine_mem_crossingModel x)
  have hvel : ∀ {P : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ P → (∀ x, deriv P x ≠ 0) →
      ∀ x, curveVelocity I (f ∘ P) x ≠ 0 := fun {P} hP hP' x h0 => hP' x
    ((hf.bijective_mfderiv (P x)).injective
      (((curveVelocity_image_line hf.2.1 hP x).symm.trans h0).trans (map_zero _).symm))
  have hdo : ∀ x, deriv overLine x ≠ 0 := fun x h => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt x
      (contDiff_overLine.differentiable (by simp) x).hasDerivAt
    rw [h, map_zero, show (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) ∘ overLine) = id from
      funext fun x => (overLine_apply x).1] at hd
    exact one_ne_zero ((hasDerivAt_id x).unique hd)
  have hdu : ∀ x, deriv underLine x ≠ 0 := fun x h => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt x
      (contDiff_underLine.differentiable (by simp) x).hasDerivAt
    rw [h, map_zero, show (⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) ∘ underLine) = id from
      funext fun x => (underLine_apply x).2.1] at hd
    exact one_ne_zero ((hasDerivAt_id x).unique hd)
  -- the component, directed along the upper line
  obtain ⟨j, b, u, hb, hbper, hbr, hbind, hbinj, hu, hu', -, hbu⟩ := exists_param L hf.2.1
    hf.1.injective contDiff_overLine overLine_injective (hvel contDiff_overLine hdo) hmemX
  have hband : IsFramedLinkBand fun _ : Fin 1 => b :=
    ⟨fun _ => hb, fun _ => hbper, fun k l s t h => ⟨Subsingleton.elim k l, hbinj s t h⟩,
      fun _ => hbind⟩
  have hzero : ∀ {p : EuclideanSpace ℝ (Fin 3)}, (∀ k, |p k| ≤ 3 / 4) → f p = φ p :=
    fun hp => congrArg φ (trimMap_eq_self hp)
  obtain rfl : i = j := by
    obtain ⟨s, hs⟩ : b (u 0) ∈ range (L.band j) := hbr ▸ mem_range_self _
    obtain ⟨s', hs'⟩ := htop
    refine (L.isFramedLinkBand.injective i j s' s (hs'.trans ?_)).1
    rw [hs, hbu]
    refine (hzero fun k => ?_).symm
    obtain ⟨a, b, c⟩ := overLine_apply 0
    fin_cases k <;> simp [a, b, c, abs_of_nonneg (bend_nonneg _)] <;> linarith [bend_le (0 : ℝ)]
  have hcomp : range (fun t => (b t).proj) = range (L.curve i) := by
    have h := congrArg (image Bundle.TotalSpace.proj) hbr
    rwa [← range_comp, ← range_comp] at h
  have hY : range (f ∘ underLine) ⊆ range fun t => (b t).proj := by
    rw [hcomp]
    obtain ⟨j, hj⟩ := FramedLink.exists_component_of_range_subset (L' := L)
      (hf.2.1.comp contDiff_underLine.contMDiff).continuous
      (range_subset_iff.2 fun x => ⟨_, hmemY x, rfl⟩)
    obtain ⟨s, hs⟩ := hj ⟨0, rfl⟩
    obtain ⟨s', hs'⟩ := hbot
    rw [(L.isFramedLinkBand.injective i j s' s (hs'.trans ((hs.trans ?_).symm))).1]
    · exact hj
    · show f (underLine 0) = φ 0
      rw [show underLine 0 = 0 by simp [underLine]]
      exact hzero fun k => by norm_num
  obtain ⟨v, hv, hvY, hv0⟩ := exists_lift_of_range_subset
    (hf.2.1.comp contDiff_underLine.contMDiff) (hband.contMDiff_proj 0)
    (fun t => congrArg Bundle.TotalSpace.proj (hbper t))
    (hvel contDiff_underLine hdu) (fun t => (hbind t).ne_zero 0) hbinj hY
  have hbv : ∀ x, b (v x) = tangentMap (𝓡 3) I f ⟨underLine x, vertical⟩ := fun x => by
    obtain ⟨s, hs⟩ : b (v x) ∈ range (L.band i) := hbr ▸ mem_range_self _
    rw [← hs]
    refine (L.eq_band_of_mem_support (hmemY x) (j := i) (s := s) ?_).symm
    exact (hvY x).symm.trans (congrArg Bundle.TotalSpace.proj hs).symm
  have hne : ∀ x y, (b (u x)).proj ≠ (b (v y)).proj := fun x y h => by
    rw [hbu, hbv] at h
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 2)) (hf.1.injective h)
    simp only [Prod.mk.injEq] at h2
    rw [(overLine_apply x).1, (overLine_apply x).2.2, (underLine_apply y).1,
      (underLine_apply y).2.2] at h2
    rw [h2.1] at h2
    exact (bend_pos (by norm_num)).ne' h2.2
  have hfar : ∀ p, f p ∈ L.image → f p ∈ range (L.curve i) := by
    rintro p ⟨q, hq, hqp⟩
    rw [← hcomp]
    rcases mem_crossingModel_iff.1 (eq_of_proj_trimmed hφ hL hq hqp).1 with h | h
    · exact ⟨u (p 0), (congrArg Bundle.TotalSpace.proj (hbu (p 0))).trans (congrArg f h.symm)⟩
    · exact ⟨v (p 1), (congrArg Bundle.TotalSpace.proj (hbv (p 1))).trans (congrArg f h.symm)⟩
  have hsign : (∀ x, 0 < deriv v x) ∨ ∀ x, deriv v x < 0 := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne convex_univ
      (fun x _ => (hv.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
      (m := 0) fun x _ => hv0 x with h | h
    · exact .inr fun x => h x (mem_univ x)
    · exact .inl fun x => h x (mem_univ x)
  rcases hsign with hpos | hneg
  · -- the lower line runs forwards
    obtain ⟨b', hb', hbr', hwin⟩ := exists_window_band hband hu hv hu' hpos hne
    refine ⟨f, K', zcoord, b', hf, hb', hbr'.trans hbr, fun t ht => ?_, hfar,
      .inl ⟨rfl, hL', hA', hB'⟩⟩
    obtain ⟨k, h | h⟩ := exists_near_window ht
    · rw [(hwin t k).1 h.1, hbu, ((pt_kink_eq ht).1 h.2).1]
    · rw [(hwin t k).2 h.1, hbv, ((pt_kink_eq ht).2 h.2).1]
  · -- the lower line runs backwards: turn the chart
    obtain ⟨b', hb', hbr', hwin⟩ := exists_window_band hband (hv.comp contDiff_neg) hu
      (fun x => by
        rw [show v ∘ (fun p => -p) = fun p => v (-p) from rfl, deriv_comp_neg]
        exact neg_pos.2 (hneg _)) hu' fun x y h => hne y (-x) h.symm
    refine ⟨f ∘ quarterTurn.symm, K', fun t => zcoord (t + 1 / 2), b',
      isPositiveEmbedding_quarterTurn_symm.comp hf.2.1 hf.1.injective hf.isOrientationPreserving,
      hb', hbr'.trans hbr, fun t ht => ?_, fun p => hfar _,
      .inr ⟨rfl, hL'.comp_quarterTurn_symm hf.2.1,
        quarterTurn_image_smoothingModelA ▸ hA'.comp_quarterTurn_symm hf.2.1,
        quarterTurn_image_smoothingModelB ▸ hB'.comp_quarterTurn_symm hf.2.1⟩⟩
    obtain ⟨k, h | h⟩ := exists_near_window ht
    · rw [(hwin t k).1 h.1, comp_apply, hbv, ((pt_kink_eq ht).1 h.2).2,
        tangentMap_comp_quarterTurn_symm hf.2.1]
      refine congrArg _ (congrArg (fun p => (⟨p, vertical⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) ?_)
      ext k
      fin_cases k <;> simp [underLine, quarterTurn_symm_apply]
    · rw [(hwin t k).2 h.1, hbu, ((pt_kink_eq ht).2 h.2).2,
        tangentMap_comp_quarterTurn_symm hf.2.1]
      refine congrArg _ (congrArg (fun p => (⟨p, vertical⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) ?_)
      ext k
      fin_cases k <;> simp [overLine, quarterTurn_symm_apply, vertical]

end Canon.Skein.DiscPlumbing

end
