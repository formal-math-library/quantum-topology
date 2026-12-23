import Canon.Other.Proofs.Lemmas.Knot.MarkedCrossings
import Canon.Other.Proofs.Skein.Threading
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Families of bands along a framed curve

A smooth family of maps of the strip that all have a framed curve in the middle and its framing
across is, for parameters in `[0, 1]`, a family of embedded bands on a common narrower strip. The
longitudes of such a family at fixed heights form an isotopy of framed links.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Longitudes of disjoint bands form a framed link. -/
theorem isFramedLinkBand_bandLongitude {n N : ℕ} {e : Fin n → ℝ × ℝ → M} {δ : ℝ}
    (he : ∀ c, IsSmoothBand I (e c) δ)
    (hd : ∀ c c' t t' s s', |s| ≤ δ → |s'| ≤ δ → e c (t, s) = e c' (t', s') → c = c')
    {κ : Fin N → Fin n} {x : Fin N → ℝ} (hx : ∀ i j, κ i = κ j → x i = x j → i = j)
    (hxδ : ∀ j, |x j| < δ) :
    IsFramedLinkBand fun j t => bandLongitude I (e (κ j)) (x j) t := by
  have h1 := fun j => (he (κ j)).isFramedLinkBand (s := fun _ : Fin 1 => x j)
    (injective_of_subsingleton _) fun _ => hxδ j
  refine ⟨fun j => (h1 j).smooth 0, fun j => (h1 j).periodic 0, fun i j s t h => ?_,
    fun j t => (h1 j).independent 0 t⟩
  have h' : e (κ i) (s, x i) = e (κ j) (t, x j) := h
  have hc := hd _ _ _ _ _ _ (hxδ i).le (hxδ j).le h'
  obtain ⟨hs, k, hk⟩ :=
    (he (κ j)).injective s t (x i) (x j) (hxδ i).le (hxδ j).le (by rwa [hc] at h')
  exact ⟨hx i j hc hs, k, hk⟩

/-- A curve read in a chart moves with the velocity of the curve read in that chart. -/
theorem hasDerivAt_extChartAt_comp {γ : ℝ → M} {s : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) I γ s) {x : M}
    (hx : γ s ∈ (extChartAt I x).source) :
    HasDerivAt (extChartAt I x ∘ γ)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (γ s) (curveVelocity I γ s)) s := by
  have hφ : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) (γ s) :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hx)
  let D : ℝ →L[ℝ] E :=
    (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (γ s)).comp (mfderiv 𝓘(ℝ) I γ s)
  have h : HasFDerivAt (extChartAt I x ∘ γ) D s :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hφ.hasMFDerivAt.comp s hγ.hasMFDerivAt)
  exact h.hasDerivAt

/-- A family of maps of the strip along a framed curve: smooth, periodic along the curve, with
the curve in the middle and its framing across. -/
structure IsStripFamily (I : ModelWithCorners ℝ E H) (b : ℝ → TangentBundle I M)
    (G : ℝ × ℝ × ℝ → M) : Prop where
  smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ G
  periodic : ∀ u s, Periodic (fun t => G (u, t, s)) 1
  middle : ∀ u t, G (u, t, 0) = (b t).proj
  across : ∀ u t, (curveVelocity I (fun s => G (u, t, s)) 0 : E) = (b t).2

namespace IsStripFamily

variable {b : ℝ → TangentBundle I M} {G : ℝ × ℝ × ℝ → M}

omit [IsManifold I ∞ M] in
lemma smooth_slice (h : IsStripFamily I b G) (u : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => G (u, p) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff

omit [IsManifold I ∞ M] in
lemma smooth_across (h : IsStripFamily I b G) (u t : ℝ) :
    ContMDiff 𝓘(ℝ) I ∞ fun s : ℝ => G (u, t, s) :=
  h.smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contMDiff

omit [IsManifold I ∞ M] in
lemma mfderiv_slice (h : IsStripFamily I b G) (u : ℝ) (p v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => G (u, p)) p v =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I G (u, p) (((0 : ℝ), v) : ℝ × ℝ × ℝ) := by
  have hc := ((h.smooth.mdifferentiableAt (by simp)).hasMFDerivAt).comp p
    ((hasFDerivAt_const u p).prodMk (hasFDerivAt_id p)).hasMFDerivAt
  rw [show (fun p : ℝ × ℝ => G (u, p)) = G ∘ fun p => (u, id p) from rfl, hc.mfderiv]
  rfl

omit [IsManifold I ∞ M] in
lemma mfderiv_slice_across (h : IsStripFamily I b G) (u t s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => G (u, p)) (t, s) ((0, 1) : ℝ × ℝ) =
      curveVelocity I (fun s => G (u, t, s)) s := by
  have hc := (((h.smooth_slice u).mdifferentiableAt (by simp)).hasMFDerivAt).comp s
    ((hasFDerivAt_const t s).prodMk (hasFDerivAt_id s)).hasMFDerivAt
  rw [curveVelocity, show (fun s => G (u, t, s)) =
    (fun p : ℝ × ℝ => G (u, p)) ∘ fun s => (t, id s) from rfl, hc.mfderiv]
  rfl

omit [IsManifold I ∞ M] in
lemma injective_mfderiv_middle (h : IsStripFamily I b G)
    (hb : ∀ t, LinearIndependent ℝ ![curveVelocity I (fun u => (b u).proj) t, (b t).2]) (u t : ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => G (u, p)) (t, 0)) := by
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => G (u, p)) (t, 0)
  have h1 : D (1, 0) = (curveVelocity I (fun u => (b u).proj) t : E) := by
    have hc := (((h.smooth_slice u).mdifferentiableAt (by simp)).hasMFDerivAt).comp t
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℝ) t)).hasMFDerivAt
    rw [curveVelocity, show (fun u => (b u).proj) =
      (fun p : ℝ × ℝ => G (u, p)) ∘ fun t => (id t, (0 : ℝ)) from funext fun t => (h.middle u t).symm,
      hc.mfderiv]
    rfl
  have h2 : D (0, 1) = ((b t).2 : E) := (h.mfderiv_slice_across u t 0).trans (h.across u t)
  have hli : LinearIndependent ℝ (M := E) ![(curveVelocity I (fun u => (b u).proj) t : E), (b t).2] :=
    hb t
  refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
  rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
    map_smul, h1, h2] at hv
  obtain ⟨ha, hb'⟩ := LinearIndependent.pair_iff.1 hli _ _ hv
  exact Prod.ext ha hb'

/-- Near the middle each member is an immersion and the whole family is injective. -/
lemma eventually_injective (h : IsStripFamily I b G)
    (hb : ∀ t, LinearIndependent ℝ ![curveVelocity I (fun u => (b u).proj) t, (b t).2]) (u t : ℝ) :
    (∀ᶠ z in 𝓝 (u, t, (0 : ℝ)),
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => G (z.1, p)) z.2)) ∧
    ∃ N ∈ 𝓝 (u, t, (0 : ℝ)), InjOn (fun z => (z.1, G z)) N := by
  set x := G (u, t, 0)
  set φ := extChartAt I x
  have hmem : G ⁻¹' φ.source ∈ 𝓝 (u, t, (0 : ℝ)) :=
    h.smooth.continuous.continuousAt (extChartAt_source_mem_nhds (I := I) x)
  have hF : ContDiffAt ℝ ∞ (φ ∘ G) (u, t, 0) :=
    ((contMDiffAt_extChartAt (n := ∞)).comp (u, t, (0 : ℝ)) (h.smooth _)).contDiffAt
  have hslice : ∀ z, G z ∈ φ.source → DifferentiableAt ℝ (φ ∘ G) z → ∀ v,
      fderiv ℝ (φ ∘ G) z ((0 : ℝ), v) =
        mfderiv I 𝓘(ℝ, E) φ (G z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => G (z.1, p)) z.2 v) := by
    intro z hz _ v
    have hφ : MDifferentiableAt I 𝓘(ℝ, E) φ (G z) :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hz)
    have hc := hφ.hasMFDerivAt.comp z (h.smooth.mdifferentiableAt (by simp)).hasMFDerivAt
    let D : ℝ × ℝ × ℝ →L[ℝ] E :=
      (mfderiv I 𝓘(ℝ, E) φ (G z)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I G z)
    have h' : HasFDerivAt (φ ∘ G) D z := hasMFDerivAt_iff_hasFDerivAt.1 hc
    rw [h'.fderiv]
    exact congrArg _ (h.mfderiv_slice z.1 z.2 v).symm
  have hφi : ∀ z, G z ∈ φ.source → Injective (mfderiv I 𝓘(ℝ, E) φ (G z)) := fun z hz => by
    obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := I) hz
    rw [← he]
    exact e.injective
  have hinj : Injective ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (fderiv ℝ (φ ∘ G) (u, t, 0))) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨α, v⟩ := z
    obtain rfl : α = 0 := congrArg Prod.fst hz
    have h2 : fderiv ℝ (φ ∘ G) (u, t, 0) ((0 : ℝ), v) = 0 := congrArg Prod.snd hz
    have hx : G (u, t, (0 : ℝ)) ∈ φ.source := mem_of_mem_nhds (s := G ⁻¹' φ.source) hmem
    have h3 := hφi _ hx (((hslice _ hx (hF.differentiableAt (by simp)) v).symm.trans h2).trans
      (map_zero _).symm)
    exact Prod.ext rfl (h.injective_mfderiv_middle hb u t (h3.trans (map_zero _).symm))
  have hcont : ContinuousAt (fun z => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (fderiv ℝ (φ ∘ G) z)) (u, t, (0 : ℝ)) :=
    ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt).comp
      (continuousAt_const.prodMk (hF.continuousAt_fderiv (by simp)))
  refine ⟨?_, ?_⟩
  · filter_upwards [hmem, hcont.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds hinj),
      (hF.of_le (m := 1) (by simp)).eventually (by simp)] with z hz hzi hzd
    refine fun (v w : ℝ × ℝ) hvw => ?_
    have e : fderiv ℝ (φ ∘ G) z ((0 : ℝ), v) = fderiv ℝ (φ ∘ G) z ((0 : ℝ), w) :=
      (hslice z hz (hzd.differentiableAt one_ne_zero) v).trans
        ((congrArg _ hvw).trans (hslice z hz (hzd.differentiableAt one_ne_zero) w).symm)
    exact (congrArg Prod.snd (hzi (a₁ := ((0 : ℝ), v)) (a₂ := ((0 : ℝ), w)) (Prod.ext rfl e)) :)
  · obtain ⟨N, hN, hNi⟩ := injOn_nhds_of_hasStrictFDerivAt (G := fun z => (z.1, φ (G z)))
      (hasStrictFDerivAt_fst.prodMk (hF.hasStrictFDerivAt (by simp))) hinj
    refine ⟨N, hN, fun z hz w hw e => hNi hz hw ?_⟩
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by rw [e.2]⟩

omit [IsManifold I ∞ M] in
lemma injective_mfderiv_translate (h : IsStripFamily I b G) (u t s : ℝ) (k : ℤ)
    (hi : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => G (u, p)) (t + k, s))) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => G (u, p)) (t, s)) := by
  have hc := ((h.smooth_slice u).mdifferentiableAt (by simp)
      (x := ((t, s) + ((k : ℝ), (0 : ℝ))))).hasMFDerivAt.comp (t, s)
    (((hasFDerivAt_id (t, s)).add_const ((k : ℝ), (0 : ℝ))).hasMFDerivAt)
  have e : (fun p : ℝ × ℝ => G (u, p)) ∘ (fun p => id p + ((k : ℝ), (0 : ℝ))) =
      fun p : ℝ × ℝ => G (u, p) := funext fun p => by
    show G (u, (p.1 + k, p.2 + 0)) = G (u, p)
    rw [add_zero]
    have := (h.periodic u p.2).int_mul k p.1
    rwa [mul_one] at this
  rw [e] at hc
  rw [hc.mfderiv]
  intro v w hvw
  have e' : (t, s) + ((k : ℝ), (0 : ℝ)) = (t + k, s) := by simp
  refine hi ?_
  rw [← e']
  exact hvw

end IsStripFamily

variable [T2Space M]

/-- A family of bands along the components of a framed link is made of disjoint embedded bands on
a common narrower strip, for parameters in `[0, 1]`. -/
theorem FramedLink.exists_width (K : FramedLink I M) {G : Fin K.numComponents → ℝ × ℝ × ℝ → M}
    (hG : ∀ c, IsStripFamily I (K.band c) (G c)) :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1, (∀ c, IsSmoothBand I (fun p => G c (u, p)) ε) ∧
      ∀ c c' t t' s s', |s| ≤ ε → |s'| ≤ ε → G c (u, t, s) = G c' (u, t', s') → c = c' := by
  have hb := K.isFramedLinkBand.independent
  have himm : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ c,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => G c (q.1, p)) (q.2, s)) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q _ => ?_
    rw [eventually_all]
    intro c
    exact (Continuous.tendsto' (f := fun z : ℝ × ℝ × ℝ => (z.2.1, z.2.2, z.1)) (by fun_prop) (0, q)
      _ rfl).eventually ((hG c).eventually_injective (hb c) q.1 q.2).1
  have hsep : ∀ᶠ σ in 𝓝 ((0 : ℝ), (0 : ℝ)),
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ c c',
        G c (q.1, q.2.1, σ.1) = G c' (q.1, q.2.1 + q.2.2, σ.2) →
          c = c' ∧ σ.1 = σ.2 ∧ q.2.2 = 0 := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      ).eventually_forall_of_forall_eventually fun q hq => ?_
    simp only [eventually_all]
    intro c c'
    obtain ⟨u, t, h⟩ := q
    obtain ⟨-, -, h1, h2⟩ := hq
    by_cases e : G c (u, t, 0) = G c' (u, t + h, 0)
    · rw [(hG c).middle, (hG c').middle] at e
      obtain ⟨rfl, k, hk⟩ := K.isFramedLinkBand.injective c c' t (t + h) e
      obtain rfl : h = 0 := by
        have hh : h = k := by linarith
        have h3 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
        have h4 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
        have := Int.cast_lt.1 h3; have := Int.cast_lt.1 h4
        rw [hh, show k = 0 by omega, Int.cast_zero]
      obtain ⟨N, hN, hNi⟩ := ((hG c).eventually_injective (hb c) u t).2
      have k1 : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ × ℝ in 𝓝 (((0 : ℝ), (0 : ℝ)), u, t, (0 : ℝ)),
          (z.2.1, z.2.2.1, z.1.1) ∈ N :=
        (Continuous.tendsto' (by fun_prop) _ _ rfl).eventually_mem hN
      have k2 : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ × ℝ in 𝓝 (((0 : ℝ), (0 : ℝ)), u, t, (0 : ℝ)),
          (z.2.1, z.2.2.1 + z.2.2.2, z.1.2) ∈ N :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_mem hN
      filter_upwards [k1, k2] with z hz hz' e
      have := hNi hz hz' (Prod.ext rfl e)
      simp only [Prod.mk.injEq] at this
      exact ⟨rfl, this.2.2, by linarith [this.2.1]⟩
    · have hne : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ × ℝ in 𝓝 (((0 : ℝ), (0 : ℝ)), u, t, h),
          G c (z.2.1, z.2.2.1, z.1.1) ≠ G c' (z.2.1, z.2.2.1 + z.2.2.2, z.1.2) :=
        (isOpen_ne_fun ((hG c).smooth.continuous.comp (by fun_prop))
          ((hG c').smooth.continuous.comp (by fun_prop))).mem_nhds e
      filter_upwards [hne] with z hz e
      exact absurd e hz
  obtain ⟨a, ha, ha'⟩ := Metric.eventually_nhds_iff.1 himm
  obtain ⟨a₁, ha₁, ha₁'⟩ := Metric.eventually_nhds_iff.1 hsep
  refine ⟨min a a₁ / 2, by positivity, fun u hu => ?_⟩
  have hlt : ∀ s, |s| ≤ min a a₁ / 2 → |s| < a ∧ |s| < a₁ := fun s hs =>
    ⟨by linarith [min_le_left a a₁, lt_min ha ha₁], by linarith [min_le_right a a₁, lt_min ha ha₁]⟩
  have key : ∀ c c' t t' s s', |s| ≤ min a a₁ / 2 → |s'| ≤ min a a₁ / 2 →
      G c (u, t, s) = G c' (u, t', s') → c = c' ∧ s = s' ∧ ∃ k : ℤ, t' = t + k := by
    intro c c' t t' s s' hs hs' e
    set t₀ := Int.fract t
    set h := t' - t₀ - round (t' - t₀)
    have e₁ : G c (u, t₀, s) = G c (u, t, s) := by
      have := ((hG c).periodic u s).sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one] at this
    have e₂ : G c' (u, t₀ + h, s') = G c' (u, t', s') := by
      have := ((hG c').periodic u s').sub_int_mul_eq (round (t' - t₀)) (x := t')
      rw [mul_one] at this
      rw [show t₀ + h = t' - round (t' - t₀) by simp only [h]; ring]
      exact this
    obtain ⟨hc, hss, hh⟩ := ha₁' (y := (s, s')) (by
        rw [Prod.dist_eq, dist_zero_right, dist_zero_right]; exact max_lt (hlt s hs).2 (hlt s' hs').2) (u, t₀, h)
      ⟨hu, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, abs_le.1 (abs_sub_round (t' - t₀))⟩ c c'
      (e₁.trans (e.trans e₂.symm))
    refine ⟨hc, hss, round (t' - t₀) - ⌊t⌋, ?_⟩
    simp only [h] at hh
    rw [Int.cast_sub]
    linarith [Int.fract_add_floor t]
  refine ⟨fun c => ⟨by positivity, (hG c).smooth_slice u, fun s => (hG c).periodic u s,
    fun t t' s s' hs hs' e => (key c c t t' s s' hs hs' e).2, fun t s hs => ?_⟩,
    fun c c' t t' s s' hs hs' e => (key c c' t t' s s' hs hs' e).1⟩
  refine (hG c).injective_mfderiv_translate u t s (-⌊t⌋) ?_
  have := ha' (y := s) (by rw [dist_zero_right]; exact (hlt s hs).1) (u, Int.fract t)
    ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ c
  rwa [show t + ((-⌊t⌋ : ℤ) : ℝ) = Int.fract t by rw [Int.fract]; push_cast; ring]

omit [T2Space M] in
/-- The longitudes at fixed small heights of a family of bands form an isotopy. -/
theorem FramedLink.isIsotopic_bandLongitude (K : FramedLink I M)
    {G : Fin K.numComponents → ℝ × ℝ × ℝ → M} (hG : ∀ c, IsStripFamily I (K.band c) (G c))
    {ε : ℝ} (hε : ∀ u ∈ Icc (0 : ℝ) 1, (∀ c, IsSmoothBand I (fun p => G c (u, p)) ε) ∧
      ∀ c c' t t' s s', |s| ≤ ε → |s'| ≤ ε → G c (u, t, s) = G c' (u, t', s') → c = c')
    {L L' : FramedLink I M} (σ : Fin L.numComponents ≃ Fin L'.numComponents)
    {κ : Fin L.numComponents → Fin K.numComponents} {x : Fin L.numComponents → ℝ}
    (hx : ∀ i j, κ i = κ j → x i = x j → i = j) (hxε : ∀ j, |x j| < ε)
    (hL : ∀ j t, L.band j t = bandLongitude I (fun p => G (κ j) (0, p)) (x j) t)
    (hL' : ∀ j t, L'.band (σ j) t = bandLongitude I (fun p => G (κ j) (1, p)) (x j) t) :
    L.IsIsotopic L' := by
  have hτ : ∀ a, Real.smoothTransition a ∈ Icc (0 : ℝ) 1 := fun a =>
    ⟨Real.smoothTransition.nonneg a, Real.smoothTransition.le_one a⟩
  refine .rel _ _ ⟨σ, fun _ => false, fun j p =>
    bandLongitude I (fun q => G (κ j) (Real.smoothTransition p.1, q)) (x j) p.2, fun j => ?_,
    fun a => isFramedLinkBand_bandLongitude (hε _ (hτ a)).1 (hε _ (hτ a)).2 hx hxε,
    fun j t => by simp [hL], fun j t => by simp [hL']⟩
  have hV : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞
      fun p : ℝ × ℝ × ℝ => (⟨p, ((0, 0, 1) : ℝ × ℝ × ℝ)⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have hp : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2, x j) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (contDiff_snd.prodMk contDiff_const)).contMDiff
  refine ((((hG (κ j)).smooth.contMDiff_tangentMap (m := ∞) le_rfl).comp hV).comp hp).congr
    fun p => ?_
  exact congrArg (Bundle.TotalSpace.mk _) ((hG (κ j)).mfderiv_slice _ (p.2, x j) ((0, 1) : ℝ × ℝ))

end Canon

end
