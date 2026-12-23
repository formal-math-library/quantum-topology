import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.MarkedCrossings
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.PushOff
import Canon.Other.Proofs.Lemmas.Skein.FramingParity.ModelTangency
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Basic

/-!
# Shifting a link along the framing, straight in a chart

Near a ball that carries vertical framing a link may be shifted by the vertical translation of
the chart. For small shifts the linking numbers of the shifted components with the link are the
entries of the linking matrix.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.WritheForm

open FrameParity

/-- A family of loops that leaves an embedded curve along fields that are nowhere tangent misses
it for small non-zero values of the parameter. -/
lemma eventually_forall_ne {c : ℝ → E3} {P : ℝ × ℝ × ℝ → E3} (hc : Periodic c 1)
    (hinj : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k) (hcs : ContDiff ℝ ∞ c) (hP : ContDiff ℝ ∞ P)
    (hP0 : ∀ u t, P (u, 0, t) = c t) (hper : ∀ u a, Periodic (fun t => P (u, a, t)) 1)
    (hind : ∀ u t, LinearIndependent ℝ ![deriv c t, fderiv ℝ P (u, 0, t) (0, 1, 0)]) :
    ∀ᶠ a in 𝓝 (0 : ℝ), a ≠ 0 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, c s ≠ P (u, a, t) := by
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have key : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ q ∈ K, a ≠ 0 → c (q.2.1 + q.2.2) ≠ P (q.1, a, q.2.1) := by
    refine hK.eventually_forall_of_forall_eventually fun q hq => ?_
    obtain ⟨u, t, h⟩ := q
    rcases eq_or_ne h 0 with rfl | hne
    · set G : ℝ × ℝ × ℝ → ℝ × E3 := fun z => (z.1, P z)
      have hP' := (hP.differentiable (by simp) (u, 0, t)).hasFDerivAt
      set L := fderiv ℝ P (u, 0, t)
      have ht : L (0, 0, 1) = deriv c t := by
        have h1 := hP'.comp_hasDerivAt (f := fun w => (u, (0 : ℝ), w)) t
          ((hasDerivAt_const t u).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)))
        rw [show P ∘ (fun w => (u, (0 : ℝ), w)) = c from funext (hP0 u)] at h1
        exact h1.deriv.symm
      obtain ⟨N, hN, hNinj⟩ := injOn_nhds_of_hasStrictFDerivAt (G := G)
        ((contDiff_fst.prodMk hP).contDiffAt.hasStrictFDerivAt (x := (u, 0, t)) (by simp)) (by
          rw [(hasFDerivAt_fst.prodMk hP').fderiv]
          refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
          obtain ⟨α, β, γ⟩ := z
          obtain rfl : α = 0 := congrArg Prod.fst hz
          have h2 : L (0, β, γ) = 0 := congrArg Prod.snd hz
          rw [show ((0 : ℝ), β, γ) = γ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
            β • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by simp, map_add, map_smul, map_smul, ht] at h2
          obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 (hind u t) γ β h2
          simp [h3, h4])
      have h1 : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, u, t, 0), (z.2.1, z.1, z.2.2.1) ∈ N :=
        (Continuous.tendsto' (by fun_prop) _ _ rfl).eventually_mem hN
      have h2 : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, u, t, 0),
          (z.2.1, (0 : ℝ), z.2.2.1 + z.2.2.2) ∈ N :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_mem hN
      filter_upwards [h1, h2] with z hz hz' ha e
      exact ha (congrArg (fun w : ℝ × ℝ × ℝ => w.2.1)
        (hNinj hz hz' (Prod.ext rfl (e.symm.trans (hP0 _ _).symm))))
    · have hc0 : c (t + h) - P (u, 0, t) ≠ 0 := by
        rw [hP0, sub_ne_zero]
        intro e
        obtain ⟨k, hk⟩ := hinj _ _ e.symm
        obtain ⟨-, -, h1, h2⟩ := hq
        have hk' : h = k := by linarith
        subst hk'
        have : k = 0 := by
          have h3 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
          have h4 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
          have := Int.cast_lt.1 h3; have := Int.cast_lt.1 h4; omega
        exact hne (by rw [this, Int.cast_zero])
      have hcont : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
          c (z.2.2.1 + z.2.2.2) - P (z.2.1, z.1, z.2.2.1) :=
        (hcs.continuous.comp (by fun_prop)).sub (hP.continuous.comp (by fun_prop))
      filter_upwards [(hcont.continuousAt (x := (0, u, t, h))).eventually_ne hc0] with z hz _
      exact sub_ne_zero.1 hz
  filter_upwards [key] with a ha ha0 u hu s t e
  set t' := Int.fract t
  set h := s - t' - round (s - t')
  have h1 : c (t' + h) = c s := by
    rw [show t' + h = s - (round (s - t') : ℤ) * 1 by simp only [h]; ring]
    exact hc.sub_int_mul_eq _
  have h2 : P (u, a, t') = P (u, a, t) := by
    have h := (hper u a).sub_int_mul_eq ⌊t⌋ (x := t)
    rw [mul_one] at h
    exact h
  refine ha (u, t', h) ⟨hu, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
    abs_le.1 (abs_sub_round (s - t'))⟩ ha0 ?_
  rw [h1, h2]
  exact e

/-- The Gauss integral with a fixed loop is constant along a smooth family of loops that miss
it. -/
lemma gaussLinkingIntegral_eq_of_family {γ : ℝ → E3} {Q : ℝ × ℝ → E3} (hγ : ContDiff ℝ ∞ γ)
    (hγp : Periodic γ 1) (hQ : ContDiff ℝ ∞ Q) (hQp : ∀ u, Periodic (fun t => Q (u, t)) 1)
    {a b : ℝ} (hab : a ≤ b) (hne : ∀ u ∈ Icc a b, ∀ s t, γ s ≠ Q (u, t)) :
    gaussLinkingIntegral γ (fun t => Q (a, t)) = gaussLinkingIntegral γ fun t => Q (b, t) := by
  have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Icc (a := a) (b := b))
  exact gaussLinkingIntegral_eq_of_homotopy (Γ := fun _ => γ)
    (Δ := fun (u : Icc a b) t => Q (u, t)) (hγ.continuous.comp continuous_snd)
    ((hγ.continuous_deriv (by simp)).comp continuous_snd) (hQ.continuous.comp (by fun_prop))
    ((contDiff_deriv_snd (f := fun u t => Q (u, t)) hQ).continuous.comp
      (f := fun p : Icc a b × ℝ => ((p.1 : ℝ), p.2)) (by fun_prop))
    (fun u => ⟨hγ.of_le (by simp),
      (hQ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp), hγp, hQp u, hne u u.2⟩)
    ⟨a, le_rfl, hab⟩ ⟨b, hab, le_rfl⟩

/-- The point over a framed point shifted by `ε`: inside a chart along the vertical of the chart,
outside along the framing, cut off by `χ`. -/
def modifiedPush (φ : E3 → E3) (χ : E3 → ℝ) (ε : ℝ) (x : TangentBundle (𝓡 3) E3) : E3 :=
  x.proj + χ x.proj • (φ (invFun φ x.proj + ε • vertical) - x.proj) +
    (ε * (1 - χ x.proj)) • (show E3 from x.2)

/-- The vertical shift in a chart, cut off. -/
def chartShift (φ : E3 → E3) (χ : E3 → ℝ) (z : ℝ × E3) : E3 :=
  χ z.2 • (φ (invFun φ z.2 + z.1 • vertical) - z.2)

variable {o : ManifoldOrientation (𝓡 3) E3} {φ : E3 → E3} {χ : E3 → ℝ}

lemma contDiff_chartShift (hφ : IsPositiveEmbedding o φ) (hχ : ContDiff ℝ ∞ χ)
    (hsupp : tsupport χ ⊆ range φ) : ContDiff ℝ ∞ (chartShift φ χ) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z.2 ∈ tsupport χ
  · obtain ⟨q, hq⟩ := hsupp hz
    have hi : ContDiffAt ℝ ∞ (invFun φ) z.2 := hq ▸
      (contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv q)).contDiffAt
    exact (hχ.contDiffAt.comp z contDiffAt_snd).smul
      (((contDiff_of_isPositiveEmbedding hφ).contDiffAt.comp z
        ((hi.comp z contDiffAt_snd).add (contDiffAt_fst.smul contDiffAt_const))).sub contDiffAt_snd)
  · refine (contDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.1 hz)] with w hw
    simp [chartShift, hw]

lemma chartShift_zero (hφ : IsPositiveEmbedding o φ) (hsupp : tsupport χ ⊆ range φ) (x : E3) :
    chartShift φ χ (0, x) = 0 := by
  by_cases hx : χ x = 0
  · simp [chartShift, hx]
  · obtain ⟨q, rfl⟩ := hsupp (subset_tsupport χ hx)
    simp [chartShift, leftInverse_invFun hφ.1.injective q]

variable {K : Set (TangentBundle (𝓡 3) E3)} {S : Set E3} {L : FramedLink (𝓡 3) E3}

/-- On the link the cut off shift starts along the cut off framing. -/
lemma hasDerivAt_chartShift (hφ : IsPositiveEmbedding o φ) (hL : AgreesWith φ K S L)
    (hsupp : tsupport χ ⊆ φ '' modelBox) (j : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (fun a => chartShift φ χ (a, L.curve j t))
      (χ (L.curve j t) • framing L j t) 0 := by
  by_cases hx : χ (L.curve j t) = 0
  · simpa [chartShift, hx] using hasDerivAt_const (0 : ℝ) (0 : E3)
  · obtain ⟨q, hq, e⟩ := hsupp (subset_tsupport χ hx)
    have hi : invFun φ (L.curve j t) = q := e ▸ leftInverse_invFun hφ.1.injective q
    rw [framing_of_agreesWith hφ hL hq e]
    simp only [chartShift, hi]
    have h : HasDerivAt (fun a : ℝ => q + a • vertical) vertical 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add q
    exact ((((contDiff_of_isPositiveEmbedding hφ).differentiable (by simp) q).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (x := (0 : ℝ)) h (by simp)).sub_const
        (L.curve j t)).const_smul (χ (L.curve j t))

/-- For small shifts, straight in the chart, the linking numbers of the shifted components with
the link are the entries of the linking matrix. -/
theorem eventually_linkingNumber_modifiedPush (hφ : IsPositiveEmbedding o φ)
    (hL : AgreesWith φ K S L) (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ φ '' modelBox) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, ∃ h : AreDisjointLoops (L.curve i)
      fun t => modifiedPush φ χ ε (L.band j t),
      linkingNumber h = (toSpatial L).linkingMatrix i j := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  have hrange := hsupp.trans (image_subset_range φ modelBox)
  have hc := contDiff_curve L j
  have hv := contDiff_framing L j
  let P : ℝ × ℝ × ℝ → E3 := fun z => L.curve j z.2.2 +
    (z.2.1 * (1 - z.1 * χ (L.curve j z.2.2))) • framing L j z.2.2 +
      z.1 • chartShift φ χ (z.2.1, L.curve j z.2.2)
  have hP : ContDiff ℝ ∞ P := by
    have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.2 := contDiff_snd.comp contDiff_snd
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.1 := contDiff_fst.comp contDiff_snd
    exact ((hc.comp h2).add ((h1.mul (contDiff_const.sub
      (contDiff_fst.mul (hχ.comp (hc.comp h2))))).smul (hv.comp h2))).add
      (contDiff_fst.smul ((contDiff_chartShift hφ hχ hrange).comp (h1.prodMk (hc.comp h2))))
  have hP0 : ∀ u t, P (u, 0, t) = L.curve j t := fun u t => by
    simp [P, chartShift_zero hφ hrange]
  have hper : ∀ u a, Periodic (fun t => P (u, a, t)) 1 := fun u a t => by
    simp [P, (L.periodic_curve j) t, (periodic_framing L j) t]
  have hone : ∀ a t, P (1, a, t) = modifiedPush φ χ a (L.band j t) := fun a t => by
    simp only [P, one_mul, one_smul, chartShift, modifiedPush, FramedLink.curve, framing]
    exact add_right_comm _ _ _
  have hPa : ∀ u t, fderiv ℝ P (u, 0, t) (0, 1, 0) = framing L j t := fun u t => by
    have h1 := (hP.differentiable (by simp) (u, 0, t)).hasFDerivAt.comp_hasDerivAt
      (f := fun a => (u, a, t)) (0 : ℝ)
      ((hasDerivAt_const 0 u).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t)))
    have h2 : HasDerivAt (fun a => P (u, a, t)) (framing L j t) 0 := by
      refine (((((hasDerivAt_id (0 : ℝ)).mul_const (1 - u * χ (L.curve j t))).smul_const
        (framing L j t)).const_add (L.curve j t)).add
          ((hasDerivAt_chartShift hφ hL hsupp j t).const_smul u)).congr_deriv ?_
      module
    exact h1.unique h2
  have hloop : ∀ ε, (∀ s t, L.curve i s ≠ P (1, ε, t)) →
      AreDisjointLoops (L.curve i) fun t => modifiedPush φ χ ε (L.band j t) := fun ε hne => by
    simp only [← hone]
    exact ⟨(contDiff_curve L i).of_le (by simp),
      (hP.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).of_le (by simp),
      L.periodic_curve i, hper 1 ε, hne⟩
  rcases eq_or_ne i j with rfl | hij
  · have hind : ∀ u t, LinearIndependent ℝ
        ![deriv (L.curve i) t, fderiv ℝ P (u, 0, t) (0, 1, 0)] := fun u t => by
      rw [hPa]
      exact LinearIndependent.pair_symm_iff.1 (independent_framing L i t)
    have hne := nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (eventually_forall_ne (L.periodic_curve i)
      (fun s t e => (L.isFramedLinkBand.injective i i s t e).2) hc hP hP0 hper hind)
    filter_upwards [hne, (toSpatial L).hasPushOffLinking_framingNumber i, self_mem_nhdsWithin]
      with ε hε hk hε0
    refine ⟨hloop ε (hε (ne_of_gt hε0) 1 (right_mem_Icc.2 zero_le_one)),
      linkingNumber_eq_of_eq_intCast _ ?_⟩
    have h := gaussLinkingIntegral_eq_of_family (Q := fun p => P (p.1, ε, p.2)) hc
      (L.periodic_curve i) (hP.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun u => hper u ε) zero_le_one (hε (ne_of_gt hε0))
    simp only [hone] at h
    rw [← h, show (toSpatial L).linkingMatrix i i = (toSpatial L).framingNumber i from dif_pos rfl]
    refine Eq.trans (congrArg _ (funext fun t => ?_)) hk
    simp [P, toSpatial]
  · have hev : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        L.curve i p.1 ≠ P (1, a, p.2) := by
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p _ => ?_
      have hcont : Continuous fun z : ℝ × ℝ × ℝ => L.curve i z.2.1 - P (1, z.1, z.2.2) :=
        ((contDiff_curve L i).continuous.comp (by fun_prop)).sub (hP.continuous.comp (by fun_prop))
      refine ((hcont.continuousAt (x := (0, p))).eventually_ne ?_).mono fun z hz =>
        sub_ne_zero.1 hz
      rw [sub_ne_zero, hP0]
      exact fun e => hij (L.isFramedLinkBand.injective i j _ _ e).1
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hne : ∀ a ∈ Ico (0 : ℝ) δ, ∀ s t, L.curve i s ≠ P (1, a, t) := fun a ha s t => by
      obtain ⟨s', hs', es⟩ := (L.periodic_curve i).exists_mem_Ico₀ one_pos s
      obtain ⟨t', ht', et⟩ := (hper 1 a).exists_mem_Ico₀ one_pos t
      rw [es, et]
      exact hball a (by simpa [Real.dist_eq, abs_of_nonneg ha.1] using ha.2) (s', t')
        ⟨Ico_subset_Icc_self hs', Ico_subset_Icc_self ht'⟩
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    refine ⟨hloop ε (hne ε ⟨hε.1.le, hε.2⟩), linkingNumber_eq_of_eq_intCast _ ?_⟩
    have h := gaussLinkingIntegral_eq_of_family (Q := fun p => P (1, p)) (contDiff_curve L i)
      (L.periodic_curve i) (hP.comp (contDiff_const.prodMk contDiff_id)) (hper 1) hε.1.le
      fun a ha => hne a ⟨ha.1, ha.2.trans_lt hε.2⟩
    simp only [hP0, hone] at h
    rw [← h, show (toSpatial L).linkingMatrix i j = (toSpatial L).toLink.linkingNumber hij from
      dif_neg hij]
    exact (linkingNumber_cast ((toSpatial L).toLink.areDisjointLoops hij)).symm

end Canon.Skein.WritheForm
