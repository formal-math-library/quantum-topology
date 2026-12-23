import Canon.Other.Proofs.Lemmas.Analysis.SchwarzReflection
import Canon.Other.Proofs.Lemmas.Topology.Plane.AnalyticLine
import Canon.Other.Proofs.Lemmas.Topology.Plane.CollarPushSmooth

/-!
# Straightening the boundary of a Jordan domain

A Jordan domain with collars on finitely many boundary arcs, smooth off the arcs only, is the image
of the closed disc under a homeomorphism which is a diffeomorphism with positive Jacobian on the
open disc and which in the coordinates of each collar is smooth with bijective differential up to
its arc. Thus any smooth structure on the open domain with the arcs added is the standard one.

The proof removes thin bands whose inner edges are analytic, maps the disc conformally onto the
rest, reflects across the analytic edges and pushes back.

## Main results

* `Canon.BoundaryCollar.exists_pushWidth`: separated thin bands.
* `Canon.BoundaryCollar.exists_straightening`: the straightening theorem.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology ContDiff ComplexConjugate

namespace Canon

/-- An injective continuous map of the closed disc which is a conformal map on the open disc and
takes an analytic boundary line into the circle is analytic with invertible derivative across the
line. -/
lemma exists_localInverse_cayley {g G : ℂ → ℂ} {x : ℂ} {ζ : ℂ} {N : Set ℂ} (hx : x.im = 0)
    (hN : N ∈ 𝓝 x) (hcont : ContinuousOn (fun z => G (g z)) (N ∩ {z | 0 ≤ z.im}))
    (hdiff : DifferentiableOn ℂ (fun z => G (g z)) (N ∩ {z | 0 < z.im}))
    (hlt : ∀ z ∈ N, 0 < z.im → ‖G (g z)‖ < 1) (heq : ∀ z ∈ N, z.im = 0 → ‖G (g z)‖ = 1)
    (hζ : G (g x) = ζ) :
    ∃ K : ℂ → ℂ, ContDiffAt ℂ ∞ K ζ ∧ K ζ = x ∧ deriv K ζ ≠ 0 ∧
      ∀ᶠ z in 𝓝[{z | 0 ≤ z.im}] x, K (G (g z)) = z := by
  have hζ1 : ‖ζ‖ = 1 := hζ ▸ heq x (mem_of_mem_nhds hN) hx
  have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ1
  have hx' : x ∈ N ∩ {z | 0 ≤ z.im} := ⟨mem_of_mem_nhds hN, hx.ge⟩
  have hc : ContinuousWithinAt (fun z => G (g z)) {z | 0 ≤ z.im} x :=
    (hcont x hx').mono_of_mem_nhdsWithin (inter_mem (nhdsWithin_le_nhds hN) self_mem_nhdsWithin)
  obtain ⟨W, hW, hWne⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (hc.eventually_mem ((isOpen_compl_singleton (x := -ζ)).mem_nhds (by
      show G (g x) ∈ ({-ζ}ᶜ : Set ℂ)
      rw [hζ, mem_compl_singleton_iff]
      exact fun h => hζ0 (by linear_combination h / 2))))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 (inter_mem hN hW)
  have hne : ∀ z ∈ ball x r, 0 ≤ z.im → G (g z) ≠ -ζ := fun z hz h =>
    hWne ⟨(hball hz).2, h⟩
  -- the Cayley map at `ζ`
  set M : ℂ → ℂ := fun w => I * (ζ - w) / (ζ + w)
  have hden : ∀ w, w ≠ -ζ → ζ + w ≠ 0 := fun w hw h => hw (by linear_combination h)
  have hMd : ∀ w, w ≠ -ζ → DifferentiableAt ℂ M w := fun w hw =>
    ((differentiableAt_id.const_sub ζ).const_mul I).div (differentiableAt_id.const_add ζ)
      (hden w hw)
  have hMim : ∀ w, (M w).im = (normSq ζ - normSq w) / normSq (ζ + w) := fun w => by
    simp only [M, div_im, mul_re, mul_im, I_re, I_im, sub_re, sub_im, add_re, add_im, normSq_apply]
    ring
  have hsym : ∀ z ∈ ball x r, conj z ∈ ball x r := fun z hz => by
    rw [mem_ball, Complex.dist_eq] at hz ⊢
    rwa [← conj_eq_iff_im.2 hx, ← map_sub, Complex.norm_conj]
  have hN' : ball x r ⊆ N := fun z hz => (hball hz).1
  set H := schwarzExtension (fun z => M (G (g z)))
  have hH : DifferentiableOn ℂ H (ball x r) := by
    refine differentiableOn_schwarzExtension isOpen_ball hsym ?_ ?_ fun z hz h => ?_
    · exact fun z hz => ContinuousAt.comp_continuousWithinAt (g := M)
        (f := fun z => G (g z)) (hMd _ (hne z hz.1 hz.2)).continuousAt
        ((hcont z ⟨hN' hz.1, hz.2⟩).mono (inter_subset_inter_left _ hN'))
    · exact fun z hz => (DifferentiableAt.comp_differentiableWithinAt (g := M)
        (f := fun z => G (g z)) z
        (hMd _ (hne z hz.1 (le_of_lt hz.2)))
        ((hdiff z ⟨hN' hz.1, hz.2⟩).mono (inter_subset_inter_left _ hN')))
    · rw [hMim, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hζ1, heq z (hN' hz) h]
      simp
  have hHx : H x = 0 := by
    simp [H, schwarzExtension_of_nonneg hx.ge, M, hζ]
  have hHan : AnalyticAt ℂ H x :=
    hH.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hH' : deriv H x ≠ 0 := by
    refine deriv_ne_zero_of_im_pos hx (by rw [hHx]; rfl) hHan ?_
    filter_upwards [ball_mem_nhds x hr] with z hz him
    simp only [H, schwarzExtension_of_nonneg him.le, hMim]
    refine div_pos ?_ (normSq_pos.2 (hden _ (hne z hz him.le)))
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hζ1]
    nlinarith [hlt z (hN' hz) him, norm_nonneg (G (g z))]
  have hHs : ContDiffAt ℂ ∞ H x := hHan.contDiffAt
  set A : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hH')
  have hHd : HasFDerivAt H (A : ℂ →L[ℂ] ℂ) x := by
    have := hHan.differentiableAt.hasDerivAt.hasFDerivAt
    exact this.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [A])
  set Linv := hHs.localInverse hHd (by simp)
  have hLx : Linv 0 = x := hHx ▸ hHs.localInverse_apply_image hHd (by simp)
  have hMζ : M ζ = 0 := by simp [M]
  have hζne : ζ ≠ -ζ := fun h => hζ0 (by linear_combination h / 2)
  have hMs : ContDiffAt ℂ ∞ M ζ :=
    (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).div
      (contDiffAt_const.add contDiffAt_id) (hden _ hζne)
  have hLs : ContDiffAt ℂ ∞ Linv (M ζ) := by
    rw [hMζ, ← hHx]; exact hHs.to_localInverse hHd (by simp)
  have hleft : ∀ᶠ z in 𝓝 x, Linv (H z) = z :=
    (hHs.hasStrictFDerivAt' hHd (by simp)).eventually_left_inverse
  refine ⟨fun w => Linv (M w), hLs.comp ζ hMs, by simp only [hMζ, hLx], ?_, ?_⟩
  · have h1 : HasDerivAt M (I * (-1) * (ζ + ζ) / (ζ + ζ) ^ 2) ζ := by
      refine HasDerivAt.congr_deriv (f' := (I * -1 * (ζ + ζ) - I * (ζ - ζ) * 1) / (ζ + ζ) ^ 2)
        ?_ (by simp)
      exact (((hasDerivAt_id ζ).const_sub ζ).const_mul I).div ((hasDerivAt_id ζ).const_add ζ)
        (hden _ hζne)
    have h2 : HasDerivAt Linv (deriv H x)⁻¹ (M ζ) := by
      rw [hMζ]
      refine HasDerivAt.of_local_left_inverse (g := Linv) (f := H) ?_ ?_ hH' ?_
      · exact (hMζ ▸ hLs).continuousAt
      · rw [hLx]; exact hHan.differentiableAt.hasDerivAt
      · have := (hHs.hasStrictFDerivAt' hHd (by simp)).eventually_right_inverse
        rwa [hHx] at this
    rw [show deriv (fun w => Linv (M w)) ζ = _ from (h2.comp ζ h1).deriv]
    refine mul_ne_zero (inv_ne_zero hH') ?_
    simp [I_ne_zero, ← two_mul, hζ0]
  · filter_upwards [nhdsWithin_le_nhds hleft, self_mem_nhdsWithin] with z hz him
    simpa [H, schwarzExtension_of_nonneg (show 0 ≤ z.im from him)] using hz

namespace BoundaryCollar

variable {U : Set ℂ} {ι : Type*} [Finite ι] (c : ι → BoundaryCollar U)

/-- Collars whose open arcs miss the other closed arcs have separated thin bands. -/
theorem exists_pushWidth (hU : IsOpen U)
    (hd : Pairwise fun i j => Disjoint (c i).arc (c j).closedArc) :
    ∃ w : ι → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (w i)) ∧ (∀ i, (c i).IsThin (w i)) ∧
      Pairwise fun i j => Disjoint (c i '' bandDomain (w i)) ((c j).band (w j)) := by
  choose w₀ hw₀ hthin₀ _ using fun i => (c i).exists_thin (P := fun _ _ => True)
    (fun _ _ _ _ _ _ => trivial) fun s => ⟨1, one_pos, Eventually.of_forall fun _ => trivial⟩
  have hK : ∀ i, IsClosed (⋃ (j : ι) (_ : j ≠ i), (c j).band (w₀ j)) := fun i =>
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
      ((hthin₀ j).isCompact_band (hw₀ j).continuous).isClosed
  choose w hw hthin hP using fun i => (c i).exists_thin
    (P := fun s e => e < 1 ∧ e ≤ w₀ i s ∧
      ∀ t ∈ Icc 0 e, c i (s, t) ∉ ⋃ (j : ι) (_ : j ≠ i), (c j).band (w₀ j))
    (fun s e e' _ hle h => ⟨hle.trans_lt h.1, hle.trans h.2.1,
      fun t ht => h.2.2 t ⟨ht.1, ht.2.trans hle⟩⟩) fun s => by
    have hout : c i (s, 0) ∉ ⋃ (j : ι) (_ : j ≠ i), (c j).band (w₀ j) := fun h => by
      obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hd hj.symm) ⟨s, rfl⟩
        (band_inter_frontier hU (hthin₀ j) ⟨hmem, (c i).base_mem_frontier s⟩)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((c i).continuousOn _
      (mk_zero_mem_halfStrip s) ((hK i).isOpen_compl.mem_nhds hout))
    have hev : ∀ᶠ x in 𝓝 s, w₀ i s / 2 < w₀ i x :=
      (hw₀ i).continuous.continuousAt.eventually_const_lt (half_lt_self (hthin₀ i s).1)
    refine ⟨min (r / 2) (w₀ i s / 2), lt_min (half_pos hr) (half_pos (hthin₀ i s).1), ?_⟩
    filter_upwards [ball_mem_nhds s hr, hev] with x hx hx'
    have h1 : min (r / 2) (w₀ i s / 2) < 1 :=
      (min_le_right _ _).trans_lt (by linarith [(hthin₀ i s).2.1, (hthin₀ i s).1])
    refine ⟨h1, (min_le_right _ _).trans hx'.le, fun t ht => ?_⟩
    refine hball ⟨?_, ⟨ht.1, ht.2.trans_lt h1⟩⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hx, ?_⟩
    simp only [Real.dist_0_eq_abs, abs_of_nonneg ht.1]
    exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  refine ⟨w, hw, hthin, fun i j hij => disjoint_left.2 ?_⟩
  rintro _ ⟨⟨s, t⟩, hp, rfl⟩ hmem
  refine (hP i s).2.2 t hp (mem_iUnion₂.2 ⟨j, hij.symm, ?_⟩)
  exact hmem.imp (fun ⟨q, hq, hqe⟩ => ⟨q, ⟨hq.1, hq.2.trans (hP j q.1).2.1⟩, hqe⟩) id

/-- **Straightening theorem.** A Jordan domain with collars of finitely many boundary arcs is
parametrised by the closed disc so that the parametrisation is a diffeomorphism with positive
Jacobian inside and, in the coordinates of each collar, smooth with bijective differential at the
arc. -/
theorem exists_straightening (hU : IsJordanDomain U)
    (hd : Pairwise fun i j => Disjoint (c i).arc (c j).closedArc) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      F '' ball 0 1 = U ∧ F '' sphere 0 1 = frontier U ∧ F '' closedBall 0 1 = closure U ∧
      ContDiffOn ℝ ∞ F (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, 0 < planeWedge (fderiv ℝ F z 1) (fderiv ℝ F z I)) ∧
      ∀ i ζ s, ‖ζ‖ = 1 → F ζ = c i (s, 0) →
        ∃ G : ℂ → ℝ × ℝ, (∀ᶠ w in 𝓝 ζ, ContDiffAt ℝ ∞ G w) ∧ G ζ = (s, 0) ∧
          Bijective (fderiv ℝ G ζ) ∧
          ∀ᶠ w in 𝓝[closedBall 0 1] ζ, G w ∈ halfStrip ∧ c i (G w) = F w := by
  obtain ⟨w, hw, hthin, hsep⟩ := exists_pushWidth c hU.isOpen hd
  choose l g hl hlw hg hline using fun i =>
    (c i).exists_analyticLine (hw i) (fun s => (hthin i s).1) (fun s => (hthin i s).2.1)
  have hle : ∀ i, bandDomain (fun s => 3 * l i s) ⊆ bandDomain (w i) := fun i p hp =>
    ⟨hp.1, hp.2.trans (hlw i p.1).2⟩
  have h : IsPushWidth c l := {
    contDiff := hl
    thin := fun i => (hthin i).mono (fun s => by linarith [(hlw i s).1]) fun s => (hlw i s).2
    separated := fun i j hij => (hsep hij).mono (image_mono (hle i))
      (union_subset_union_left _ (image_mono (hle j))) }
  obtain ⟨hV, hcl⟩ := h.isJordanDomain_openRemainder hU
  obtain ⟨F₀, hFc, hFi, hFd, ⟨G₀, hG₀, hG₀m, hG₀i⟩, hFV, hFS, hFcl⟩ :=
    hV.exists_conformal_closedBall
  rw [hcl] at hFcl
  have hFD : MapsTo F₀ (closedBall 0 1) (remainder c l) := fun z hz =>
    hFcl ▸ mem_image_of_mem F₀ hz
  have hinj : InjOn (fun z => push c l (F₀ z)) (closedBall 0 1) :=
    h.injOn_push.comp hFi hFD
  have himU : (fun z => push c l (F₀ z)) '' ball 0 1 = U := by
    rw [← image_image (push c l) F₀, hFV, h.openRemainder_eq hU, image_inter_preimage,
      h.image_push, inter_eq_right.2 subset_closure]
  have himcl : (fun z => push c l (F₀ z)) '' closedBall 0 1 = closure U := by
    rw [← image_image (push c l) F₀, hFcl, h.image_push]
  have hF₀' : ∀ z ∈ ball (0 : ℂ) 1, deriv F₀ z ≠ 0 := fun z hz h0 => by
    have h1 :=
      ((hG₀.differentiableAt (hV.isOpen.mem_nhds (hFV ▸ mem_image_of_mem F₀ hz))).hasDerivAt
      |>.comp z (hFd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)
    have h2 := h1.unique ((hasDerivAt_id z).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy => hG₀i.1 hy))
    rw [h0, mul_zero] at h2
    exact zero_ne_one h2
  have hFsmooth : ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ ∞ F₀ z := fun z hz =>
    ((hFd.analyticAt (isOpen_ball.mem_nhds hz)).contDiffAt (n := ∞)).restrict_scalars ℝ
  refine ⟨fun z => push c l (F₀ z), (h.continuousOn_push hU).comp hFc hFD, hinj, himU, ?_, himcl,
    ?_, ?_, ?_⟩
  · refine Eq.trans ?_ ((hinj.image_sdiff_subset ball_subset_closedBall).trans
      (by rw [himcl, himU, hU.isOpen.frontier_eq]))
    congr 1
    ext z
    simp only [mem_sphere_zero_iff_norm, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff,
      not_lt]
    exact ⟨fun e => ⟨e.le, e.ge⟩, fun e => e.1.antisymm e.2⟩
  · exact fun z hz => (((h.contDiffAt_push hU (hFV ▸ mem_image_of_mem F₀ hz)).1).comp z
      (hFsmooth z hz)).contDiffWithinAt
  · intro z hz
    obtain ⟨hp, hdet⟩ := h.contDiffAt_push hU (hFV ▸ mem_image_of_mem F₀ hz)
    have h1 : HasFDerivAt F₀ (deriv F₀ z • (1 : ℂ →L[ℝ] ℂ)) z :=
      (hFd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.complexToReal_fderiv
    rw [show fderiv ℝ (fun z => push c l (F₀ z)) z = _ from
      ((hp.differentiableAt (by simp)).hasFDerivAt.comp z h1).fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
      mul_one]
    set a := deriv F₀ z
    rw [show a = a.re • (1 : ℂ) + a.im • I by simp [Complex.re_add_im],
      show (a.re • (1 : ℂ) + a.im • I) * I = (-a.im) • (1 : ℂ) + a.re • I by
        apply Complex.ext <;> simp, planeWedge_map]
    refine mul_pos ?_ hdet
    nlinarith [normSq_pos.2 (hF₀' z hz), normSq_apply a]
  · intro i ζ s hζ hFζ
    have hζc : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
    have hl0 := h.pos i s
    have hbase : (s, l i s) ∈ bandDomain fun s => 3 * l i s :=
      ⟨hl0.le, show l i s ≤ 3 * l i s by linarith⟩
    have hrem : c i (s, l i s) ∈ remainder c l := by
      refine ⟨(c i).mapsTo_closure (h.mem_halfStrip hbase), fun hx => ?_⟩
      obtain ⟨j, r, ⟨hr, hrl⟩, hre⟩ := mem_iUnion.1 hx
      have hrb : r ∈ bandDomain fun s => 3 * l j s :=
        ⟨hr.1, hrl.le.trans (by linarith [h.pos j r.1])⟩
      obtain rfl : i = j := by_contra fun hne =>
        disjoint_left.1 (h.separated hne) (mem_image_of_mem _ hbase) (.inl ⟨r, hrb, hre⟩)
      obtain rfl := (c i).injOn hr (h.mem_halfStrip hbase) hre
      exact lt_irrefl (l i s) hrl
    have hF₀ζ : F₀ ζ = c i (s, l i s) := h.injOn_push (hFD hζc) hrem (by
      rw [h.push_apply hbase, pushStrip_base (h.pos i)]; exact hFζ)
    obtain ⟨x, hgx, hgne, hev⟩ := hline i s
    -- near `x` the upper side goes into what is left, and the axis onto its frontier
    set W := (⋃ (j : ι) (_ : j ≠ i), (c j).band fun s => 3 * l j s)ᶜ
    have hgW : ∀ᶠ z in 𝓝 (x : ℂ), g i z ∈ W :=
      (hg i).continuous.continuousAt.eventually_mem ((h.isOpen_compl_other i).mem_nhds
        (hgx ▸ h.mem_compl_other hbase))
    have hside : ∀ᶠ z in 𝓝 (x : ℂ), g i z ∈ c i '' openStrip ∧
        (0 ≤ z.im ↔ g i z ∈ remainder c l) ∧ (0 < z.im ↔ g i z ∈ openRemainder c l) := by
      filter_upwards [hgW, hev] with z hzW ⟨hzs, hge, hgt⟩
      obtain ⟨p, hp, hpz⟩ := hzs
      have hval : (c i).inv (g i z) = p := by
        rw [← hpz, (c i).inv_apply (openStrip_subset_halfStrip hp)]
      rw [hval] at hge hgt
      have hother : ∀ j ≠ i, g i z ∉ (c j).band fun s => 3 * l j s := fun j hj hmem =>
        hzW (mem_iUnion₂.2 ⟨j, hj, hmem⟩)
      refine ⟨⟨p, hp, hpz⟩, hge.trans ⟨fun hle => ?_, fun hr => ?_⟩,
        hgt.trans ⟨fun hlt => ?_, fun hv => ?_⟩⟩
      · refine ⟨hpz ▸ (c i).mapsTo_closure (openStrip_subset_halfStrip hp), fun hx => ?_⟩
        obtain ⟨j, r, ⟨hr, hrl⟩, hre⟩ := mem_iUnion.1 hx
        rcases eq_or_ne j i with rfl | hj
        · obtain rfl := (c j).injOn hr (openStrip_subset_halfStrip hp) (hre.trans hpz.symm)
          exact not_lt.2 hle hrl
        · exact hother j hj (.inl ⟨r, ⟨hr.1, hrl.le.trans (by linarith [h.pos j r.1])⟩, hre⟩)
      · exact IsPushWidth.le_of_mem_remainder hr (openStrip_subset_halfStrip hp) hpz
      · refine ⟨hpz ▸ (c i).mapsTo hp, fun hx => ?_⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        rcases eq_or_ne j i with rfl | hne
        · rcases hj with ⟨r, hr, hre⟩ | hend
          · obtain rfl := (c j).injOn ((h.thin j).mono (h.pos j)
              (fun u => by linarith [h.pos j u]) |>.bandDomain_subset hr)
              (openStrip_subset_halfStrip hp) (hre.trans hpz.symm)
            exact not_le.2 hlt hr.2
          · have hzU : g j z ∈ U := hpz ▸ (c j).mapsTo hp
            rcases hend with e | e
            · exact (hU.isOpen.frontier_eq ▸ (c j).left_mem_frontier).2 (e ▸ hzU)
            · exact (hU.isOpen.frontier_eq ▸ (c j).right_mem_frontier).2 (e ▸ hzU)
        · exact hother j hne (h.mem_band_of_mem_band hj)
      · exact lt_of_not_ge fun hle => hv.2 (mem_iUnion.2 ⟨i, .inl ⟨p, ⟨hp.1.le, hle⟩, hpz⟩⟩)
    obtain ⟨N, hN, hside⟩ := eventually_iff_exists_mem.1 hside
    set G := invFunOn F₀ (closedBall 0 1)
    have hGF : ∀ y ∈ remainder c l, G y ∈ closedBall (0 : ℂ) 1 ∧ F₀ (G y) = y := fun y hy =>
      ⟨invFunOn_mem (hFcl.ge hy), invFunOn_eq (hFcl.ge hy)⟩
    have hGc : ContinuousOn G (remainder c l) := by
      refine continuousOn_iff_isClosed.2 fun C hC => ⟨F₀ '' (closedBall 0 1 ∩ C),
        (((isCompact_closedBall 0 1).inter_right hC).image_of_continuousOn
          (hFc.mono inter_subset_left)).isClosed, ?_⟩
      ext y
      refine ⟨fun ⟨hy, hyU⟩ => ⟨⟨G y, ⟨(hGF y hyU).1, hy⟩, (hGF y hyU).2⟩, hyU⟩, ?_⟩
      rintro ⟨⟨z, ⟨hz, hzC⟩, rfl⟩, hyU⟩
      refine ⟨?_, hyU⟩
      show G (F₀ z) ∈ C
      rwa [hFi (hGF _ hyU).1 hz (hGF _ hyU).2]
    have hGV : EqOn G G₀ (openRemainder c l) := fun y hy => by
      refine hFi (hGF y ?_).1 (ball_subset_closedBall (hG₀m hy)) ?_
      · exact (h.openRemainder_eq hU ▸ hy).1
      · rw [(hGF y (h.openRemainder_eq hU ▸ hy).1).2, hG₀i.2 hy]
    obtain ⟨K, hK, hKζ, hK', hKinv⟩ := exists_localInverse_cayley (g := g i) (G := G) (ζ := ζ)
      (x := (x : ℂ)) (Complex.ofReal_im x) hN
      (hGc.comp (hg i).continuous.continuousOn fun z hz => (hside z hz.1).2.1.1 hz.2)
      (fun z hz => by
        have hV' := (hside z hz.1).2.2.1 hz.2
        have : DifferentiableAt ℂ (fun y => G (g i y)) z := by
          refine DifferentiableAt.comp (g := G) (f := g i) z ?_ (hg i z)
          exact (hG₀.differentiableAt (hV.isOpen.mem_nhds hV')).congr_of_eventuallyEq
            (eventually_of_mem (hV.isOpen.mem_nhds hV') hGV)
        exact this.differentiableWithinAt)
      (fun z hz him => by
        have hV' := (hside z hz).2.2.1 him
        rw [hGV hV']
        exact mem_ball_zero_iff.1 (hG₀m hV'))
      (fun z hz him => by
        have hr := (hside z hz).2.1.1 him.ge
        refine (mem_closedBall_zero_iff.1 (hGF _ hr).1).antisymm (not_lt.1 fun hlt => ?_)
        have : g i z ∈ openRemainder c l := by
          rw [← hFV, ← (hGF _ hr).2]
          exact mem_image_of_mem F₀ (mem_ball_zero_iff.2 hlt)
        exact absurd ((hside z hz).2.2.2 this) (by rw [him]; exact lt_irrefl 0))
      (by rw [hgx, ← hF₀ζ]; exact hFi (hGF _ (hFD hζc)).1 hζc (hGF _ (hFD hζc)).2)
    set Ψ : ℂ → ℂ := fun y => g i (K y)
    have hKd : HasDerivAt K (deriv K ζ) ζ :=
      (hK.differentiableAt (by simp)).hasDerivAt
    have hΨd : HasDerivAt Ψ (deriv (g i) x * deriv K ζ) ζ :=
      HasDerivAt.comp ζ (by rw [hKζ]; exact (hg i _).hasDerivAt) hKd
    have hΨζ : Ψ ζ = c i (s, l i s) := by simp only [Ψ, hKζ, hgx]
    have hp0 : (s, l i s) ∈ openStrip :=
      ⟨hl0, (h.mem_halfStrip hbase).2⟩
    have hinv := (c i).contDiffAt_inv hp0
    have hΨs : ContDiffAt ℝ ∞ Ψ ζ :=
      ((((hg i).analyticAt (K ζ)).contDiffAt (n := ∞)).comp ζ hK).restrict_scalars ℝ
    have hP := contDiff_pushStrip (hl i) (h.pos i)
    have hcomp : ∀ᶠ y in 𝓝 ζ,
        ContDiffAt ℝ ∞ (fun y => pushStrip (l i) ((c i).inv (Ψ y))) y := by
      obtain ⟨N₁, hN₁, hKN⟩ := eventually_iff_exists_mem.1
        ((hK.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num)).eventually (by simp))
      have hKa : ∀ᶠ y in 𝓝 ζ, ContDiffAt ℝ ∞ K y := by
        filter_upwards [interior_mem_nhds.2 hN₁] with y hy
        have hd : DifferentiableOn ℂ K (interior N₁) := fun z hz =>
          ((hKN z (interior_subset hz)).differentiableAt one_ne_zero).differentiableWithinAt
        exact ((hd.analyticAt (isOpen_interior.mem_nhds hy)).contDiffAt (n := ∞)).restrict_scalars ℝ
      have hO : ∀ᶠ y in 𝓝 ζ, Ψ y ∈ c i '' (openStrip ∩ univ) := by
        refine hΨs.continuousAt.eventually_mem (((c i).isOpen_image isOpen_univ).mem_nhds ?_)
        rw [hΨζ]
        exact mem_image_of_mem _ ⟨hp0, trivial⟩
      filter_upwards [hKa, hO] with y hy hy'
      obtain ⟨p, hp, hpe⟩ := hy'
      exact hP.contDiffAt.comp y (ContDiffAt.comp y (g := (c i).inv)
        (hpe ▸ (c i).contDiffAt_inv hp.1)
        ((((hg i).analyticAt (K y)).contDiffAt (n := ∞)).restrict_scalars ℝ |>.comp y hy))
    refine ⟨_, hcomp, ?_, ?_, ?_⟩
    · show pushStrip (l i) ((c i).inv (Ψ ζ)) = _
      rw [hΨζ, (c i).inv_apply (h.mem_halfStrip hbase), pushStrip_base (h.pos i)]
    · -- the three differentials are injective
      set a := deriv (g i) x * deriv K ζ
      have ha : a ≠ 0 := mul_ne_zero hgne hK'
      have h1 : HasFDerivAt Ψ (a • (1 : ℂ →L[ℝ] ℂ)) ζ := hΨd.complexToReal_fderiv
      have h2 : HasFDerivAt (c i).inv (fderiv ℝ (c i).inv (c i (s, l i s))) (Ψ ζ) := by
        rw [hΨζ]; exact (hinv.differentiableAt (by simp)).hasFDerivAt
      have h3 : HasFDerivAt (pushStrip (l i)) (fderiv ℝ (pushStrip (l i)) (s, l i s))
          ((c i).inv (Ψ ζ)) := by
        rw [hΨζ, (c i).inv_apply (h.mem_halfStrip hbase)]
        exact (hP.differentiable (by simp) _).hasFDerivAt
      have hT : fderiv ℝ (fun y => pushStrip (l i) ((c i).inv (Ψ y))) ζ =
          (fderiv ℝ (pushStrip (l i)) (s, l i s)).comp
            ((fderiv ℝ (c i).inv (c i (s, l i s))).comp (a • (1 : ℂ →L[ℝ] ℂ))) :=
        (HasFDerivAt.comp (g := pushStrip (l i)) (f := fun y => (c i).inv (Ψ y)) ζ h3
          (h2.comp ζ h1)).fderiv
      rw [hT]
      have hM : Injective (fderiv ℝ (pushStrip (l i)) (s, l i s)) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        obtain ⟨p, q, hq, h10, h01⟩ := fderiv_pushStrip (hl i) (h.pos i) (s, l i s)
        rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) by simp, map_add, map_smul,
          map_smul, h10, h01] at hv
        have e1 : v.1 = 0 := by simpa using congrArg Prod.fst hv
        have e2 : v.2 * q = 0 := by simpa [e1] using congrArg Prod.snd hv
        exact Prod.ext e1 ((mul_eq_zero.1 e2).resolve_right hq.ne')
      have hfr : Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) := by
        rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
      refine ⟨?_, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f :=
        (((fderiv ℝ (pushStrip (l i)) (s, l i s)).comp ((fderiv ℝ (c i).inv
          (c i (s, l i s))).comp (a • (1 : ℂ →L[ℝ] ℂ))) : ℂ →L[ℝ] (ℝ × ℝ)) :
          ℂ →ₗ[ℝ] (ℝ × ℝ))) hfr).1 ?_⟩ <;>
      · intro v v' hvv
        have := LeftInverse.injective ((c i).fderiv_inv_apply hp0).2 (hM hvv)
        simpa [ha] using this
    · have hΨt : Tendsto F₀ (𝓝[closedBall 0 1] ζ) (𝓝 (g i x)) := by
        rw [hgx, ← hF₀ζ]; exact hFc ζ hζc
      have hgs : ContDiffAt ℂ ∞ (g i) x := ((hg i).analyticAt _).contDiffAt
      set A : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hgne)
      have hgd : HasFDerivAt (g i) (A : ℂ →L[ℂ] ℂ) x :=
        (hg i _).hasDerivAt.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [A])
      set L := hgs.localInverse hgd (by simp)
      have hright := (hgs.hasStrictFDerivAt' hgd (by simp)).eventually_right_inverse
      have hLt : Tendsto (fun y => L (F₀ y)) (𝓝[closedBall 0 1] ζ) (𝓝 (x : ℂ)) := by
        have := (hgs.to_localInverse hgd (by simp : (∞ : WithTop ℕ∞) ≠ 0)).continuousAt.tendsto
        rw [hgs.localInverse_apply_image hgd (by simp)] at this
        exact this.comp hΨt
      obtain ⟨K₂, hK₂, hKinv⟩ := eventually_nhdsWithin_iff.1 hKinv |> eventually_iff_exists_mem.1
      filter_upwards [hΨt.eventually hright, hLt.eventually_mem hN, hLt.eventually_mem hK₂,
        hLt.eventually hgW, self_mem_nhdsWithin] with y hy hyN hyK hyW hyb
      change g i (L (F₀ y)) = F₀ y at hy
      have hrem' : g i (L (F₀ y)) ∈ remainder c l := by rw [hy]; exact hFD hyb
      have him : 0 ≤ (L (F₀ y)).im := (hside _ hyN).2.1.2 hrem'
      have hKy : K y = L (F₀ y) := by
        have := hKinv _ hyK him
        rwa [hy, show G (F₀ y) = y from hFi (hGF _ (hFD hyb)).1 hyb (hGF _ (hFD hyb)).2] at this
      show pushStrip (l i) ((c i).inv (Ψ y)) ∈ halfStrip ∧
        c i (pushStrip (l i) ((c i).inv (Ψ y))) = push c l (F₀ y)
      obtain ⟨p, hp, hpe⟩ := (hside _ hyN).1
      have hΨy : Ψ y = c i p := by simp only [Ψ, hKy, hpe]
      have hp' := openStrip_subset_halfStrip hp
      have hF₀y : F₀ y = c i p := by rw [hpe, hy]
      rw [hΨy, (c i).inv_apply hp', hF₀y]
      have hlep : l i p.1 ≤ p.2 := IsPushWidth.le_of_mem_remainder hrem' hp' hpe
      constructor
      · rcases le_total p.2 (3 * l i p.1) with h' | h'
        · exact h.mem_halfStrip (h.pushStrip_mem hlep h')
        · rw [pushStrip_of_le (h.pos i) h']; exact hp'
      · by_cases hb : p.2 ≤ 3 * l i p.1
        · rw [h.push_apply ⟨hp'.1, hb⟩]
        · rw [pushStrip_of_le (h.pos i) (le_of_not_ge hb), IsPushWidth.push_of_notMem fun j => ?_]
          rintro ⟨r, hr, hre⟩
          rcases eq_or_ne j i with rfl | hne
          · exact hb ((c j).injOn (h.mem_halfStrip hr) hp' hre ▸ hr.2)
          · exact hyW (mem_iUnion₂.2 ⟨j, hne, .inl ⟨r, hr, hre.trans hpe⟩⟩)

end BoundaryCollar

end Canon

end
