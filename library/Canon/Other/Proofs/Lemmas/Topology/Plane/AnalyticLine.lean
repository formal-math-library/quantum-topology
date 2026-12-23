import Canon.Other.Proofs.Lemmas.Analysis.Carleman
import Canon.Other.Proofs.Lemmas.Topology.Plane.CollarImage
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Analytic lines inside a collar

By Carleman approximation every thin band of a collar contains a line which is the graph of a
smooth width over the base and also the image of the real axis under an entire function that is a
local biholomorphism there, the upper half plane going above the line.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology ContDiff

namespace Canon

/-- For a map of the plane into the plane of coordinates, the sign of its height above a graph is
the sign of the imaginary part near a real point on the graph where it runs positively. -/
lemma eventually_sign_iff {φ : ℂ → ℝ × ℝ} {x : ℝ} (hφ : ContDiffAt ℝ ∞ φ x) {l : ℝ → ℝ}
    (hl : ContDiff ℝ ∞ l) (hline : ∀ᶠ u : ℝ in 𝓝 x, (φ u).2 = l (φ u).1)
    (hs : 0 < (fderiv ℝ φ x 1).1)
    (hdet : 0 < (fderiv ℝ φ x 1).1 * (fderiv ℝ φ x I).2 -
      (fderiv ℝ φ x 1).2 * (fderiv ℝ φ x I).1) :
    ∀ᶠ z in 𝓝 (x : ℂ), (0 ≤ z.im ↔ l (φ z).1 ≤ (φ z).2) ∧ (0 < z.im ↔ l (φ z).1 < (φ z).2) := by
  set q : ℂ → ℝ := fun z => (φ z).2 - l (φ z).1
  have hφd : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiableAt (by simp)).hasFDerivAt
  have hl' : HasDerivAt l (deriv l (φ x).1) (φ x).1 :=
    (hl.differentiable (by simp) _).hasDerivAt
  have hqd : HasFDerivAt q ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ φ x) -
      deriv l (φ x).1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ φ x)) x :=
    hφd.snd.sub (hl'.comp_hasFDerivAt (x : ℂ) hφd.fst)
  -- along the axis the height above the graph is constant, so its derivative vanishes
  have hq0 : ∀ᶠ u : ℝ in 𝓝 x, q u = 0 := hline.mono fun u hu => sub_eq_zero.2 hu
  have hone : (fderiv ℝ φ x 1).2 = deriv l (φ x).1 * (fderiv ℝ φ x 1).1 := by
    have h1 := hqd.comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (q ∘ Complex.ofRealCLM) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hq0
    simpa [sub_eq_zero] using h1.unique h2
  have hI : 0 < fderiv ℝ q x I := by
    rw [hqd.fderiv]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul]
    rw [hone] at hdet
    exact lt_of_not_ge fun hle => by nlinarith [mul_le_mul_of_nonneg_left hle hs.le]
  have hq : ContDiffAt ℝ ∞ q x :=
    hφ.snd.sub (hl.contDiffAt.comp (x : ℂ) hφ.fst)
  have hcont : ContinuousAt (fun z => fderiv ℝ q z I) x :=
    ((ContinuousLinearMap.apply ℝ ℝ I).continuous.continuousAt).comp
      (hq.fderiv_right (m := 0) (by simp)).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((hq.of_le (m := 1) (by exact_mod_cast le_top) |>.eventually (by simp)).and
      ((hcont.eventually_const_lt hI).and (Complex.continuous_re.continuousAt.eventually hq0)))
  refine eventually_of_mem (ball_mem_nhds _ hr) fun z hz => ?_
  set col : ℝ → ℂ := fun t => (z.re : ℂ) + t * I
  have hcol : ∀ t, (col t).re = z.re ∧ (col t).im = t := fun t => by simp [col]
  have hdist : ∀ t, |t| ≤ |z.im| → dist (col t) (x : ℂ) < r := fun t ht => by
    refine lt_of_le_of_lt ?_ (mem_ball.1 hz)
    simp only [Complex.dist_eq_re_im, hcol, ofReal_re, ofReal_im, sub_zero]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_abs t, sq_abs z.im, abs_nonneg t])
  have hmono : StrictMonoOn (fun t => q (col t)) (Icc (-|z.im|) |z.im|) := by
    have hd : ∀ t ∈ Icc (-|z.im|) |z.im|,
        HasDerivAt (fun t => q (col t)) (fderiv ℝ q (col t) I) t := fun t ht => by
      have h1 : HasDerivAt col I t := by
        simpa [col] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (z.re : ℂ)
      exact ((hball (hdist t (abs_le.2 ht))).1.differentiableAt one_ne_zero).hasFDerivAt
        |>.comp_hasDerivAt t h1
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' : t ∈ Icc (-|z.im|) |z.im| := interior_subset ht
    rw [(hd t ht').deriv]
    exact (hball (hdist t (abs_le.2 ht'))).2.1
  have hzero : q (col 0) = 0 := by simpa [col] using (hball hz).2.2
  have hzc : col z.im = z := Complex.ext (hcol _).1 (hcol _).2
  have h0 : (0 : ℝ) ∈ Icc (-|z.im|) |z.im| := ⟨neg_nonpos.2 (abs_nonneg _), abs_nonneg _⟩
  have hz' : z.im ∈ Icc (-|z.im|) |z.im| := ⟨neg_abs_le _, le_abs_self _⟩
  constructor
  · rw [← hmono.le_iff_le h0 hz', hzero, hzc, sub_nonneg]
  · rw [← hmono.lt_iff_lt h0 hz', hzero, hzc, sub_pos]

namespace BoundaryCollar

variable {U : Set ℂ} (c : BoundaryCollar U)

/-- The collar coordinates of a plane vector. -/
lemma fderiv_inv_apply {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    (∀ v, fderiv ℝ c.inv (c p) (fderiv ℝ c.toFun p v) = v) ∧
      ∀ v, fderiv ℝ c.toFun p (fderiv ℝ c.inv (c p) v) = v := by
  have hB : HasFDerivAt c.toFun (fderiv ℝ c.toFun p) p :=
    ((c.contDiffOn.contDiffAt (isOpen_openStrip.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt
  have hC : HasFDerivAt c.inv (fderiv ℝ c.inv (c p)) (c p) :=
    ((c.contDiffAt_inv hp).differentiableAt (by simp)).hasFDerivAt
  have h1 : ∀ v, fderiv ℝ c.inv (c p) (fderiv ℝ c.toFun p v) = v := fun v => by
    have h3 := (hC.comp p hB).unique ((hasFDerivAt_id p).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_openStrip.mem_nhds hp) fun q hq =>
        c.inv_apply (openStrip_subset_halfStrip hq)))
    exact congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => T v) h3
  refine ⟨h1, fun v => ?_⟩
  obtain ⟨w, rfl⟩ := (c.bijective_fderiv hp).2 v
  rw [h1]

/-- An analytic line in a thin band: a width `l` and an entire `g` that maps the real axis to the
graph of `l`, the upper side above it. -/
theorem exists_analyticLine {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hpos : ∀ s, 0 < w s)
    (hlt : ∀ s, w s < 1) :
    ∃ (l : ℝ → ℝ) (g : ℂ → ℂ), ContDiff ℝ ∞ l ∧ (∀ s, 0 < l s ∧ 3 * l s ≤ w s) ∧
      Differentiable ℂ g ∧ ∀ s, ∃ x : ℝ, g x = c (s, l s) ∧ deriv g x ≠ 0 ∧
        ∀ᶠ z in 𝓝 (x : ℂ), g z ∈ c '' openStrip ∧
          (0 ≤ z.im ↔ l (c.inv (g z)).1 ≤ (c.inv (g z)).2) ∧
          (0 < z.im ↔ l (c.inv (g z)).1 < (c.inv (g z)).2) := by
  set l₀ : ℝ → ℝ := fun s => w s / 8
  have hl₀ : ∀ s, (s, l₀ s) ∈ openStrip := fun s =>
    ⟨by positivity [hpos s], by simp only [l₀]; linarith [hlt s, hpos s]⟩
  set f : ℝ → ℂ := fun s => c (s, l₀ s)
  have hf : ContDiff ℝ ∞ f := c.contDiffOn.comp_contDiff
    (contDiff_id.prodMk (hw.div_const _)) hl₀
  set good : ℝ × ℂ × ℂ → Prop := fun v => v.2.1 ∈ c '' openStrip ∧
    w (c.inv v.2.1).1 / 16 < (c.inv v.2.1).2 ∧ (c.inv v.2.1).2 < w (c.inv v.2.1).1 / 4 ∧
    |(c.inv v.2.1).1 - v.1| < 1 ∧ 0 < (fderiv ℝ c.inv v.2.1 v.2.2).1
  have himg : IsOpen (c '' openStrip) := by simpa using c.isOpen_image isOpen_univ
  have hgood : ∀ s, ∀ᶠ v in 𝓝 (s, f s, deriv f s), good v := by
    intro s
    have hinv := c.contDiffAt_inv (hl₀ s)
    have hval : c.inv (f s) = (s, l₀ s) := c.inv_apply (openStrip_subset_halfStrip (hl₀ s))
    have hfst : ContinuousAt (fun v : ℝ × ℂ × ℂ => c.inv v.2.1) (s, f s, deriv f s) :=
      ContinuousAt.comp (g := c.inv) hinv.continuousAt
        (continuous_fst.comp continuous_snd).continuousAt
    have hder : ContinuousAt (fun v : ℝ × ℂ × ℂ => fderiv ℝ c.inv v.2.1 v.2.2)
        (s, f s, deriv f s) :=
      (ContinuousAt.comp (g := fderiv ℝ c.inv) (f := fun v : ℝ × ℂ × ℂ => v.2.1)
        (x := (s, f s, deriv f s)) (hinv.fderiv_right (m := 0) (by simp)).continuousAt
        (continuous_fst.comp continuous_snd).continuousAt).clm_apply
        (continuous_snd.comp continuous_snd).continuousAt
    refine ((continuous_fst.comp continuous_snd).continuousAt.eventually_mem
      (himg.mem_nhds ⟨_, hl₀ s, rfl⟩)).and (((hw.continuous.continuousAt.comp hfst.fst).div_const _
        |>.eventually_lt hfst.snd ?_).and
      ((hfst.snd.eventually_lt ((hw.continuous.continuousAt.comp hfst.fst).div_const _) ?_).and
      (((hfst.fst.sub continuousAt_fst).abs.eventually_lt continuousAt_const ?_).and
      (hder.fst.eventually_const_lt ?_))))
    · simp only [Function.comp, hval, l₀]; linarith [hpos s]
    · simp only [Function.comp, hval, l₀]; linarith [hpos s]
    · simp [hval]
    · have h1 : HasDerivAt (fun u => c.inv (f u)) (fderiv ℝ c.inv (f s) (deriv f s)) s :=
        (hinv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
          (hf.differentiable (by simp) s).hasDerivAt
      have h2 : HasDerivAt (fun u => c.inv (f u)) ((1 : ℝ), deriv l₀ s) s := by
        refine ((hasDerivAt_id s).prodMk
          ((hw.div_const _).differentiable (by simp) s).hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun u => ?_)
        exact c.inv_apply (openStrip_subset_halfStrip (hl₀ u))
      show 0 < (fderiv ℝ c.inv (f s) (deriv f s)).1
      rw [h1.unique h2]
      exact one_pos
  obtain ⟨e, he, he'⟩ := exists_contDiff_pos_of_local
    (P := fun s e => ∀ a b, ‖a - f s‖ < e → ‖b - deriv f s‖ < e → good (s, a, b))
    (fun s e e' _ hle h a b ha hb => h a b (ha.trans_le hle) (hb.trans_le hle)) fun s => by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hgood s)
    refine ⟨r / 2, half_pos hr, ?_⟩
    filter_upwards [ball_mem_nhds s hr, hf.continuous.continuousAt (x := s)
      (ball_mem_nhds _ (half_pos hr)), (hf.continuous_deriv (by simp)).continuousAt (x := s)
      (ball_mem_nhds _ (half_pos hr))] with u hu hu' hu'' a b ha hb
    refine hball ?_
    simp only [Prod.dist_eq, max_lt_iff]
    rw [← dist_eq_norm] at ha hb
    exact ⟨hu, (dist_triangle _ (f u) _).trans_lt (by linarith [mem_ball.1 hu']),
      (dist_triangle _ (deriv f u) _).trans_lt (by linarith [mem_ball.1 hu''])⟩
  obtain ⟨g, hg, happrox⟩ := exists_entire_approx (hf.of_le (by simp)) he.continuous
    fun t => (he' t).1
  have hgx : ∀ x : ℝ, good (x, g x, deriv g x) := fun x =>
    (he' x).2 _ _ (happrox x).1 (happrox x).2
  have hgsm : ∀ z : ℂ, ContDiffAt ℝ ∞ g z := fun z =>
    ((hg.analyticAt z).contDiffAt (n := ∞)).restrict_scalars ℝ
  have hφ : ∀ x : ℝ, ContDiffAt ℝ ∞ (fun z => c.inv (g z)) x := fun x => by
    obtain ⟨p, hp, (hpe : c p = g x)⟩ := (hgx x).1
    exact ContDiffAt.comp (x : ℂ) (g := c.inv) (hpe ▸ c.contDiffAt_inv hp) (hgsm x)
  set σ : ℝ → ℝ := fun x => (c.inv (g x)).1
  set τ : ℝ → ℝ := fun x => (c.inv (g x)).2
  have hφ' : ∀ x : ℝ, ContDiffAt ℝ ∞ (fun u : ℝ => c.inv (g u)) x := fun x =>
    ContDiffAt.comp x (g := fun z => c.inv (g z)) (hφ x) Complex.ofRealCLM.contDiff.contDiffAt
  have hσd : ∀ x : ℝ, HasDerivAt (fun u : ℝ => c.inv (g u))
      (fderiv ℝ c.inv (g x) (deriv g x)) x := fun x => by
    obtain ⟨p, hp, (hpe : c p = g x)⟩ := (hgx x).1
    have h1 : HasDerivAt (fun u : ℝ => g u) (deriv g x) x :=
      (hg x).hasDerivAt.comp_ofReal
    exact (hpe ▸ (c.contDiffAt_inv hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x h1
  have hσ : ContDiff ℝ ∞ σ := contDiff_iff_contDiffAt.2 fun x => (hφ' x).fst
  have hσpos : ∀ x, 0 < deriv σ x := fun x => by
    rw [show deriv σ x = _ from (hasFDerivAt_fst.comp_hasDerivAt x (hσd x)).deriv]
    exact (hgx x).2.2.2.2
  have hσmono : StrictMono σ := strictMono_of_deriv_pos hσpos
  have hσsurj : Surjective σ := by
    have hb : ∀ x, x - 1 < σ x ∧ σ x < x + 1 := fun x => by
      have := abs_lt.1 (hgx x).2.2.2.1
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    exact hσ.continuous.surjective
      (tendsto_atTop_mono (fun x => (hb x).1.le)
        (tendsto_atTop_add_const_right _ (-1) tendsto_id))
      (tendsto_atBot_mono (fun x => (hb x).2.le)
        (tendsto_atBot_add_const_right _ 1 tendsto_id))
  set e₁ : ℝ ≃ₜ ℝ := (hσmono.orderIsoOfSurjective σ hσsurj).toHomeomorph
  have hsymm : ContDiff ℝ ∞ e₁.symm :=
    e₁.contDiff_symm_deriv (f' := deriv σ) (fun x => (hσpos x).ne')
      (fun x => (hσ.differentiable (by simp) x).hasDerivAt) hσ
  set l : ℝ → ℝ := fun s => τ (e₁.symm s)
  have hl : ContDiff ℝ ∞ l :=
    (contDiff_iff_contDiffAt.2 fun x => (hφ' x).snd : ContDiff ℝ ∞ τ).comp hsymm
  have hle : ∀ x, l (σ x) = τ x := fun x => by
    show τ (e₁.symm (σ x)) = τ x
    rw [show σ x = e₁ x from rfl, e₁.symm_apply_apply]
  have hσsymm : ∀ s, σ (e₁.symm s) = s := fun s => e₁.apply_symm_apply s
  refine ⟨l, g, hl, fun s => ?_, hg, fun s => ?_⟩
  · have h := hgx (e₁.symm s)
    have h1 : (c.inv (g (e₁.symm s))).1 = s := hσsymm s
    obtain ⟨-, ha, hb, -⟩ := h
    rw [h1] at ha hb
    constructor <;> simp only [l, τ] <;> linarith [hpos s]
  · set x := e₁.symm s
    have hxs : σ x = s := hσsymm s
    obtain ⟨p, hp, (hpe : c p = g x)⟩ := (hgx x).1
    have hval : c.inv (g x) = p := by rw [← hpe, c.inv_apply (openStrip_subset_halfStrip hp)]
    have hd := (hgx x).2.2.2.2
    have hne : deriv g x ≠ 0 := fun h0 => by simp [h0] at hd
    refine ⟨x, ?_, hne, ?_⟩
    · rw [← hpe]
      congr 1
      rw [← hxs, hle]
      exact Prod.ext (congrArg Prod.fst hval).symm (congrArg Prod.snd hval).symm
    have hgf : HasFDerivAt g ((deriv g x) • (1 : ℂ →L[ℝ] ℂ)) (x : ℂ) :=
      (hg x).hasDerivAt.complexToReal_fderiv
    set C := fderiv ℝ c.inv (g x)
    have hφd : fderiv ℝ (fun z => c.inv (g z)) x = C.comp ((deriv g x) • (1 : ℂ →L[ℝ] ℂ)) :=
      ((hpe ▸ (c.contDiffAt_inv hp).differentiableAt (by simp)).hasFDerivAt.comp _ hgf).fderiv
    have hsign := eventually_sign_iff (hφ x) hl
      (Eventually.of_forall fun u => (hle u).symm)
      (by rw [hφd]; simpa using hd)
      (by
        rw [hφd]
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          one_apply_eq_self, smul_eq_mul, mul_one]
        set B := fderiv ℝ c.toFun p
        have hBC : ∀ v, B (C v) = v := fun v => by
          show B (fderiv ℝ c.inv (g x) v) = v
          rw [← hpe]
          exact (c.fderiv_inv_apply hp).2 v
        have hsplit : ∀ u : ℝ × ℝ, u = u.1 • ((1, 0) : ℝ × ℝ) + u.2 • ((0, 1) : ℝ × ℝ) :=
          fun u => by simp
        have h := planeWedge_map B (1, 0) (0, 1) (C (deriv g x)).1 (C (deriv g x)).2
          (C (deriv g x * I)).1 (C (deriv g x * I)).2
        rw [← hsplit, ← hsplit, hBC, hBC] at h
        have hpos' : 0 < planeWedge (deriv g x) (deriv g x * I) := by
          simp only [planeWedge, mul_im, mul_re, conj_re, conj_im, I_re, I_im]
          ring_nf
          nlinarith [normSq_pos.2 hne, normSq_apply (deriv g x)]
        rw [h] at hpos'
        exact pos_of_mul_pos_left hpos' (c.det_pos p hp).le)
    filter_upwards [hsign, (hgsm x).continuousAt.eventually_mem (himg.mem_nhds ⟨p, hp, hpe⟩)]
      with z hz hzimg
    exact ⟨hzimg, hz⟩

end BoundaryCollar

end Canon

end
