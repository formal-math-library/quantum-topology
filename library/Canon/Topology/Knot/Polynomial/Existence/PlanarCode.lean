import Canon.Topology.Knot.Polynomial.Existence.ReadOff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open Set MeasureTheory

namespace A2P

/-- The integral `∫ γ' / (γ - w)` along `γ` on `[a, b]`. -/
noncomputable def edgeInt (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) : ℂ :=
  ∫ t in a..b, deriv γ t / (γ t - w)

lemma exists_dist_pos {γ : ℝ → ℂ} (hγ : Continuous γ) {a b : ℝ} (hab : a ≤ b) {w : ℂ}
    (hw : ∀ t ∈ Icc a b, γ t ≠ w) : ∃ m > 0, ∀ t ∈ Icc a b, m ≤ ‖γ t - w‖ := by
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab)
    (Continuous.continuousOn (f := fun t => ‖γ t - w‖) (by fun_prop))
  refine ⟨‖γ t0 - w‖, norm_pos_iff.2 (sub_ne_zero.2 (hw t0 ht0)), fun t ht => hmin ht⟩

theorem hasDerivAt_edgeInt {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) {a b : ℝ} (hab : a ≤ b) {w : ℂ}
    (hw : ∀ t ∈ Icc a b, γ t ≠ w) :
    HasDerivAt (edgeInt γ a b) (1 / (γ a - w) - 1 / (γ b - w)) w := by
  have hc : Continuous γ := hγ.continuous
  have hd : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  obtain ⟨m, hm, hmin⟩ := exists_dist_pos hc hab hw
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd.continuousOn (s := Icc a b))
  have hne : ∀ z ∈ Metric.ball w (m / 2), ∀ t ∈ Icc a b, m / 2 ≤ ‖γ t - z‖ := by
    intro z hz t ht
    have h1 := hmin t ht
    have h2 : ‖z - w‖ < m / 2 := by simpa [dist_eq_norm] using hz
    have : ‖γ t - w‖ ≤ ‖γ t - z‖ + ‖z - w‖ := by
      simpa using norm_add_le (γ t - z) (z - w)
    linarith
  have hne' : ∀ z ∈ Metric.ball w (m / 2), ∀ t ∈ Icc a b, γ t - z ≠ 0 := by
    intro z hz t ht h
    have := hne z hz t ht
    rw [h, norm_zero] at this
    linarith
  have huIoc : uIoc a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have hF : ∀ z ∈ Metric.ball w (m / 2), ContinuousOn (fun t => deriv γ t / (γ t - z)) (Icc a b) :=
    fun z hz => hd.continuousOn.div (by fun_prop) (hne' z hz)
  have hF' : ContinuousOn (fun t => deriv γ t / (γ t - w) ^ 2) (Icc a b) :=
    hd.continuousOn.div (by fun_prop) (fun t ht => pow_ne_zero _ (hne' w (Metric.mem_ball_self
      (by linarith)) t ht))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z t => deriv γ t / (γ t - z)) (F' := fun z t => deriv γ t / (γ t - z) ^ 2)
    (x₀ := w) (bound := fun _ => B / (m / 2) ^ 2) (a := a) (b := b) (s := Metric.ball w (m / 2))
    (Metric.ball_mem_nhds w (by linarith))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds w (by linarith)) fun z hz =>
      ((hF z hz).mono huIoc).aestronglyMeasurable measurableSet_uIoc)
    ((hF w (Metric.mem_ball_self (by linarith))).intervalIntegrable_of_Icc hab)
    ((hF'.mono huIoc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht z hz => by
      have h1 := hB t (huIoc ht)
      have h2 := hne z hz t (huIoc ht)
      rw [norm_div, norm_pow]
      have hpos : 0 < (m / 2) ^ 2 := by positivity
      calc ‖deriv γ t‖ / ‖γ t - z‖ ^ 2 ≤ B / ‖γ t - z‖ ^ 2 := by gcongr
        _ ≤ B / (m / 2) ^ 2 := by
          have : 0 ≤ B := (norm_nonneg _).trans h1
          gcongr)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht z hz => by
      have h0 := hne' z hz t (huIoc ht)
      have h1 : HasDerivAt (fun x => γ t - x) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (γ t)
      have h2 := (h1.inv h0).const_mul (deriv γ t)
      refine h2.congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      · field_simp
      · simp [div_eq_mul_inv])
  have hval : ∫ t in a..b, deriv γ t / (γ t - w) ^ 2 = 1 / (γ a - w) - 1 / (γ b - w) := by
    have hw0 := hne' w (Metric.mem_ball_self (by linarith))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(γ t - w)⁻¹)]
    · simp only [one_div]; ring
    · intro t ht
      rw [uIcc_of_le hab] at ht
      have h0 := hw0 t ht
      have hg : HasDerivAt γ (deriv γ t) t :=
        (hγ.differentiable one_ne_zero t).hasDerivAt
      have := ((hg.sub_const w).inv h0).neg
      convert this using 1
      · funext s; simp
      · field_simp
    · exact (hF'.intervalIntegrable_of_Icc hab)
  rw [← hval]
  exact key.2

end A2P

open Set

namespace Khovanov.PlaneDiagram

variable {D : PlaneDiagram}

variable (D) in
/-- The projected component `i`, as a curve in `ℂ`. -/
noncomputable def γc (i : Fin D.n) (t : ℝ) : ℂ := ⟨(D.toFun i t).1.1, (D.toFun i t).1.2⟩

/-- A point of the plane, in `ℂ`. -/
def toC (x : ℝ × ℝ) : ℂ := ⟨x.1, x.2⟩

lemma γc_eq (i : Fin D.n) (t : ℝ) : D.γc i t = toC (D.toFun i t).1 := rfl

lemma toC_injective : Function.Injective toC := by
  intro x y h
  simp only [toC, Complex.mk.injEq] at h
  exact Prod.ext h.1 h.2

lemma γc_contDiff_one (i : Fin D.n) : ContDiff ℝ 1 (D.γc i) := by
  have h : D.γc i = Complex.equivRealProdCLM.symm ∘ (fun t => (D.toFun i t).1) := by
    funext t; rfl
  rw [h]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (contDiff_fst.comp ((D.smooth i).of_le (by exact_mod_cast le_top)))

lemma γc_continuous (i : Fin D.n) : Continuous (D.γc i) := (γc_contDiff_one i).continuous

lemma γc_periodic (i : Fin D.n) : Function.Periodic (D.γc i) 1 := fun t => by
  unfold γc; rw [D.periodic i t]

lemma γc_add_int (i : Fin D.n) (t : ℝ) (m : ℤ) : D.γc i (t + m) = D.γc i t := by
  simpa using (γc_periodic i).int_mul m t

lemma deriv_γc (i : Fin D.n) (t : ℝ) : deriv (D.γc i) t = toC (D.velocity i t) := by
  have hd : HasDerivAt (fun t => (D.toFun i t).1) (D.velocity i t) t :=
    ((contDiff_fst.comp (D.smooth i)).differentiable (by simp) t).hasDerivAt
  have : HasDerivAt (D.γc i) (Complex.equivRealProdCLM.symm (D.velocity i t)) t :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t hd
  exact this.deriv

lemma deriv_γc_ne (i : Fin D.n) (t : ℝ) : deriv (D.γc i) t ≠ 0 := by
  rw [deriv_γc]
  intro h
  exact D.deriv_ne_zero i t (toC_injective (h.trans (Complex.ext (by simp [toC]) (by simp [toC]))))

lemma deriv_γc_add_int (i : Fin D.n) (t : ℝ) (m : ℤ) :
    deriv (D.γc i) (t + m) = deriv (D.γc i) t := by
  rw [← deriv_comp_add_const]
  congr 1; funext s; exact γc_add_int i s m

variable (D) in
/-- The picture of the diagram in `ℂ`. -/
def imageC : Set ℂ := ⋃ i, range (D.γc i)

lemma imageC_eq : D.imageC = ⋃ i, D.γc i '' Icc 0 1 := by
  ext z
  simp only [imageC, mem_iUnion, mem_range, mem_image]
  constructor
  · rintro ⟨i, t, rfl⟩
    refine ⟨i, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have := γc_add_int i (Int.fract t) ⌊t⌋
    rw [Int.fract_add_floor] at this
    exact this.symm
  · rintro ⟨i, t, -, rfl⟩; exact ⟨i, t, rfl⟩

lemma isCompact_imageC : IsCompact D.imageC := by
  rw [imageC_eq]
  exact isCompact_iUnion fun i => isCompact_Icc.image (γc_continuous i)

lemma isClosed_imageC : IsClosed D.imageC := isCompact_imageC.isClosed

/-- The end parameter of the edge from `p` to `succ p`. -/
noncomputable def Pass.e (p : Pass D) : ℝ := p.t + gap p (succ D p)

lemma Pass.t_lt_e (p : Pass D) : p.t < p.e := by
  unfold Pass.e; linarith [gap_pos p (succ D p)]

lemma succ_min (p q : Pass D) (hq : q.comp = p.comp) : gap p (succ D p) ≤ gap p q :=
  (exists_succ p).choose_spec.2 q hq

lemma γc_pass (p : Pass D) : D.γc p.comp p.t = toC p.cross.1 := rfl

lemma γc_e (p : Pass D) : D.γc p.comp p.e = toC (succ D p).cross.1 := by
  rw [← γc_pass, succ_comp]
  obtain ⟨k, hk⟩ := gap_sub_int p (succ D p)
  have h : p.e = (succ D p).t + (k : ℝ) := by unfold Pass.e; linarith
  rw [h, γc_add_int]

lemma not_cross_of_mem (p : Pass D) {t : ℝ} (ht : t ∈ Ioo p.t p.e) :
    (D.toFun p.comp t).1 ∉ D.crossings := by
  intro hx
  set q := Pass.mk' p.comp t hx
  have hgap : gap p q = t - p.t := by
    have h1 : t - p.t ∈ Ioo (0 : ℝ) 1 := by
      have := gap_le_one p (succ D p)
      unfold Pass.e at ht; constructor <;> linarith [ht.1, ht.2]
    exact (gap_of_lifts (fract_t p) (by simp [q]) h1.1 h1.2.le).symm
  have := succ_min p q rfl
  unfold Pass.e at ht
  linarith [ht.2]

variable (D) in
/-- The weight of the edge leaving `p` forward: the value of `f` on its first leg. -/
noncomputable def wt (f : D.code.C × ZMod 4 → ℝ) (p : Pass D) : ℝ := f (legOf (p, true))

variable (D) in
/-- `Σ_p f(p) ∫_{edge p} dz / (z - w)`. -/
noncomputable def Φ (f : D.code.C × ZMod 4 → ℝ) (w : ℂ) : ℂ :=
  ∑ p : Pass D, (wt D f p : ℂ) * A2P.edgeInt (D.γc p.comp) p.t p.e w

lemma legEquiv_legOf (g : Pass D × Bool) : legEquiv D (legOf g) = g :=
  (legEquiv D).apply_symm_apply g

lemma code_α_legOf_true (p : Pass D) :
    D.code.α (legOf (p, true)) = legOf (succ D p, false) := by
  change (legEquiv D).symm (germα (legEquiv D (legOf (p, true)))) = _
  rw [legEquiv_legOf]; rfl

lemma wt_succ (f : D.code.C × ZMod 4 → ℝ) (hf : D.code.IsCycle f) (p : Pass D) :
    f (legOf (succ D p, false)) = - wt D f p := by
  rw [← code_α_legOf_true]; exact hf.1 _

/-- The cycle condition, read on edges: for any weight `h` of the crossings,
`Σ_p f(p) (h(p) - h(succ p)) = 0`. -/
lemma sum_wt_sub (f : D.code.C × ZMod 4 → ℝ) (hf : D.code.IsCycle f) (h : D.crossings → ℂ) :
    ∑ p : Pass D, (wt D f p : ℂ) * (h p.cross - h (succ D p).cross) = 0 := by
  have h0 : ∑ d : D.code.C × ZMod 4, (f d : ℂ) * h d.1 = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c _ => ?_
    show ∑ y, (f (c, y) : ℂ) * h c = 0
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hf.2 c]; simp
  let e : Pass D × Bool ≃ D.code.C × ZMod 4 := (legEquiv D).symm
  have h1 := e.sum_comp (fun d : D.code.C × ZMod 4 => (f d : ℂ) * h d.1)
  rw [h0, Fintype.sum_prod_type] at h1
  replace h1 : ∑ p : Pass D, ((wt D f p : ℂ) * h p.cross +
      (f (legOf (p, false)) : ℂ) * h p.cross) = 0 := by
    rw [← h1]; refine Finset.sum_congr rfl fun p _ => ?_; rw [Fintype.sum_bool]; rfl
  simp only [Finset.sum_add_distrib] at h1
  have h3 : ∑ p : Pass D, (f (legOf (p, false)) : ℂ) * h p.cross =
      ∑ p : Pass D, (f (legOf (succ D p, false)) : ℂ) * h (succ D p).cross :=
    ((succ D).sum_comp (fun p => (f (legOf (p, false)) : ℂ) * h p.cross)).symm
  simp only [h3, wt_succ f hf, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib] at h1
  simp only [mul_sub, Finset.sum_sub_distrib]
  linear_combination h1

theorem hasDerivAt_Φ (f : D.code.C × ZMod 4 → ℝ) (hf : D.code.IsCycle f) {w : ℂ}
    (hw : w ∉ D.imageC) : HasDerivAt (D.Φ f) 0 w := by
  have hne : ∀ (p : Pass D), ∀ t ∈ Icc p.t p.e, D.γc p.comp t ≠ w := fun p t _ h =>
    hw (mem_iUnion.2 ⟨p.comp, t, h⟩)
  have := HasDerivAt.sum (u := Finset.univ) fun p _ =>
    (A2P.hasDerivAt_edgeInt (γc_contDiff_one p.comp) p.t_lt_e.le (hne p)).const_mul
      (wt D f p : ℂ)
  have hz := sum_wt_sub f hf (fun x => 1 / (toC x.1 - w))
  simp only [γc_pass, γc_e] at this
  rw [hz] at this
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  simp [Φ, Finset.sum_apply]

end Khovanov.PlaneDiagram

open Set Filter Topology

namespace Khovanov.PlaneDiagram

variable {D : PlaneDiagram}

/-- The Cauchy sum of a cycle is constant on preconnected sets off the picture. -/
theorem Φ_const (f : D.code.C × ZMod 4 → ℝ) (hf : D.code.IsCycle f) {S : Set ℂ}
    (hS : IsPreconnected S) (hSU : S ⊆ D.imageCᶜ) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) :
    D.Φ f a = D.Φ f b := by
  have hloc : IsLocallyConstant (fun z : (D.imageCᶜ : Set ℂ) => D.Φ f z) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro z
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isClosed_imageC.isOpen_compl z z.2
    refine ⟨Subtype.val ⁻¹' Metric.ball z r, Metric.isOpen_ball.preimage continuous_subtype_val,
      by simp [hr], fun y hy => ?_⟩
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun w hw => (hasDerivAt_Φ f hf (hball hw)).differentiableAt.differentiableWithinAt)
      (fun w hw => (hasDerivAt_Φ f hf (hball hw)).deriv) hy (Metric.mem_ball_self hr)
  have hS' : IsPreconnected (Subtype.val ⁻¹' S : Set (D.imageCᶜ : Set ℂ)) := by
    rwa [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hSU]
  exact hloc.apply_eq_of_isPreconnected hS' (x := ⟨a, hSU ha⟩) (y := ⟨b, hSU hb⟩) ha hb

/-- Near a point `y`, the picture only comes from parameters near preimages of `y`. -/
theorem far (y : ℂ) {η : ℝ} (hη : 0 < η) : ∃ r > 0, ∀ k t, ‖D.γc k t - y‖ < r →
    ∃ s, D.γc k s = y ∧ |t - s| < η := by
  have hk : ∀ k, ∃ r > 0, ∀ t, ‖D.γc k t - y‖ < r → ∃ s, D.γc k s = y ∧ |t - s| < η := by
    intro k
    set K := {t ∈ Icc (0 : ℝ) 1 | ∀ s, D.γc k s = y → η ≤ |t - s|}
    have hKc : IsCompact K := by
      refine isCompact_Icc.of_isClosed_subset ?_ (sep_subset _ _)
      show IsClosed (Icc 0 1 ∩ {t | ∀ s, D.γc k s = y → η ≤ |t - s|})
      refine isClosed_Icc.inter ?_
      have : {t | ∀ s, D.γc k s = y → η ≤ |t - s|} =
          ⋂ s, ⋂ (_ : D.γc k s = y), {t | η ≤ |t - s|} := by ext; simp
      rw [this]
      exact isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop)
    have hyK : y ∉ D.γc k '' K := by
      rintro ⟨t, ht, hty⟩
      have := ht.2 t hty
      simp at this; linarith
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (hKc.image (γc_continuous k)).isClosed.isOpen_compl y hyK
    refine ⟨r, hr, fun t ht => ?_⟩
    have hmem : D.γc k (Int.fract t) ∈ Metric.ball y r := by
      have := γc_add_int k (Int.fract t) ⌊t⌋
      rw [Int.fract_add_floor] at this
      rw [Metric.mem_ball, dist_eq_norm, ← this]; exact ht
    have hnot : Int.fract t ∉ K := fun h => hball hmem ⟨_, h, rfl⟩
    simp only [K, mem_ofPred_eq, not_and, not_forall, not_le] at hnot
    obtain ⟨s, hs, hlt⟩ := hnot ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    refine ⟨s + ⌊t⌋, by rw [γc_add_int]; exact hs, ?_⟩
    rw [show t - (s + ⌊t⌋) = Int.fract t - s by rw [← Int.self_sub_floor]; ring]; exact hlt
  choose r hr hP using hk
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ k, ∀ t, ‖D.γc k t - y‖ < ρ →
      ∃ s, D.γc k s = y ∧ |t - s| < η := by
    rw [eventually_all]
    intro k
    filter_upwards [Ioo_mem_nhdsGT (hr k)] with ρ hρ t ht using hP k t (ht.trans hρ.2)
  obtain ⟨ρ, hρ, hρ0⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨ρ, hρ0, hρ⟩

/-- A point of the picture which is not a crossing has one preimage modulo `1`. -/
lemma preimage_of_not_cross {i k : Fin D.n} {t s : ℝ} (ht : (D.toFun i t).1 ∉ D.crossings)
    (h : D.γc k s = D.γc i t) : k = i ∧ ∃ m : ℤ, s = t + m := by
  have h1 : (D.toFun k s).1 = (D.toFun i t).1 := toC_injective h
  have h2 : D.toFun i t = D.toFun k s := by
    by_contra hne
    exact ht ⟨i, k, t, s, rfl, h1, hne⟩
  obtain ⟨hik, m, hm⟩ := D.eq i k t s h2
  exact ⟨hik.symm, m, hm⟩

end Khovanov.PlaneDiagram

open Set Filter Topology

namespace Khovanov.PlaneDiagram

variable {D : PlaneDiagram}

/-- The determinant `det (z, w)` of two plane vectors. -/
def det (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

lemma abs_det_le (z w : ℂ) : |det z w| ≤ ‖z‖ * ‖w‖ := by
  have h : det z w = ((starRingEnd ℂ) z * w).im := by simp [det]; ring
  rw [h, ← Complex.norm_conj z, ← norm_mul]
  exact Complex.abs_im_le_norm _

lemma det_sub_smul (v w : ℂ) (ρ d : ℝ) : det v (ρ * w - d * v) = ρ * det v w := by
  simp [det]; ring

/-- Strict differentiability of a component, in quantitative form. -/
lemma strict_est (i : Fin D.n) (t0 : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∃ δ > 0, ∀ s t,
    |s - t0| < δ → |t - t0| < δ →
    ‖D.γc i s - D.γc i t - (s - t : ℝ) * deriv (D.γc i) t0‖ ≤ κ * |s - t| := by
  have h : HasStrictDerivAt (D.γc i) (deriv (D.γc i) t0) t0 :=
    (γc_contDiff_one i).hasStrictDerivAt one_ne_zero
  rw [HasStrictDerivAt, hasDerivAtFilter_iff_isLittleO] at h
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 (h.def hκ)
  refine ⟨δ, hδ, fun s t hs ht => ?_⟩
  have := hP (y := (s, t)) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨hs, ht⟩)
  simpa [Complex.real_smul, Real.norm_eq_abs] using this

/-- The tube lemma: short transverse segments from points near a non-crossing point miss the
picture, uniformly in the direction. -/
theorem tube (i : Fin D.n) (t0 : ℝ) (hnc : (D.toFun i t0).1 ∉ D.crossings) {c M : ℝ}
    (hc : 0 < c) (hM : 0 < M) : ∃ η > 0, ∃ ρ0 > 0, ∀ t, |t - t0| < η → ∀ w : ℂ, ‖w‖ ≤ M →
    c ≤ |det (deriv (D.γc i) t0) w| → ∀ ρ : ℝ, 0 < ρ → ρ < ρ0 →
    D.γc i t + ρ * w ∉ D.imageC := by
  set v := deriv (D.γc i) t0
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (deriv_γc_ne i t0)
  set κ := min (‖v‖ / 2) (c / (4 * M))
  have hκ : 0 < κ := lt_min (by linarith) (by positivity)
  obtain ⟨δ, hδ, hest⟩ := strict_est i t0 hκ
  obtain ⟨r, hr, hfar⟩ := far (D := D) (D.γc i t0) (half_pos hδ)
  obtain ⟨η1, hη1, hcont⟩ := Metric.continuous_iff.1 (γc_continuous (D := D) i) t0 (r / 2)
    (half_pos hr)
  refine ⟨min (δ / 2) η1, lt_min (half_pos hδ) hη1, r / (2 * M), by positivity,
    fun t ht w hw hdet ρ hρ hρ0 hmem => ?_⟩
  obtain ⟨k, s, hks⟩ := mem_iUnion.1 hmem
  have ht1 : |t - t0| < δ / 2 := ht.trans_le (min_le_left _ _)
  have ht2 : ‖D.γc i t - D.γc i t0‖ < r / 2 := by
    have := hcont t (by rw [Real.dist_eq]; exact ht.trans_le (min_le_right _ _))
    rwa [dist_eq_norm] at this
  have hρw : ‖(ρ : ℂ) * w‖ < r / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    calc ρ * ‖w‖ ≤ ρ * M := by gcongr
      _ < r / (2 * M) * M := by gcongr
      _ = r / 2 := by field_simp
  have hnear : ‖D.γc k s - D.γc i t0‖ < r := by
    rw [hks]
    calc ‖D.γc i t + ρ * w - D.γc i t0‖ = ‖(D.γc i t - D.γc i t0) + ρ * w‖ := by ring_nf
      _ ≤ ‖D.γc i t - D.γc i t0‖ + ‖(ρ : ℂ) * w‖ := norm_add_le _ _
      _ < r := by linarith
  obtain ⟨s1, hs1, hss1⟩ := hfar k s hnear
  obtain ⟨rfl, m, hm⟩ := preimage_of_not_cross hnc hs1
  have hs' : D.γc k (s - m) = D.γc k s := by
    have := γc_add_int k (s - m) m; rw [sub_add_cancel] at this; exact this.symm
  have hs2 : |s - m - t0| < δ := by
    rw [show s - m - t0 = s - s1 by rw [hm]; ring]; linarith
  have key := hest (s - m) t hs2 (by linarith)
  rw [hs', hks] at key
  set d := s - m - t
  have hkey : ‖(ρ : ℂ) * w - (d : ℂ) * v‖ ≤ κ * |d| := by
    convert key using 2; ring
  have ha : |d| * ‖v‖ ≤ 2 * (ρ * M) := by
    have h1 : ‖(d : ℂ) * v‖ ≤ ‖(ρ : ℂ) * w‖ + ‖(ρ : ℂ) * w - (d : ℂ) * v‖ := by
      have := norm_sub_le ((ρ : ℂ) * w) ((ρ : ℂ) * w - (d : ℂ) * v)
      simpa using this
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : ‖(ρ : ℂ) * w‖ ≤ ρ * M := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]; gcongr
    have h3 : κ * |d| ≤ ‖v‖ / 2 * |d| := by gcongr; exact min_le_left _ _
    nlinarith
  have hb : ρ * c ≤ ‖v‖ * (κ * |d|) := by
    have h1 := abs_det_le v ((ρ : ℂ) * w - (d : ℂ) * v)
    rw [det_sub_smul, abs_mul, abs_of_pos hρ] at h1
    calc ρ * c ≤ ρ * |det v w| := by gcongr
      _ ≤ ‖v‖ * ‖(ρ : ℂ) * w - (d : ℂ) * v‖ := h1
      _ ≤ ‖v‖ * (κ * |d|) := by gcongr
  have h3 : κ ≤ c / (4 * M) := min_le_right _ _
  have h4 : ‖v‖ * (κ * |d|) ≤ c / (4 * M) * (2 * (ρ * M)) := by
    calc ‖v‖ * (κ * |d|) = κ * (|d| * ‖v‖) := by ring
      _ ≤ c / (4 * M) * (2 * (ρ * M)) := by gcongr
  have h5 : c / (4 * M) * (2 * (ρ * M)) = ρ * c / 2 := by field_simp; ring
  nlinarith

end Khovanov.PlaneDiagram

open Set Filter Topology

namespace Khovanov.PlaneDiagram

variable {D : PlaneDiagram}

/-- A locally constant function on an open interval is constant. -/
lemma const_of_loc {g : ℝ → ℂ} {a b : ℝ} (h : ∀ t ∈ Ioo a b, ∀ᶠ s in 𝓝 t, g s = g t)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) : g s = g t := by
  have hloc : IsLocallyConstant (fun z : Ioo a b => g z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have := (h z z.2)
    rw [nhds_subtype_eq_comap]
    exact this.comap _
  have : PreconnectedSpace (Ioo a b) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  exact hloc.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩

variable (D) in
/-- `V` is the value of the Cauchy sum just off `γ_i(t)` in the direction `w`. -/
def SideVal (f : D.code.C × ZMod 4 → ℝ) (i : Fin D.n) (t : ℝ) (w : ℂ) (V : ℂ) : Prop :=
  ∀ᶠ ρ : ℝ in 𝓝[>] 0, D.Φ f (D.γc i t + (ρ : ℂ) * w) = V

lemma SideVal.unique {f : D.code.C × ZMod 4 → ℝ} {i : Fin D.n} {t : ℝ} {w V V' : ℂ}
    (h : D.SideVal f i t w V) (h' : D.SideVal f i t w V') : V = V' := by
  obtain ⟨ρ, h1, h2⟩ := (h.and h').exists
  exact h1.symm.trans h2

lemma isLinearMap_det (σ : ℝ) (v : ℂ) : IsLinearMap ℝ (fun w => σ * det v w) := by
  constructor
  · intro x y; simp [det]; ring
  · intro c x; simp [det]; ring

/-- Near a non-crossing point, the side value is the same for all nearby base points and all
directions in a closed cone on one side. -/
theorem side_loc (f : D.code.C × ZMod 4 → ℝ) (hf : D.code.IsCycle f) (i : Fin D.n) (t0 : ℝ)
    (hnc : (D.toFun i t0).1 ∉ D.crossings) {σ c M : ℝ} (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c)
    (hM : 0 < M) (w0 : ℂ) (hw0 : ‖w0‖ ≤ M) (hw0' : c ≤ σ * det (deriv (D.γc i) t0) w0) :
    ∃ η > 0, ∃ V, ∀ t, |t - t0| < η → ∀ w : ℂ, ‖w‖ ≤ M →
      c ≤ σ * det (deriv (D.γc i) t0) w → D.SideVal f i t w V := by
  have habs : ∀ w, c ≤ σ * det (deriv (D.γc i) t0) w → c ≤ |det (deriv (D.γc i) t0) w| := by
    intro w hw
    rcases hσ with rfl | rfl
    · simp at hw; exact hw.trans (le_abs_self _)
    · simp at hw; exact hw.trans (neg_le_abs _)
  obtain ⟨η, hη, ρ0, hρ0, htube⟩ := tube i t0 hnc hc hM
  set Dir := {w : ℂ | ‖w‖ ≤ M} ∩ {w | c ≤ σ * det (deriv (D.γc i) t0) w}
  set S := (fun q : ℝ × ℂ × ℝ => D.γc i q.1 + q.2.2 * q.2.1) ''
    (Ioo (t0 - η) (t0 + η) ×ˢ Dir ×ˢ Ioo 0 ρ0)
  have hD : Convex ℝ Dir := by
    refine Convex.inter ?_ (convex_halfSpace_ge (isLinearMap_det σ _) c)
    simpa [Metric.closedBall, dist_zero_right] using convex_closedBall (0 : ℂ) M
  have hconv : Convex ℝ (Ioo (t0 - η) (t0 + η) ×ˢ Dir ×ˢ Ioo 0 ρ0) :=
    (convex_Ioo _ _).prod (hD.prod (convex_Ioo _ _))
  have hSc : IsPreconnected S := hconv.isPreconnected.image _ (by
    apply Continuous.continuousOn
    have := γc_continuous (D := D) i
    fun_prop)
  have hSU : S ⊆ D.imageCᶜ := by
    rintro _ ⟨⟨t, w, ρ⟩, ⟨ht, hw, hρ⟩, rfl⟩
    exact htube t (by rw [abs_sub_lt_iff]; constructor <;> linarith [ht.1, ht.2]) w hw.1
      (habs w hw.2) ρ hρ.1 hρ.2
  have hmem : ∀ t w ρ, |t - t0| < η → ‖w‖ ≤ M → c ≤ σ * det (deriv (D.γc i) t0) w →
      0 < ρ → ρ < ρ0 → D.γc i t + ρ * w ∈ S := by
    intro t w ρ ht hw hw' hρ hρ'
    rw [abs_sub_lt_iff] at ht
    exact ⟨(t, w, ρ), ⟨⟨by linarith, by linarith⟩, ⟨hw, hw'⟩, hρ, hρ'⟩, rfl⟩
  refine ⟨η, hη, D.Φ f (D.γc i t0 + (ρ0 / 2 : ℝ) * w0), fun t ht w hw hw' => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hρ0] with ρ hρ
  exact Φ_const f hf hSc hSU (hmem t w ρ ht hw hw' hρ.1 hρ.2)
    (hmem t0 w0 _ (by simp [hη]) hw0 hw0' (half_pos hρ0) (half_lt_self hρ0))

lemma normal_det {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v u : ℂ) :
    ‖v‖ ^ 2 - ‖v‖ * ‖u - v‖ ≤ σ * det v ((σ : ℂ) * Complex.I * u) := by
  have h1 : σ * det v ((σ : ℂ) * Complex.I * u) =
      det v (Complex.I * v) + det v (Complex.I * (u - v)) := by
    rcases hσ with rfl | rfl <;> simp [det] <;> ring
  have h2 : det v (Complex.I * v) = ‖v‖ ^ 2 := by
    simp [det, Complex.sq_norm, Complex.normSq_apply]
  have h3 := abs_det_le v (Complex.I * (u - v))
  rw [norm_mul, Complex.norm_I, one_mul] at h3
  rw [h1, h2]
  linarith [neg_abs_le (det v (Complex.I * (u - v)))]

lemma norm_normal {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u : ℂ) :
    ‖(σ : ℂ) * Complex.I * u‖ = ‖u‖ := by
  rcases hσ with rfl | rfl <;> simp

/-- Along an edge, the value on either side is one constant. -/
theorem edge_side (f : D.code.C × ZMod 4 → ℝ) (hf : D.code.IsCycle f) (p : Pass D) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : ∃ V, ∀ t ∈ Ioo p.t p.e, ∀ w : ℂ,
      0 < σ * det (deriv (D.γc p.comp) t) w → D.SideVal f p.comp t w V := by
  set i := p.comp
  set n : ℝ → ℂ := fun t => (σ : ℂ) * Complex.I * deriv (D.γc i) t
  have hnc : ∀ t ∈ Ioo p.t p.e, (D.toFun i t).1 ∉ D.crossings := fun t ht => not_cross_of_mem p ht
  have hd : Continuous (deriv (D.γc i)) := (γc_contDiff_one i).continuous_deriv le_rfl
  have step1 : ∀ t0 ∈ Ioo p.t p.e, ∃ η > 0, ∃ V, ∀ t, |t - t0| < η → D.SideVal f i t (n t) V := by
    intro t0 ht0
    set v0 := deriv (D.γc i) t0
    have hv0 : 0 < ‖v0‖ := norm_pos_iff.2 (deriv_γc_ne i t0)
    obtain ⟨η1, hη1, hcont⟩ := Metric.continuous_iff.1 hd t0 (‖v0‖ / 2) (half_pos hv0)
    obtain ⟨η2, hη2, V, hV⟩ := side_loc f hf i t0 (hnc t0 ht0) hσ (c := ‖v0‖ ^ 2 / 2)
      (M := 2 * ‖v0‖) (by positivity) (by positivity) (n t0)
      (by simp only [n]; rw [norm_normal hσ]; linarith)
      (by have := normal_det hσ v0 v0; simp only [sub_self, norm_zero, mul_zero] at this
          simp only [n]; nlinarith)
    refine ⟨min η1 η2, lt_min hη1 hη2, V, fun t ht => hV t (ht.trans_le (min_le_right _ _)) _ ?_ ?_⟩
    · have := hcont t (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _))
      rw [dist_eq_norm] at this
      simp only [n]; rw [norm_normal hσ]
      have := norm_le_norm_add_norm_sub' (deriv (D.γc i) t) v0
      linarith
    · have h1 := hcont t (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _))
      rw [dist_eq_norm] at h1
      have h2 := normal_det hσ v0 (deriv (D.γc i) t)
      have h3 : ‖v0‖ * ‖deriv (D.γc i) t - v0‖ ≤ ‖v0‖ * (‖v0‖ / 2) := by gcongr
      simp only [n]; nlinarith
  choose! η hη V hV using step1
  have hloc : ∀ t0 ∈ Ioo p.t p.e, ∀ᶠ s in 𝓝 t0, V s = V t0 := by
    intro t0 ht0
    filter_upwards [isOpen_Ioo.mem_nhds ht0, Metric.ball_mem_nhds t0 (hη t0 ht0)] with s hs hs'
    exact (hV s hs s (by simp [hη s hs])).unique (hV t0 ht0 s (by simpa [Real.dist_eq] using hs'))
  have hmid : (p.t + p.e) / 2 ∈ Ioo p.t p.e := by
    constructor <;> linarith [p.t_lt_e]
  refine ⟨V ((p.t + p.e) / 2), fun t ht w hw => ?_⟩
  set v := deriv (D.γc i) t
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (deriv_γc_ne i t)
  obtain ⟨η', hη', V', hV'⟩ := side_loc f hf i t (hnc t ht) hσ
    (c := min (σ * det v w) (‖v‖ ^ 2)) (M := max ‖w‖ ‖v‖ + 1) (lt_min hw (by positivity))
    (by positivity) w (by linarith [le_max_left ‖w‖ ‖v‖]) (min_le_left _ _)
  have e1 := hV' t (by simp [hη']) w (by linarith [le_max_left ‖w‖ ‖v‖]) (min_le_left _ _)
  have e2 := hV' t (by simp [hη']) (n t)
    (by simp only [n]; rw [norm_normal hσ]; linarith [le_max_right ‖w‖ ‖v‖])
    (by have := normal_det hσ v v; simp only [sub_self, norm_zero, mul_zero, sub_zero] at this
        exact (min_le_right _ _).trans this)
  have e3 := e2.unique (hV t ht t (by simp [hη t ht]))
  rw [e3, const_of_loc hloc ht hmid] at e1
  exact e1

end Khovanov.PlaneDiagram

open Set Filter Topology Complex Real

namespace Khovanov.PlaneDiagram

variable {D : PlaneDiagram}

/-- Near a regular point, the Cauchy integral of a short arc is a difference of logarithms. -/
lemma local_log {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) {a b t0 : ℝ} (hab : a ≤ b) {v : ℂ}
    (hv : v ≠ 0) (hZ : ∀ t ∈ Icc a b, t ≠ t0 → ((γ t - γ t0) / v).re ≠ 0) {s r : ℝ}
    (hs : s = 1 ∨ s = -1) (hr : 0 < s * r) :
    ∫ t in a..b, deriv γ t / (γ t - (γ t0 + r * (I * v))) =
      log (s * I * ((γ b - γ t0) / v) + s * r) - log (s * I * ((γ a - γ t0) / v) + s * r) := by
  have hs0 : (s : ℂ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  set F : ℝ → ℂ := fun t => s * I * ((γ t - γ t0) / v) + s * r
  have hmem : ∀ t ∈ Icc a b, F t ∈ slitPlane := by
    intro t ht
    rw [mem_slitPlane_iff]
    by_cases h : t = t0
    · left; subst h; simp [F]; exact hr
    · right
      have := hZ t ht h
      rcases hs with rfl | rfl <;> simp [F] <;> exact this
  have hFeq : ∀ t, F t = s * I * ((γ t - (γ t0 + r * (I * v))) / v) := by
    intro t; simp only [F]; field_simp; ring_nf; rw [I_sq]; ring
  have hne : ∀ t ∈ Icc a b, γ t - (γ t0 + r * (I * v)) ≠ 0 := by
    intro t ht h
    have := hmem t ht
    rw [hFeq, h] at this
    simp [slitPlane] at this
  have hg : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    (hγ.differentiable one_ne_zero t).hasDerivAt
  have hF : ∀ t ∈ Icc a b, HasDerivAt (fun t => log (F t))
      (deriv γ t / (γ t - (γ t0 + r * (I * v)))) t := by
    intro t ht
    have h1 : HasDerivAt F (s * I * (deriv γ t / v)) t := by
      have := (((hg t).sub_const (γ t0)).div_const v).const_mul (s * I : ℂ)
      simpa [F] using this.add_const (s * r : ℂ)
    convert h1.clog_real (hmem t ht) using 1
    rw [hFeq]
    have := hne t ht
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log (F t))]
  · intro t ht; rw [uIcc_of_le hab] at ht; exact hF t ht
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    have := hγ.continuous
    exact ((hγ.continuous_deriv le_rfl).continuousOn).div (by fun_prop) hne

lemma log_sub_log_neg_of_im_pos {u : ℂ} (hu : 0 < u.im) : log u - log (-u) = π * I := by
  apply Complex.ext
  · simp [log_re]
  · simp [log_im, arg_neg_eq_arg_sub_pi_of_im_pos hu]

lemma log_sub_log_neg_of_im_neg {u : ℂ} (hu : u.im < 0) : log u - log (-u) = -(π * I) := by
  apply Complex.ext
  · simp [log_re]
  · simp [log_im, arg_neg_eq_arg_add_pi_of_im_neg hu]

lemma toFun_fst_of_γc {i k : Fin D.n} {s t : ℝ} (h : D.γc k s = D.γc i t) :
    (D.toFun k s).1 = (D.toFun i t).1 := toC_injective h

lemma not_cross_ends (p : Pass D) {t0 t : ℝ} (ht0 : t0 ∈ Ioo p.t p.e) {q : Pass D}
    (h : D.γc q.comp t = D.γc p.comp t0) (ht : t = q.t ∨ t = q.e) : False := by
  apply not_cross_of_mem p ht0
  rw [← toFun_fst_of_γc h]
  rcases ht with rfl | rfl
  · exact q.2.2
  · have := toFun_fst_of_γc (γc_e q)
    have h2 : (D.toFun q.comp q.e).1 = ((succ D q).cross : ℝ × ℝ) := toC_injective (γc_e q)
    rw [h2]; exact (succ D q).cross.2

lemma mem_Ioo_of_eq (p : Pass D) {t0 t : ℝ} (ht0 : t0 ∈ Ioo p.t p.e) {q : Pass D}
    (ht : t ∈ Icc q.t q.e) (h : D.γc q.comp t = D.γc p.comp t0) : t ∈ Ioo q.t q.e := by
  refine ⟨lt_of_le_of_ne ht.1 fun h' => not_cross_ends p ht0 h (Or.inl h'.symm),
    lt_of_le_of_ne ht.2 fun h' => not_cross_ends p ht0 h (Or.inr h')⟩

/-- Distinct edges do not meet in their interiors. -/
lemma edge_disjoint (p q : Pass D) {t0 t : ℝ} (ht0 : t0 ∈ Ioo p.t p.e) (ht : t ∈ Icc q.t q.e)
    (h : D.γc q.comp t = D.γc p.comp t0) : q = p ∧ t = t0 := by
  have ht' := mem_Ioo_of_eq p ht0 ht h
  obtain ⟨hc, m, hm⟩ := preimage_of_not_cross (not_cross_of_mem p ht0) h
  have hp1 := p.t_mem; have hq1 := q.t_mem
  have hpe : p.e ≤ p.t + 1 := by unfold Pass.e; linarith [gap_le_one p (succ D p)]
  have hqe : q.e ≤ q.t + 1 := by unfold Pass.e; linarith [gap_le_one q (succ D q)]
  rcases lt_trichotomy q.t (p.t + m) with hlt | heq | hgt
  · exfalso
    apply not_cross_of_mem q (t := p.t + m) ⟨hlt, by linarith [ht'.2, ht0.1]⟩
    have : D.γc q.comp (p.t + m) = D.γc p.comp p.t := by rw [hc, γc_add_int]
    rw [toFun_fst_of_γc this]; exact p.2.2
  · have hm0 : m = 0 := by
      have h1 : (m : ℝ) < 1 := by linarith [hq1.2, hp1.1]
      have h2 : (-1 : ℝ) < m := by linarith [hq1.1, hp1.2]
      have : m < 1 := by exact_mod_cast h1
      have : -1 < m := by exact_mod_cast h2
      omega
    subst hm0
    simp only [Int.cast_zero, add_zero] at heq hm
    exact ⟨Pass.ext hc heq, hm⟩
  · exfalso
    apply not_cross_of_mem p (t := q.t - m) ⟨by linarith, by linarith [ht'.1, ht0.2]⟩
    have : D.γc p.comp (q.t - m) = D.γc q.comp q.t := by
      rw [← hc]; have := γc_add_int q.comp (q.t - m) m; rw [sub_add_cancel] at this
      exact this.symm
    rw [toFun_fst_of_γc this]; exact q.2.2

lemma edge_integrable {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) {c d : ℝ} {w : ℂ}
    (hw : ∀ t ∈ uIcc c d, γ t ≠ w) :
    IntervalIntegrable (fun t => deriv γ t / (γ t - w)) MeasureTheory.volume c d := by
  apply ContinuousOn.intervalIntegrable
  have := hγ.continuous
  exact ((hγ.continuous_deriv le_rfl).continuousOn).div (by fun_prop)
    fun t ht => sub_ne_zero.2 (hw t ht)

/-- The jump across an edge: left value minus right value is `2πi` times the weight. -/
theorem jump (f : D.code.C × ZMod 4 → ℝ) (p : Pass D) {Vl Vr : ℂ}
    (hl : ∀ t ∈ Ioo p.t p.e, ∀ w : ℂ, 0 < 1 * det (deriv (D.γc p.comp) t) w →
      D.SideVal f p.comp t w Vl)
    (hr : ∀ t ∈ Ioo p.t p.e, ∀ w : ℂ, 0 < -1 * det (deriv (D.γc p.comp) t) w →
      D.SideVal f p.comp t w Vr) :
    Vl - Vr = 2 * π * I * D.wt f p := by
  set i := p.comp
  set γ := D.γc i
  have ht0 : (p.t + p.e) / 2 ∈ Ioo p.t p.e := by constructor <;> linarith [p.t_lt_e]
  set t0 := (p.t + p.e) / 2
  set y := γ t0
  set v := deriv γ t0
  have hv : v ≠ 0 := deriv_γc_ne i t0
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨δ1, hδ1, hest⟩ := strict_est (D := D) i t0 (κ := ‖v‖ / 2) (by positivity)
  set δ := min (δ1 / 2) (min ((t0 - p.t) / 2) ((p.e - t0) / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith [ht0.1]) (by linarith [ht0.2]))
  have hδ1' : δ ≤ δ1 / 2 := min_le_left _ _
  have hδa : δ ≤ (t0 - p.t) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ (p.e - t0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set a := t0 - δ
  set b := t0 + δ
  have hZ' : ∀ t ∈ Icc a b, |((γ t - y) / v).re - (t - t0)| ≤ |t - t0| / 2 := by
    intro t ht
    have h1 := hest t t0 (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]) (by simpa)
    have h2 : (γ t - y) / v - ((t - t0 : ℝ) : ℂ) = (γ t - y - ((t - t0 : ℝ) : ℂ) * v) / v := by
      field_simp
    have h3 : ‖(γ t - y) / v - ((t - t0 : ℝ) : ℂ)‖ ≤ |t - t0| / 2 := by
      rw [h2, norm_div]
      rw [div_le_iff₀ hvn]
      calc ‖γ t - y - ((t - t0 : ℝ) : ℂ) * v‖ ≤ ‖v‖ / 2 * |t - t0| := h1
        _ = |t - t0| / 2 * ‖v‖ := by ring
    have h4 := abs_re_le_norm ((γ t - y) / v - ((t - t0 : ℝ) : ℂ))
    simp only [sub_re, ofReal_re] at h4
    linarith
  have hZ : ∀ t ∈ Icc a b, t ≠ t0 → ((γ t - γ t0) / v).re ≠ 0 := by
    intro t ht hne h0
    have := hZ' t ht
    rw [h0] at this
    have : 0 < |t - t0| := abs_pos.2 (sub_ne_zero.2 hne)
    rw [zero_sub, abs_neg] at *
    linarith
  have hZb : 0 < ((γ b - y) / v).re := by
    have := hZ' b ⟨by linarith, le_rfl⟩
    rw [show b - t0 = δ by ring, abs_of_pos hδ] at this
    linarith [neg_abs_le (((γ b - y) / v).re - δ)]
  have hZa : ((γ a - y) / v).re < 0 := by
    have := hZ' a ⟨le_rfl, by linarith⟩
    rw [show a - t0 = -δ by ring, abs_neg, abs_of_pos hδ] at this
    linarith [le_abs_self (((γ a - y) / v).re - -δ)]
  have hsub : ∀ t ∈ Icc p.t p.e, t ∉ Ioo a b → γ t ≠ y := by
    intro t ht hn h
    obtain ⟨-, rfl⟩ := edge_disjoint p p ht0 ht h
    exact hn ⟨by linarith, by linarith⟩
  set R : ℂ → ℂ := fun w => ∑ q ∈ Finset.univ.erase p,
      (D.wt f q : ℂ) * A2P.edgeInt (D.γc q.comp) q.t q.e w +
    (D.wt f p : ℂ) * (A2P.edgeInt γ p.t a w + A2P.edgeInt γ b p.e w)
  have hRc : ContinuousAt R y := by
    have hq : ∀ q ∈ Finset.univ.erase p, ContinuousAt (fun w =>
        (D.wt f q : ℂ) * A2P.edgeInt (D.γc q.comp) q.t q.e w) y := by
      intro q hq
      refine continuousAt_const.mul (A2P.hasDerivAt_edgeInt (γc_contDiff_one _) q.t_lt_e.le
        fun t ht h => (Finset.ne_of_mem_erase hq) (edge_disjoint p q ht0 ht h).1).continuousAt
    have hsum : ContinuousAt (fun w => ∑ q ∈ Finset.univ.erase p,
        (D.wt f q : ℂ) * A2P.edgeInt (D.γc q.comp) q.t q.e w) y := tendsto_finsetSum _ hq
    refine hsum.add (continuousAt_const.mul
      ((A2P.hasDerivAt_edgeInt (γc_contDiff_one _) (by linarith) fun t ht => hsub t
        ⟨ht.1, by linarith [ht.2]⟩ fun h => by linarith [h.1, ht.2]).continuousAt.add
      (A2P.hasDerivAt_edgeInt (γc_contDiff_one _) (by linarith) fun t ht => hsub t
        ⟨by linarith [ht.1], ht.2⟩ fun h => by linarith [h.2, ht.1]).continuousAt))
  have hdec : ∀ w ∉ D.imageC, D.Φ f w = R w + D.wt f p *
      ∫ t in a..b, deriv γ t / (γ t - w) := by
    intro w hw
    have hne : ∀ t, γ t ≠ w := fun t h => hw (mem_iUnion.2 ⟨i, t, h⟩)
    have hint : ∀ c d, IntervalIntegrable (fun t => deriv γ t / (γ t - w))
        MeasureTheory.volume c d := fun c d =>
      edge_integrable (γc_contDiff_one i) fun t _ => hne t
    have hsplit : A2P.edgeInt γ p.t p.e w = A2P.edgeInt γ p.t a w +
        (∫ t in a..b, deriv γ t / (γ t - w)) + A2P.edgeInt γ b p.e w := by
      unfold A2P.edgeInt
      rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
        intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    simp only [Φ, R]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    change (D.wt f p : ℂ) * A2P.edgeInt γ p.t p.e w + _ = _
    rw [hsplit]; ring
  have hIv : 0 < 1 * det v (I * v) := by
    have := normal_det (σ := 1) (Or.inl rfl) v v
    simp only [sub_self, norm_zero, mul_zero, sub_zero, ofReal_one, one_mul] at this
    linarith [pow_pos hvn 2]
  have hIv' : 0 < -1 * det v (-(I * v)) := by
    have : det v (-(I * v)) = - det v (I * v) := by simp [det]; ring
    rw [this]; linarith
  have hL := hl t0 ht0 _ hIv
  have hR := hr t0 ht0 _ hIv'
  set Zb := (γ b - y) / v
  set Za := (γ a - y) / v
  set G : ℝ → ℂ := fun ρ => R (y + ρ * (I * v)) - R (y + (-ρ : ℝ) * (I * v)) +
    D.wt f p * ((log (I * Zb + ρ) - log (I * Za + ρ)) -
      (log (-(I * Zb) + ρ) - log (-(I * Za) + ρ)))
  have hdIv : det v (I * v) = ‖v‖ ^ 2 := by
    simp [det, Complex.sq_norm, Complex.normSq_apply]
  obtain ⟨η, hη, ρ0, hρ0, htube⟩ := tube i t0 (not_cross_of_mem p ht0) (c := ‖v‖ ^ 2)
    (M := ‖v‖) (by positivity) hvn
  have hoff : ∀ ρ : ℝ, 0 < ρ → ρ < ρ0 → y + ρ * (I * v) ∉ D.imageC ∧
      y + (-ρ : ℝ) * (I * v) ∉ D.imageC := by
    intro ρ hρ hρ'
    constructor
    · exact htube t0 (by simpa) _ (by simp) (by rw [hdIv, abs_of_nonneg (by positivity)])
        ρ hρ hρ'
    · have := htube t0 (by simpa) (-(I * v)) (by simp)
        (by rw [show det v (-(I * v)) = -det v (I * v) by simp [det]; ring, abs_neg, hdIv,
          abs_of_nonneg (by positivity)]) ρ hρ hρ'
      rwa [mul_neg, ← neg_mul, ← ofReal_neg] at this
  have hevent : ∀ᶠ ρ : ℝ in 𝓝[>] 0, Vl - Vr = G ρ := by
    filter_upwards [hL, hR, Ioo_mem_nhdsGT hρ0] with ρ h1 h2 hρ
    obtain ⟨hw1, hw2⟩ := hoff ρ hρ.1 hρ.2
    rw [← h1, ← h2, mul_neg, ← neg_mul, ← ofReal_neg, hdec _ hw1, hdec _ hw2]
    rw [local_log (γc_contDiff_one i) (by linarith) hv hZ (s := 1) (Or.inl rfl)
      (by simpa using hρ.1)]
    rw [local_log (γc_contDiff_one i) (by linarith) hv hZ (s := -1) (Or.inr rfl)
      (by simpa using hρ.1)]
    simp only [G, Zb, Za, y, γ]
    push_cast
    ring_nf
  have hslit : ∀ u : ℂ, u.im ≠ 0 → u ∈ slitPlane := fun u h => mem_slitPlane_iff.2 (Or.inr h)
  have hGc : ContinuousAt G 0 := by
    have hc1 : ContinuousAt (fun ρ : ℝ => y + ρ * (I * v)) 0 := by fun_prop
    have hc2 : ContinuousAt (fun ρ : ℝ => y + (-ρ : ℝ) * (I * v)) 0 := by fun_prop
    have hlog : ∀ u : ℂ, u.im ≠ 0 → ContinuousAt (fun ρ : ℝ => log (u + ρ)) 0 := by
      intro u hu
      refine ContinuousAt.comp (g := Complex.log) ?_ (by fun_prop)
      simpa using continuousAt_clog (hslit u hu)
    refine ((ContinuousAt.comp (g := R) (by simpa using hRc) hc1).sub
      (ContinuousAt.comp (g := R) (by simpa using hRc) hc2)).add
      (continuousAt_const.mul (((hlog _ ?_).sub (hlog _ ?_)).sub ((hlog _ ?_).sub (hlog _ ?_))))
    all_goals (simp; linarith)
  have hG0 : G 0 = 2 * π * I * D.wt f p := by
    simp only [G, ofReal_zero, zero_mul, add_zero, neg_zero, sub_self, zero_add]
    rw [show log (I * Zb) - log (I * Za) - (log (-(I * Zb)) - log (-(I * Za))) =
      (log (I * Zb) - log (-(I * Zb))) - (log (I * Za) - log (-(I * Za))) by ring,
      log_sub_log_neg_of_im_pos (by simpa using hZb),
      log_sub_log_neg_of_im_neg (by simpa using hZa)]
    ring
  have ht1 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hGc.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto G (𝓝[>] 0) (𝓝 (Vl - Vr)) :=
    tendsto_const_nhds.congr' hevent
  rw [← hG0]
  exact tendsto_nhds_unique ht2 ht1

end Khovanov.PlaneDiagram

open Set Filter Topology

namespace Khovanov.PlaneDiagram

variable {D : PlaneDiagram}

/-- First coordinate in the basis `u, v`. -/
noncomputable def crA (u v z : ℂ) : ℝ := det z v / det u v

/-- Second coordinate in the basis `u, v`. -/
noncomputable def crB (u v z : ℂ) : ℝ := det u z / det u v

lemma crA_add (u v z w : ℂ) : crA u v (z + w) = crA u v z + crA u v w := by
  simp [crA, det]; ring

lemma crB_add (u v z w : ℂ) : crB u v (z + w) = crB u v z + crB u v w := by
  simp [crB, det]; ring

lemma crA_smul (u v z : ℂ) (r : ℝ) : crA u v (r * z) = r * crA u v z := by
  simp [crA, det]; ring

lemma crB_smul (u v z : ℂ) (r : ℝ) : crB u v (r * z) = r * crB u v z := by
  simp [crB, det]; ring

lemma crA_u {u v : ℂ} (hd : det u v ≠ 0) : crA u v u = 1 := div_self hd
lemma crB_v {u v : ℂ} (hd : det u v ≠ 0) : crB u v v = 1 := div_self hd
lemma crA_v (u v : ℂ) : crA u v v = 0 := by simp [crA, det]; ring_nf; simp
lemma crB_u (u v : ℂ) : crB u v u = 0 := by simp [crB, det]; ring_nf; simp

lemma crA_swap (u v z : ℂ) : crA v u z = crB u v z := by
  simp only [crA, crB, det]
  rw [show z.re * u.im - z.im * u.re = -(u.re * z.im - u.im * z.re) by ring,
    show v.re * u.im - v.im * u.re = -(u.re * v.im - u.im * v.re) by ring, neg_div_neg_eq]

lemma crB_swap (u v z : ℂ) : crB v u z = crA u v z := by
  simp only [crA, crB, det]
  rw [show v.re * z.im - v.im * z.re = -(z.re * v.im - z.im * v.re) by ring,
    show v.re * u.im - v.im * u.re = -(u.re * v.im - u.im * v.re) by ring, neg_div_neg_eq]

lemma coord_decomp {u v : ℂ} (hd : det u v ≠ 0) (z : ℂ) :
    z = (crA u v z : ℂ) * u + (crB u v z : ℂ) * v := by
  have hd' : (det u v : ℂ) ≠ 0 := by exact_mod_cast hd
  simp only [crA, crB]
  push_cast
  field_simp
  apply Complex.ext <;> simp [det] <;> ring

lemma abs_crA_le (u v z : ℂ) : |crA u v z| ≤ (‖u‖ + ‖v‖) / |det u v| * ‖z‖ := by
  unfold crA
  rw [abs_div, div_mul_eq_mul_div]
  gcongr
  calc |det z v| ≤ ‖z‖ * ‖v‖ := abs_det_le z v
    _ ≤ (‖u‖ + ‖v‖) * ‖z‖ := by nlinarith [norm_nonneg u, norm_nonneg z]

lemma abs_crB_le (u v z : ℂ) : |crB u v z| ≤ (‖u‖ + ‖v‖) / |det u v| * ‖z‖ := by
  unfold crB
  rw [abs_div, div_mul_eq_mul_div]
  gcongr
  calc |det u z| ≤ ‖u‖ * ‖z‖ := abs_det_le u z
    _ ≤ (‖u‖ + ‖v‖) * ‖z‖ := by nlinarith [norm_nonneg v, norm_nonneg z]

/-- The open sector between the branch directions `σ₁ u` and `σ₂ v` near `X`. -/
def sector (u v X : ℂ) (σ1 σ2 l : ℝ) : Set ℂ :=
  {z | 0 < σ1 * crA u v (z - X) ∧ 0 < σ2 * crB u v (z - X) ∧
    σ1 * crA u v (z - X) < 2 * (σ2 * crB u v (z - X)) ∧
    σ2 * crB u v (z - X) < 2 * (σ1 * crA u v (z - X)) ∧
    σ1 * crA u v (z - X) + σ2 * crB u v (z - X) < l}

lemma sector_swap (u v X : ℂ) (σ1 σ2 l : ℝ) : sector v u X σ2 σ1 l = sector u v X σ1 σ2 l := by
  ext z
  simp only [sector, mem_ofPred_eq]
  rw [crA_swap u v, crB_swap u v]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h2, h1, h4, h3, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h2, h1, h4, h3, by linarith⟩

lemma convex_sector (u v X : ℂ) (σ1 σ2 l : ℝ) : Convex ℝ (sector u v X σ1 σ2 l) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  have hc : a • x + b • y - X = (a : ℂ) * (x - X) + (b : ℂ) * (y - X) := by
    rw [Complex.real_smul, Complex.real_smul]
    have : (a : ℂ) + b = 1 := by exact_mod_cast hab
    linear_combination X * this
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5⟩ := hy
  simp only [sector, mem_ofPred_eq, hc, crA_add, crB_add, crA_smul, crB_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos ha x1, mul_pos hb y1]
  · nlinarith [mul_pos ha x2, mul_pos hb y2]
  · nlinarith [mul_lt_mul_of_pos_left x3 ha, mul_lt_mul_of_pos_left y3 hb]
  · nlinarith [mul_lt_mul_of_pos_left x4 ha, mul_lt_mul_of_pos_left y4 hb]
  · nlinarith [mul_lt_mul_of_pos_left x5 ha, mul_lt_mul_of_pos_left y5 hb]

lemma sector_mono {u v X : ℂ} {σ1 σ2 l l' : ℝ} (h : l ≤ l') :
    sector u v X σ1 σ2 l ⊆ sector u v X σ1 σ2 l' :=
  fun _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5.trans_le h⟩

lemma sig_abs {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (a : ℝ) : |σ * a| = |a| := by
  rcases hσ with rfl | rfl <;> simp

lemma sig_pos {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a : ℝ} (h : 0 < σ * a) : σ * a = |a| := by
  rw [← sig_abs hσ a, abs_of_pos h]

/-- The chart at a crossing: transverse segments from one branch towards the other miss the
picture, and end in a sector that misses the picture. -/
theorem chart (i j : Fin D.n) (s1 s2 : ℝ)
    (hpre : ∀ k s, D.γc k s = D.γc i s1 →
      (k = i ∧ ∃ m : ℤ, s = s1 + m) ∨ (k = j ∧ ∃ m : ℤ, s = s2 + m))
    (hX : D.γc j s2 = D.γc i s1)
    (hd : det (deriv (D.γc i) s1) (deriv (D.γc j) s2) ≠ 0) :
    ∃ τ0 > 0, ∃ l > 0, (∀ σ1 σ2 : ℝ, (σ1 = 1 ∨ σ1 = -1) → (σ2 = 1 ∨ σ2 = -1) →
      sector (deriv (D.γc i) s1) (deriv (D.γc j) s2) (D.γc i s1) σ1 σ2 l ⊆ D.imageCᶜ) ∧
    ∀ τ, 0 < τ → τ < τ0 → ∀ σ1 σ2 : ℝ, (σ1 = 1 ∨ σ1 = -1) → (σ2 = 1 ∨ σ2 = -1) →
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ τ →
        D.γc i (s1 + σ1 * τ) + ρ * (σ2 * deriv (D.γc j) s2) ∉ D.imageC) ∧
      D.γc i (s1 + σ1 * τ) + τ * (σ2 * deriv (D.γc j) s2) ∈
        sector (deriv (D.γc i) s1) (deriv (D.γc j) s2) (D.γc i s1) σ1 σ2 (3 * τ) := by
  set u := deriv (D.γc i) s1
  set v := deriv (D.γc j) s2
  set X := D.γc i s1
  have hu : 0 < ‖u‖ := norm_pos_iff.2 (deriv_γc_ne i s1)
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (deriv_γc_ne j s2)
  have hdp : 0 < |det u v| := abs_pos.2 hd
  set K := (‖u‖ + ‖v‖) / |det u v|
  have hK : 0 < K := by positivity
  set κ := 1 / (8 * K)
  have hκ : 0 < κ := by positivity
  have hKκ : K * κ = 1 / 8 := by simp only [κ]; field_simp
  have hA : ∀ z, |crA u v z| ≤ K * ‖z‖ := abs_crA_le u v
  have hB : ∀ z, |crB u v z| ≤ K * ‖z‖ := abs_crB_le u v
  have hAκ : ∀ z (e : ℝ), ‖z‖ ≤ κ * |e| → |crA u v z| ≤ |e| / 8 := by
    intro z e h
    calc |crA u v z| ≤ K * ‖z‖ := hA z
      _ ≤ K * (κ * |e|) := by gcongr
      _ = |e| / 8 := by rw [← mul_assoc, hKκ]; ring
  have hBκ : ∀ z (e : ℝ), ‖z‖ ≤ κ * |e| → |crB u v z| ≤ |e| / 8 := by
    intro z e h
    calc |crB u v z| ≤ K * ‖z‖ := hB z
      _ ≤ K * (κ * |e|) := by gcongr
      _ = |e| / 8 := by rw [← mul_assoc, hKκ]; ring
  obtain ⟨δa, hδa, hesta⟩ := strict_est (D := D) i s1 hκ
  obtain ⟨δb, hδb, hestb⟩ := strict_est (D := D) j s2 hκ
  set δ := min δa δb
  have hδ : 0 < δ := lt_min hδa hδb
  obtain ⟨r, hr, hfar⟩ := far (D := D) X (half_pos hδ)
  have hE1 : ∀ s, |s - s1| < δ → ‖D.γc i s - X - ((s - s1 : ℝ) : ℂ) * u‖ ≤ κ * |s - s1| :=
    fun s hs => hesta s s1 (hs.trans_le (min_le_left _ _)) (by simpa using hδa)
  have hE2 : ∀ s, |s - s2| < δ → ‖D.γc j s - X - ((s - s2 : ℝ) : ℂ) * v‖ ≤ κ * |s - s2| := by
    intro s hs
    rw [← hX]
    exact hestb s s2 (hs.trans_le (min_le_right _ _)) (by simpa using hδb)
  have hnear : ∀ z ∈ D.imageC, ‖z - X‖ < r →
      (∃ s, |s - s1| < δ / 2 ∧ D.γc i s = z) ∨ (∃ s, |s - s2| < δ / 2 ∧ D.γc j s = z) := by
    rintro z hz hzr
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨s', hs', hss'⟩ := hfar k s hzr
    rcases hpre k s' hs' with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
    · left
      refine ⟨s - m, by rw [show s - m - s1 = s - s' by rw [hm]; ring]; exact hss', ?_⟩
      have := γc_add_int k (s - m) m; rw [sub_add_cancel] at this; exact this.symm
    · right
      refine ⟨s - m, by rw [show s - m - s2 = s - s' by rw [hm]; ring]; exact hss', ?_⟩
      have := γc_add_int k (s - m) m; rw [sub_add_cancel] at this; exact this.symm
  have hdecA : ∀ (a b : ℝ) (E : ℂ), crA u v ((a : ℂ) * u + (b : ℂ) * v + E) =
      a + crA u v E := by
    intro a b E; rw [crA_add, crA_add, crA_smul, crA_smul, crA_u hd, crA_v]; ring
  have hdecB : ∀ (a b : ℝ) (E : ℂ), crB u v ((a : ℂ) * u + (b : ℂ) * v + E) =
      b + crB u v E := by
    intro a b E; rw [crB_add, crB_add, crB_smul, crB_smul, crB_u, crB_v hd]; ring
  set l := r / (2 * (‖u‖ + ‖v‖))
  have hl : 0 < l := by positivity
  refine ⟨min (δ / 2) (r / (2 * (‖u‖ + ‖v‖ + κ))), lt_min (half_pos hδ) (by positivity), l, hl,
    ?_, ?_⟩
  ·
    intro σ1 σ2 hσ1 hσ2 z hzS hz
    obtain ⟨h1, h2, h3, h4, h5⟩ := hzS
    have hzA := sig_pos hσ1 h1
    have hzB := sig_pos hσ2 h2
    have hzr : ‖z - X‖ < r := by
      have := coord_decomp hd (z - X)
      calc ‖z - X‖ = ‖(crA u v (z - X) : ℂ) * u + (crB u v (z - X) : ℂ) * v‖ := by
            rw [← this]
        _ ≤ |crA u v (z - X)| * ‖u‖ + |crB u v (z - X)| * ‖v‖ := by
            refine (norm_add_le _ _).trans ?_
            simp
        _ ≤ l * ‖u‖ + l * ‖v‖ := by gcongr <;> linarith
        _ = r / 2 := by simp only [l]; field_simp
        _ < r := half_lt_self hr
    have hb2 : σ2 * crB u v (z - X) ≤ |crB u v (z - X)| := by
      rw [← sig_abs hσ2]; exact le_abs_self _
    have ha2 : σ1 * crA u v (z - X) ≤ |crA u v (z - X)| := by
      rw [← sig_abs hσ1]; exact le_abs_self _
    rcases hnear z hz hzr with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have hE := hE1 s (by linarith)
      set E := D.γc i s - X - ((s - s1 : ℝ) : ℂ) * u
      have hz' : D.γc i s - X = ((s - s1 : ℝ) : ℂ) * u + ((0 : ℝ) : ℂ) * v + E := by
        simp [E]
      have ha : crA u v (D.γc i s - X) = (s - s1) + crA u v E := by rw [hz', hdecA]
      have hb : crB u v (D.γc i s - X) = crB u v E := by rw [hz', hdecB, zero_add]
      have e1 := hAκ E _ hE
      have e2 := hBκ E _ hE
      have e3 : |s - s1| ≤ |crA u v (D.γc i s - X)| + |crA u v E| := by
        rw [ha]; have := abs_sub (s - s1 + crA u v E) (crA u v E); simp at this; linarith
      rw [hb] at hb2 h3
      linarith [abs_nonneg (s - s1)]
    · have hE := hE2 s (by linarith)
      set E := D.γc j s - X - ((s - s2 : ℝ) : ℂ) * v
      have hz' : D.γc j s - X = ((0 : ℝ) : ℂ) * u + ((s - s2 : ℝ) : ℂ) * v + E := by
        simp [E]
      have ha : crA u v (D.γc j s - X) = crA u v E := by rw [hz', hdecA, zero_add]
      have hb : crB u v (D.γc j s - X) = (s - s2) + crB u v E := by rw [hz', hdecB]
      have e1 := hAκ E _ hE
      have e2 := hBκ E _ hE
      have e3 : |s - s2| ≤ |crB u v (D.γc j s - X)| + |crB u v E| := by
        rw [hb]; have := abs_sub (s - s2 + crB u v E) (crB u v E); simp at this; linarith
      rw [ha] at ha2 h4
      linarith [abs_nonneg (s - s2)]
  · intro τ hτ hτ0 σ1 σ2 hσ1 hσ2
    have hτδ : τ < δ / 2 := hτ0.trans_le (min_le_left _ _)
    have hτr : τ < r / (2 * (‖u‖ + ‖v‖ + κ)) := hτ0.trans_le (min_le_right _ _)
    have hss1 : σ1 * σ1 = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
    have hss2 : σ2 * σ2 = 1 := by rcases hσ2 with rfl | rfl <;> norm_num
    set p1 := s1 + σ1 * τ
    have hp1 : |p1 - s1| = τ := by
      simp only [p1, add_sub_cancel_left]; rw [sig_abs hσ1, abs_of_pos hτ]
    have hE := hE1 p1 (by rw [hp1]; linarith)
    rw [hp1] at hE
    set E1 := D.γc i p1 - X - ((p1 - s1 : ℝ) : ℂ) * u
    have hp1' : p1 - s1 = σ1 * τ := by simp [p1]
    have hdec : ∀ ρ : ℝ, D.γc i p1 + ρ * (σ2 * v) - X =
        ((σ1 * τ : ℝ) : ℂ) * u + ((ρ * σ2 : ℝ) : ℂ) * v + E1 := by
      intro ρ; simp only [E1, hp1']; push_cast; ring
    have hA1 := hAκ E1 τ (by rwa [abs_of_pos hτ])
    have hB1 := hBκ E1 τ (by rwa [abs_of_pos hτ])
    rw [abs_of_pos hτ] at hA1 hB1
    refine ⟨fun ρ hρ hρτ hmem => ?_, ?_⟩
    · have hzr : ‖D.γc i p1 + ρ * (σ2 * v) - X‖ < r := by
        rw [hdec]
        have h1 : ‖((σ1 * τ : ℝ) : ℂ) * u‖ = τ * ‖u‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sig_abs hσ1, abs_of_pos hτ]
        have h2 : ‖((ρ * σ2 : ℝ) : ℂ) * v‖ = ρ * ‖v‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm ρ, sig_abs hσ2,
            abs_of_pos hρ]
        have h3 : ‖((σ1 * τ : ℝ) : ℂ) * u + ((ρ * σ2 : ℝ) : ℂ) * v + E1‖ ≤
            ‖((σ1 * τ : ℝ) : ℂ) * u‖ + ‖((ρ * σ2 : ℝ) : ℂ) * v‖ + ‖E1‖ := norm_add₃_le
        have h4 : τ * (‖u‖ + ‖v‖ + κ) < r / 2 := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (‖u‖ + ‖v‖ + κ))).1 hτr
          linarith
        have h5 : ρ * ‖v‖ ≤ τ * ‖v‖ := by gcongr
        linarith
      rcases hnear _ hmem hzr with ⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩
      · have hest := hesta s p1 (by linarith [min_le_left δa δb])
          (by rw [hp1]; linarith [min_le_left δa δb])
        rw [hs'] at hest
        set e := s - p1
        have hF : D.γc i p1 + ρ * (σ2 * v) - D.γc i p1 - (e : ℂ) * u =
            ((-e : ℝ) : ℂ) * u + ((ρ * σ2 : ℝ) : ℂ) * v + 0 := by push_cast; ring
        rw [hF] at hest
        have ha := hAκ _ e hest
        have hb := hBκ _ e hest
        rw [hdecA] at ha
        rw [hdecB] at hb
        simp only [show crA u v 0 = 0 by simp [crA, det], show crB u v 0 = 0 by simp [crB, det],
          add_zero, abs_neg] at ha hb
        rw [mul_comm, sig_abs hσ2, abs_of_pos hρ] at hb
        linarith [abs_nonneg e]
      · have hE' := hE2 s (by linarith)
        set E2 := D.γc j s - X - ((s - s2 : ℝ) : ℂ) * v
        have hz2 : D.γc j s - X = ((0 : ℝ) : ℂ) * u + ((s - s2 : ℝ) : ℂ) * v + E2 := by
          simp [E2]
        have hzz : D.γc j s - X = ((σ1 * τ : ℝ) : ℂ) * u + ((ρ * σ2 : ℝ) : ℂ) * v + E1 := by
          rw [hs']; exact hdec ρ
        have hA := congrArg (crA u v) (hz2.symm.trans hzz)
        have hB := congrArg (crB u v) (hz2.symm.trans hzz)
        rw [hdecA, hdecA] at hA
        rw [hdecB, hdecB] at hB
        have hA2 := hAκ E2 _ hE'
        have hB2 := hBκ E2 _ hE'
        have k1 : τ ≤ |crA u v E2| + |crA u v E1| := by
          have : σ1 * τ = crA u v E2 - crA u v E1 := by linarith
          have h := abs_sub (crA u v E2) (crA u v E1)
          rw [← this, sig_abs hσ1, abs_of_pos hτ] at h; exact h
        have k2 : |s - s2| ≤ |crB u v E1| + ρ + |crB u v E2| := by
          have : s - s2 = crB u v E1 + ρ * σ2 - crB u v E2 := by linarith
          rw [this]
          have h1 := abs_sub (crB u v E1 + ρ * σ2) (crB u v E2)
          have h2 := abs_add_le (crB u v E1) (ρ * σ2)
          have h3 : |ρ * σ2| = ρ := by rw [mul_comm, sig_abs hσ2, abs_of_pos hρ]
          linarith
        linarith [abs_nonneg (s - s2)]
    · have hA := hdecA (σ1 * τ) (τ * σ2) E1
      have hB := hdecB (σ1 * τ) (τ * σ2) E1
      rw [← hdec τ] at hA hB
      have ha := abs_le.1 (show |σ1 * crA u v E1| ≤ τ / 8 by rw [sig_abs hσ1]; exact hA1)
      have hb := abs_le.1 (show |σ2 * crB u v E1| ≤ τ / 8 by rw [sig_abs hσ2]; exact hB1)
      have eA : σ1 * crA u v (D.γc i p1 + τ * (σ2 * v) - X) = τ + σ1 * crA u v E1 := by
        rw [hA, mul_add, ← mul_assoc, hss1, one_mul]
      have eB : σ2 * crB u v (D.γc i p1 + τ * (σ2 * v) - X) = τ + σ2 * crB u v E1 := by
        rw [hB, mul_add, mul_comm τ σ2, ← mul_assoc, hss2, one_mul]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      all_goals (simp only [eA, eB]; linarith [ha.1, ha.2, hb.1, hb.2])

end Khovanov.PlaneDiagram

open Set Filter Topology

namespace Khovanov.PlaneDiagram

variable {D : PlaneDiagram}

lemma overPass_cross (x : D.crossings) : (overPass x).cross = x := by
  unfold overPass
  dsimp only
  split_ifs
  · exact (exists_pass_cross x).choose_spec
  · exact (partnerFun_cross _).trans (exists_pass_cross x).choose_spec

lemma underPass_cross (x : D.crossings) : (underPass x).cross = x :=
  (partnerFun_cross _).trans (overPass_cross x)

lemma underPass_ne (x : D.crossings) : underPass x ≠ overPass x := partnerFun_ne _

lemma pass_at {x : D.crossings} {q : Pass D} (h : q.cross = x) :
    q = overPass x ∨ q = underPass x := by
  by_cases hq : q = overPass x
  · exact Or.inl hq
  · right
    exact partner_unique (p := overPass x) (by rw [h, overPass_cross])
      (by rw [underPass_cross, overPass_cross]) hq (underPass_ne x)

lemma preimage_cross (x : D.crossings) {k : Fin D.n} {s : ℝ} (h : D.γc k s = toC x.1) :
    (k = (underPass x).comp ∧ ∃ m : ℤ, s = (underPass x).t + m) ∨
      (k = (overPass x).comp ∧ ∃ m : ℤ, s = (overPass x).t + m) := by
  have h1 : (D.toFun k s).1 = x.1 := toC_injective h
  set q := Pass.mk' k s (by rw [h1]; exact x.2)
  have hq : q.cross = x := by
    apply Subtype.ext
    change (D.toFun k (Int.fract s)).1 = x.1
    rw [Pass.toFun_fract, h1]
  have hs : s = q.t + ⌊s⌋ := by simp [q, Int.fract_add_floor]
  rcases pass_at hq with h2 | h2
  · right; rw [← h2]; exact ⟨rfl, _, hs⟩
  · left; rw [← h2]; exact ⟨rfl, _, hs⟩

lemma e_eq (p : Pass D) : p.e = (succ D p).t + ((⌊p.t - (succ D p).t⌋ + 1 : ℤ) : ℝ) := by
  obtain ⟨_, _⟩ := p.t_mem; obtain ⟨_, _⟩ := (succ D p).t_mem
  unfold Pass.e gap
  split_ifs with h
  · rw [show ⌊p.t - (succ D p).t⌋ = -1 from
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast; ring
  · rw [not_lt] at h
    rw [show ⌊p.t - (succ D p).t⌋ = 0 from
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast; ring

lemma det_cross_ne (x : D.crossings) :
    det (deriv (D.γc (underPass x).comp) (underPass x).t)
      (deriv (D.γc (overPass x).comp) (overPass x).t) ≠ 0 := by
  have h1 : (D.toFun (underPass x).comp (underPass x).t).1 =
      (D.toFun (overPass x).comp (overPass x).t).1 := by
    change ((underPass x).cross : ℝ × ℝ) = ((overPass x).cross : ℝ × ℝ)
    rw [underPass_cross, overPass_cross]
  have h2 : D.toFun (underPass x).comp (underPass x).t ≠
      D.toFun (overPass x).comp (overPass x).t := fun h =>
    underPass_ne x (Pass.eq_of_pt_eq h)
  have := D.transverse _ _ _ _ h1 h2
  rw [deriv_γc, deriv_γc]
  simpa [det, toC, velocity] using this

lemma ε_eq_one_iff (x : D.crossings) : ε x = 1 ↔
    det (deriv (D.γc (underPass x).comp) (underPass x).t)
      (deriv (D.γc (overPass x).comp) (overPass x).t) < 0 := by
  unfold ε crossingSign
  rw [deriv_γc, deriv_γc]
  have : ∀ a b : ℝ × ℝ, det (toC a) (toC b) = -(b.1 * a.2 - b.2 * a.1) := by
    intro a b; simp [det, toC]; ring
  rw [this, neg_lt_zero]
  split_ifs with h
  · simp only [true_iff]; exact sign_eq_one_iff.1 h
  · simp only [show (-1 : ℤˣ) ≠ 1 by decide, false_iff, not_lt]
    by_contra h'
    exact h (sign_eq_one_iff.2 (lt_of_not_ge h'))

end Khovanov.PlaneDiagram

open Set Filter Topology

namespace Khovanov.PlaneDiagram

variable {D : PlaneDiagram}

/-- The sign `±1` of a Boolean. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_cases (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

/-- The side value `s` of the edge leaving `r` forward (`b`) or backward (`!b`). -/
noncomputable def val (EV : Pass D → Bool → ℂ) (r : Pass D) (b s : Bool) : ℂ :=
  if b then EV r s else EV ((succ D).symm r) s

lemma det_smul_right (r : ℝ) (z w : ℂ) : det z (r * w) = r * det z w := by
  simp [det]; ring

/-- Side values along the two legs of a pass. -/
lemma leg_side (f : D.code.C × ZMod 4 → ℝ) (EV : Pass D → Bool → ℂ)
    (hEV : ∀ p b, ∀ t ∈ Ioo p.t p.e, ∀ w : ℂ, 0 < sg b * det (deriv (D.γc p.comp) t) w →
      D.SideVal f p.comp t w (EV p b)) (P : Pass D) (b1 : Bool) :
    ∃ τ1 > 0, ∀ τ, 0 < τ → τ < τ1 → ∀ (s : Bool) (w : ℂ),
      0 < sg s * det (deriv (D.γc P.comp) (P.t + sg b1 * τ)) w →
      D.SideVal f P.comp (P.t + sg b1 * τ) w (val EV P b1 s) := by
  cases b1
  · set P' := (succ D).symm P
    have hsP : succ D P' = P := Equiv.apply_symm_apply _ _
    have hc : P'.comp = P.comp := by rw [← succ_comp P', hsP]
    refine ⟨P'.e - P'.t, by linarith [P'.t_lt_e], fun τ hτ hτ1 s w hw => ?_⟩
    have ht : P'.e - τ ∈ Ioo P'.t P'.e := ⟨by linarith, by linarith⟩
    have hpar : P'.e - τ = (P.t + sg false * τ) + ((⌊P'.t - P.t⌋ + 1 : ℤ) : ℝ) := by
      rw [e_eq P', hsP]; simp [sg]; ring
    have key := hEV P' s (P'.e - τ) ht w (by rw [hc, hpar, deriv_γc_add_int]; exact hw)
    unfold SideVal at key ⊢
    simp only [val]
    rwa [hc, hpar, γc_add_int] at key
  · refine ⟨P.e - P.t, by linarith [P.t_lt_e], fun τ hτ hτ1 s w hw => ?_⟩
    simp only [val, sg, if_true, one_mul] at hw ⊢
    exact hEV P s _ ⟨by linarith, by linarith⟩ w hw

lemma side_ok {d g : ℝ} (hdg : 0 < d * g) (b : Bool) :
    0 < sg (b == decide (0 < d)) * (sg b * g) := by
  by_cases hd : 0 < d
  · have : 0 < g := pos_of_mul_pos_right hdg hd.le
    cases b <;> simp [sg, hd] <;> linarith
  · have hd' : d < 0 := lt_of_le_of_ne (not_lt.1 hd) (by rintro rfl; simp at hdg)
    have : g < 0 := by nlinarith
    cases b <;> simp [sg, hd] <;> linarith

lemma side_ok' {d g : ℝ} (hdg : 0 < -d * g) (b : Bool) :
    0 < sg (b != decide (0 < d)) * (sg b * g) := by
  by_cases hd : 0 < d
  · have : g < 0 := by nlinarith
    cases b <;> simp [sg, hd] <;> linarith
  · have hd' : d < 0 := lt_of_le_of_ne (not_lt.1 hd) (by rintro rfl; simp at hdg)
    have : 0 < g := by nlinarith
    cases b <;> simp [sg, hd] <;> linarith

/-- At a crossing, the side values of the under leg `b1` and the over leg `b2` facing the same
sector agree. -/
theorem star (f : D.code.C × ZMod 4 → ℝ) (hf : D.code.IsCycle f) (EV : Pass D → Bool → ℂ)
    (hEV : ∀ p b, ∀ t ∈ Ioo p.t p.e, ∀ w : ℂ, 0 < sg b * det (deriv (D.γc p.comp) t) w →
      D.SideVal f p.comp t w (EV p b)) (x : D.crossings) (b1 b2 : Bool) :
    val EV (underPass x) b1 (b2 == decide (0 < det (deriv (D.γc (underPass x).comp)
      (underPass x).t) (deriv (D.γc (overPass x).comp) (overPass x).t))) =
    val EV (overPass x) b2 (b1 != decide (0 < det (deriv (D.γc (underPass x).comp)
      (underPass x).t) (deriv (D.γc (overPass x).comp) (overPass x).t))) := by
  set P := underPass x
  set Q := overPass x
  set u := deriv (D.γc P.comp) P.t
  set v := deriv (D.γc Q.comp) Q.t
  set d := det u v
  have hd : d ≠ 0 := det_cross_ne x
  have hXP : D.γc P.comp P.t = toC x.1 := by rw [γc_pass, underPass_cross]
  have hXQ : D.γc Q.comp Q.t = toC x.1 := by rw [γc_pass, overPass_cross]
  have hX : D.γc Q.comp Q.t = D.γc P.comp P.t := hXQ.trans hXP.symm
  have hpre : ∀ k s, D.γc k s = D.γc P.comp P.t →
      (k = P.comp ∧ ∃ m : ℤ, s = P.t + m) ∨ (k = Q.comp ∧ ∃ m : ℤ, s = Q.t + m) := by
    intro k s h; rw [hXP] at h; exact preimage_cross x h
  have hpre' : ∀ k s, D.γc k s = D.γc Q.comp Q.t →
      (k = Q.comp ∧ ∃ m : ℤ, s = Q.t + m) ∨ (k = P.comp ∧ ∃ m : ℤ, s = P.t + m) := by
    intro k s h; rw [hX] at h; exact (hpre k s h).symm
  have hd' : det v u ≠ 0 := by
    have : det v u = -d := by simp [d, det]; ring
    rw [this]; exact neg_ne_zero.2 hd
  obtain ⟨τ0, hτ0, l, hl, hsec, hseg⟩ := chart P.comp Q.comp P.t Q.t hpre hX hd
  obtain ⟨τ0', hτ0', l', hl', -, hseg'⟩ := chart Q.comp P.comp Q.t P.t hpre' hX.symm hd'
  obtain ⟨τ1, hτ1, hP⟩ := leg_side f EV hEV P b1
  obtain ⟨τ2, hτ2, hQ⟩ := leg_side f EV hEV Q b2
  have hcd : ∀ (k : Fin D.n) (t0 c : ℝ) (z : ℂ), Continuous fun τ : ℝ =>
      det (deriv (D.γc k) (t0 + c * τ)) z := by
    intro k t0 c z
    have := (γc_contDiff_one (D := D) k).continuous_deriv le_rfl
    simp only [det]; fun_prop
  have hcP : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < d * det (deriv (D.γc P.comp) (P.t + sg b1 * τ)) v := by
    have hc : ContinuousAt (fun τ : ℝ => d * det (deriv (D.γc P.comp) (P.t + sg b1 * τ)) v) 0 :=
      (continuous_const.mul (hcd P.comp P.t (sg b1) v)).continuousAt
    refine hc.eventually (Ioi_mem_nhds ?_)
    simp only [mul_zero, add_zero]; exact mul_self_pos.2 hd
  have hcQ : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < -d * det (deriv (D.γc Q.comp) (Q.t + sg b2 * τ)) u := by
    have hc : ContinuousAt (fun τ : ℝ => -d * det (deriv (D.γc Q.comp) (Q.t + sg b2 * τ)) u)
        0 := (continuous_const.mul (hcd Q.comp Q.t (sg b2) u)).continuousAt
    refine hc.eventually (Ioi_mem_nhds ?_)
    simp only [mul_zero, add_zero]
    have : det v u = -d := by simp [d, det]; ring
    rw [this, neg_mul_neg]; exact mul_self_pos.2 hd
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ τ < τ0 ∧ τ < τ0' ∧ τ < τ1 ∧ τ < τ2 ∧
      τ < l / 3 ∧ τ < l' / 3 ∧
      0 < d * det (deriv (D.γc P.comp) (P.t + sg b1 * τ)) v ∧
      0 < -d * det (deriv (D.γc Q.comp) (Q.t + sg b2 * τ)) u := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hτ0),
      nhdsWithin_le_nhds (Iio_mem_nhds hτ0'), nhdsWithin_le_nhds (Iio_mem_nhds hτ1),
      nhdsWithin_le_nhds (Iio_mem_nhds hτ2),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < l / 3 by positivity)),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < l' / 3 by positivity)),
      nhdsWithin_le_nhds hcP, nhdsWithin_le_nhds hcQ] with τ h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨τ, hτ, hτa, hτb, hτc, hτd, hτe, hτf, hg1, hg2⟩ := hev.exists
  have sP := side_ok hg1 b2
  have sQ := side_ok' hg2 b1
  rw [← det_smul_right] at sP sQ
  have h1 := hP τ hτ hτc _ _ sP
  have h2 := hQ τ hτ hτd _ _ sQ
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, hρ⟩ := ((h1.and h2).and (Ioc_mem_nhdsGT hτ)).exists
  set Y1 := D.γc P.comp (P.t + sg b1 * τ)
  set Y2 := D.γc Q.comp (Q.t + sg b2 * τ)
  obtain ⟨hs1, hm1⟩ := hseg τ hτ hτa (sg b1) (sg b2) (sg_cases b1) (sg_cases b2)
  obtain ⟨hs2, hm2⟩ := hseg' τ hτ hτb (sg b2) (sg b1) (sg_cases b2) (sg_cases b1)
  rw [hX, sector_swap] at hm2
  set Sct := sector u v (D.γc P.comp P.t) (sg b1) (sg b2) l
  have hm1' := sector_mono (l' := l) (by linarith) hm1
  have hm2' := sector_mono (l' := l) (by linarith) hm2
  set seg1 := (fun r : ℝ => Y1 + r * (sg b2 * v)) '' Ioc 0 τ
  set seg2 := (fun r : ℝ => Y2 + r * (sg b1 * u)) '' Ioc 0 τ
  have hp1 : IsPreconnected seg1 := isPreconnected_Ioc.image _ (by fun_prop)
  have hp2 : IsPreconnected seg2 := isPreconnected_Ioc.image _ (by fun_prop)
  have hB1 : Y1 + τ * (sg b2 * v) ∈ seg1 := ⟨τ, ⟨hτ, le_rfl⟩, rfl⟩
  have hB2 : Y2 + τ * (sg b1 * u) ∈ seg2 := ⟨τ, ⟨hτ, le_rfl⟩, rfl⟩
  have hS : IsPreconnected (seg1 ∪ Sct ∪ seg2) :=
    (hp1.union _ hB1 hm1' (convex_sector _ _ _ _ _ _).isPreconnected).union _
      (Or.inr hm2') hB2 hp2
  have hSU : seg1 ∪ Sct ∪ seg2 ⊆ D.imageCᶜ := by
    rintro z ((⟨r, hr, rfl⟩ | hz) | ⟨r, hr, rfl⟩)
    · exact hs1 r hr.1 hr.2
    · exact hsec _ _ (sg_cases b1) (sg_cases b2) hz
    · exact hs2 r hr.1 hr.2
  have := Φ_const f hf hS hSU (a := Y1 + ρ * (sg b2 * v)) (b := Y2 + ρ * (sg b1 * u))
    (Or.inl (Or.inl ⟨ρ, hρ, rfl⟩)) (Or.inr ⟨ρ, hρ, rfl⟩)
  rw [← hρ1, ← hρ2]
  exact this

end Khovanov.PlaneDiagram

open Set Filter Topology Complex Real

namespace Khovanov.PlaneDiagram

variable {D : PlaneDiagram}

/-- The sector identity at a crossing, leg by leg: the left side of leg `k` is the right side of
leg `k + 1`. -/
lemma sector_leg (f : D.code.C × ZMod 4 → ℝ) (hf : D.code.IsCycle f) (EV : Pass D → Bool → ℂ)
    (hEV : ∀ p b, ∀ t ∈ Ioo p.t p.e, ∀ w : ℂ, 0 < sg b * det (deriv (D.γc p.comp) t) w →
      D.SideVal f p.comp t w (EV p b)) (x : D.crossings) (k : ZMod 4) :
    val EV (leg x k).1 (leg x k).2 (leg x k).2 =
      val EV (leg x (k + 1)).1 (leg x (k + 1)).2 (!(leg x (k + 1)).2) := by
  have hst := star f hf EV hEV x
  set dpos := decide (0 < det (deriv (D.γc (underPass x).comp) (underPass x).t)
    (deriv (D.γc (overPass x).comp) (overPass x).t))
  have hd := det_cross_ne x
  have he : decide (ε x = 1) = !dpos := by
    have := ε_eq_one_iff x
    by_cases h : 0 < det (deriv (D.γc (underPass x).comp) (underPass x).t)
      (deriv (D.γc (overPass x).comp) (overPass x).t)
    · have h2 : ¬ ε x = 1 := fun h3 => absurd (this.1 h3) (not_lt.2 h.le)
      simp [dpos, h, h2]
    · have h2 : ε x = 1 := this.2 (lt_of_le_of_ne (not_lt.1 h) hd)
      simp [dpos, h, h2]
  have he' : decide (ε x ≠ 1) = dpos := by
    rw [decide_not, he, Bool.not_not]
  clear_value dpos
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hk k with rfl | rfl | rfl | rfl
  · rw [zero_add, leg_zero, leg_one, he]
    have := hst false (!dpos)
    cases dpos <;> simpa using this
  · rw [show (1 : ZMod 4) + 1 = 2 by decide, leg_one, leg_two, he]
    have := hst true (!dpos)
    cases dpos <;> simpa using this.symm
  · rw [show (2 : ZMod 4) + 1 = 3 by decide, leg_two, leg_three, he']
    have := hst true dpos
    cases dpos <;> simpa using this
  · rw [show (3 : ZMod 4) + 1 = 0 by decide, leg_three, leg_zero, he']
    have := hst false dpos
    cases dpos <;> simpa using this.symm

/-- **The code of a plane diagram is planar**: every real cycle is the boundary of a corner
potential, the winding number of the cycle around the corner. -/
theorem planar_code (D : PlaneDiagram) : D.code.Planar := by
  intro f hf
  have hES : ∀ (p : Pass D) (b : Bool), ∃ V, ∀ t ∈ Ioo p.t p.e, ∀ w : ℂ,
      0 < sg b * det (deriv (D.γc p.comp) t) w → D.SideVal f p.comp t w V :=
    fun p b => edge_side f hf p (sg_cases b)
  choose EV hEV using hES
  have hjump : ∀ p, EV p true - EV p false = 2 * π * I * D.wt f p := fun p =>
    jump f p (by simpa [sg] using hEV p true) (by simpa [sg] using hEV p false)
  set L : Pass D × Bool → ℂ := fun g => val EV g.1 g.2 g.2
  set R : Pass D × Bool → ℂ := fun g => val EV g.1 g.2 (!g.2)
  have hLR : ∀ g, L g - R g = 2 * π * I * f (legOf g) := by
    rintro ⟨r, _ | _⟩
    · simp only [L, R, val, Bool.false_eq_true, if_false, Bool.not_false]
      have h1 := hjump ((succ D).symm r)
      have h2 := wt_succ f hf ((succ D).symm r)
      rw [Equiv.apply_symm_apply] at h2
      rw [h2]; push_cast; linear_combination -h1
    · simp only [L, R, val, if_true, Bool.not_true]
      exact hjump r
  have hedge : ∀ g, R (germα g) = L g := by
    rintro ⟨r, _ | _⟩
    · simp [L, R, val, germα]
    · simp [L, R, val, germα]
  let le : D.code.C × ZMod 4 ≃ Pass D × Bool := legEquiv D
  have hsec : ∀ (c : D.code.C) (k : ZMod 4), L (le (c, k)) = R (le (c, k + 1)) :=
    fun c k => sector_leg f hf EV hEV c k
  have hα : ∀ d : D.code.C × ZMod 4, le (D.code.α d) = germα (le d) :=
    fun d => (legEquiv D).apply_symm_apply _
  have hleg : ∀ d : D.code.C × ZMod 4, f (legOf (le d)) = f d :=
    fun d => congrArg f ((legEquiv D).symm_apply_apply d)
  have hsec' : ∀ d : D.code.C × ZMod 4, L (le (d.1, d.2 - 1)) = R (le d) := by
    intro d
    have := hsec d.1 (d.2 - 1)
    rw [sub_add_cancel] at this
    exact this
  refine ⟨fun d => (L (le d)).im / (2 * π), fun c k => ?_, fun c k => ?_⟩
  · show (L (le (c, k))).im / (2 * π) - (L (le (c, k - 1))).im / (2 * π) = _
    rw [hsec' (c, k), ← sub_div, ← Complex.sub_im, hLR, hleg (c, k)]
    simp
  · show (L (le (c, k))).im / (2 * π) =
      (L (le ((D.code.α (c, k)).1, (D.code.α (c, k)).2 - 1))).im / (2 * π)
    rw [hsec' (D.code.α (c, k)), hα, hedge]

end Khovanov.PlaneDiagram
