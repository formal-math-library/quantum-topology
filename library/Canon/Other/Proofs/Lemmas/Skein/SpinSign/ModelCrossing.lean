import Canon.Other.Proofs.Lemmas.Skein.SpinSign.ModelCut
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.RootLift
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The cut-out functions of the crossing and its A-smoothing

The crossing and the A-smoothing are cut out in the cube by functions that agree outside the inner
cube. The principal root of the derivative along the vertical framing jumps once for the crossing,
on the lower strand at the origin, and nowhere for the smoothing.
-/

noncomputable section

open Set Filter Function
open scoped Topology Real ContDiff

namespace Canon.Skein

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A smooth function of a real variable that is `1` up to `a` and `0` from `b` on. -/
private def cutoff (a b s : ℝ) : ℝ := Real.smoothTransition ((b - s) / (b - a))

private lemma cutoff_eq_one {a b s : ℝ} (hab : a < b) (hs : s ≤ a) : cutoff a b s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (sub_pos.2 hab)]; linarith)

private lemma cutoff_eq_zero {a b s : ℝ} (hab : a < b) (hs : b ≤ s) : cutoff a b s = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) (sub_pos.2 hab).le)

private lemma cutoff_nonneg (a b s : ℝ) : 0 ≤ cutoff a b s := Real.smoothTransition.nonneg _

private lemma cutoff_le_one (a b s : ℝ) : cutoff a b s ≤ 1 := Real.smoothTransition.le_one _

private lemma contDiff_cutoff (a b : ℝ) {n : ℕ∞} : ContDiff ℝ n (cutoff a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

@[fun_prop]
private lemma continuous_cutoff (a b : ℝ) : Continuous (cutoff a b) :=
  (contDiff_cutoff a b (n := 0)).continuous

/-- The function of the crossing: the product of those of the two strands, the bend of the upper
one being switched off away from the centre. -/
private def crossingFunction (p : R3) : ℂ :=
  ((p 0 : ℂ) - (p 2 : ℂ) * Complex.I) * ((p 1 : ℂ) +
    ((p 2 - bend (p 0 ^ 2) * cutoff (3 / 10) (3 / 5) (p 1 ^ 2 + p 2 ^ 2) : ℝ) : ℂ) * Complex.I)

/-- The function of the A-smoothing. -/
private def smoothingFunctionA (p : R3) : ℂ :=
  ((p 0 * p 1 + bend ((p 0 + p 1) ^ 2) * cutoff (3 / 5) (9 / 10) ((p 0 - p 1) ^ 2 + p 2 ^ 2) +
    p 2 ^ 2 : ℝ) : ℂ) + ((p 2 * (p 0 - p 1) : ℝ) : ℂ) * Complex.I

private lemma contDiff_coord (i : Fin 3) {n : ℕ∞} : ContDiff ℝ n fun p : R3 => p i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_crossingFunction : ContDiff ℝ 1 crossingFunction := by
  have h : ∀ i, ContDiff ℝ 1 fun p : R3 => p i := fun i => contDiff_coord i (n := 1)
  have hb : ContDiff ℝ 1 bend := contDiff_bend.of_le (by simp)
  exact ((Complex.ofRealCLM.contDiff.comp (h 0)).sub
    ((Complex.ofRealCLM.contDiff.comp (h 2)).mul contDiff_const)).mul
    ((Complex.ofRealCLM.contDiff.comp (h 1)).add ((Complex.ofRealCLM.contDiff.comp
      ((h 2).sub ((hb.comp ((h 0).pow 2)).mul
        ((contDiff_cutoff (3 / 10) (3 / 5) (n := 1)).comp
          (((h 1).pow 2).add ((h 2).pow 2)))))).mul contDiff_const))

private lemma contDiff_smoothingFunctionA : ContDiff ℝ 1 smoothingFunctionA := by
  have h : ∀ i, ContDiff ℝ 1 fun p : R3 => p i := fun i => contDiff_coord i (n := 1)
  have hb : ContDiff ℝ 1 bend := contDiff_bend.of_le (by simp)
  exact (Complex.ofRealCLM.contDiff.comp ((((h 0).mul (h 1)).add
    ((hb.comp (((h 0).add (h 1)).pow 2)).mul ((contDiff_cutoff (3 / 5) (9 / 10) (n := 1)).comp
      ((((h 0).sub (h 1)).pow 2).add ((h 2).pow 2))))).add ((h 2).pow 2))).add
    ((Complex.ofRealCLM.contDiff.comp ((h 2).mul ((h 0).sub (h 1)))).mul contDiff_const)

/-- The principal square root of the direction of the derivative along the vertical. -/
private def verticalRoot (f : R3 → ℂ) (p : R3) : Circle := halfTurn (fderiv ℝ f p vertical)

private lemma continuousAt_verticalRoot {f : R3 → ℂ} (hf : ContDiff ℝ 1 f) {p : R3}
    (h : fderiv ℝ f p vertical ∈ Complex.slitPlane) : ContinuousAt (verticalRoot f) p :=
  (continuousAt_halfTurn h).comp
    (f := fun q => fderiv ℝ f q vertical)
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousAt)

private lemma verticalRoot_eq_of_eventuallyEq {f g : R3 → ℂ} {p : R3} (h : f =ᶠ[𝓝 p] g) :
    verticalRoot f p = verticalRoot g p := by
  rw [verticalRoot, verticalRoot, h.fderiv_eq]

/-! ### Derivatives along lines -/

private lemma hasDerivAt_ofReal_mul {k : ℝ → ℂ} (hk : Continuous k) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * k t) (k 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hk.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  simp [slope, this]

private lemma fderiv_apply_eq_of_line {f : R3 → ℂ} (hf : ContDiff ℝ 1 f) {p v : R3} {k : ℝ → ℂ}
    (hk : Continuous k) (h : (fun t : ℝ => f (p + t • v)) =ᶠ[𝓝 0] fun t => (t : ℂ) * k t) :
    fderiv ℝ f p v = k 0 :=
  (((hf.differentiable one_ne_zero).differentiableAt (x := p)).hasFDerivAt.hasLineDerivAt v).unique
    ((hasDerivAt_ofReal_mul hk).congr_of_eventuallyEq h)

private lemma surjective_of_apply_eq {L : R3 →L[ℝ] ℂ} {v w : R3} {a b : ℂ} (hv : L v = a)
    (hw : L w = b)
    (h : a.re * b.im - a.im * b.re ≠ 0) : Surjective L := fun c => by
  refine ⟨((c.re * b.im - c.im * b.re) / (a.re * b.im - a.im * b.re)) • v +
    ((a.re * c.im - a.im * c.re) / (a.re * b.im - a.im * b.re)) • w, ?_⟩
  simp only [map_add, map_smul, hv, hw]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;> ring

/-! ### The crossing -/

private lemma crossingFunction_eq_zero_iff (p : R3) :
    crossingFunction p = 0 ↔ p ∈ crossingModel := by
  have hχ : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 →
      cutoff (3 / 10) (3 / 5) (0 + (bend (p 0 ^ 2) * c) ^ 2) = 1 := fun h0 h1 =>
    cutoff_eq_one (by norm_num) (by
      nlinarith [mul_le_of_le_one_right (bend_nonneg (p 0 ^ 2)) h1, bend_le (p 0 ^ 2),
        mul_nonneg (bend_nonneg (p 0 ^ 2)) h0])
  simp only [crossingFunction, mul_eq_zero, Complex.ext_iff, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add, zero_sub, neg_eq_zero]
  constructor
  · rintro (⟨h0, h2⟩ | ⟨h1, h2⟩)
    · exact .inr ⟨h0, h2⟩
    · refine .inl ⟨h1, ?_⟩
      rw [sub_eq_zero, h1] at h2
      have := hχ (cutoff_nonneg (3 / 10) (3 / 5) (0 ^ 2 + p 2 ^ 2)) (cutoff_le_one _ _ _)
      rw [← h2] at this
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, this, mul_one] at h2
      exact h2
  · rintro (⟨h1, h2⟩ | ⟨h0, h2⟩)
    · refine .inr ⟨h1, ?_⟩
      have := hχ zero_le_one le_rfl
      rw [mul_one, ← h2] at this
      rw [h1, show (0 : ℝ) ^ 2 = 0 by norm_num, this, h2]
      ring
    · exact .inl ⟨h0, h2⟩

/-- The derivatives at a point of the lower strand. -/
private lemma fderiv_crossingFunction_under {p : R3} (h0 : p 0 = 0) (h2 : p 2 = 0) :
    fderiv ℝ crossingFunction p (EuclideanSpace.single 0 1) =
        ⟨p 1, -(bend 0 * cutoff (3 / 10) (3 / 5) (p 1 ^ 2))⟩ ∧
      fderiv ℝ crossingFunction p vertical =
        ⟨-(bend 0 * cutoff (3 / 10) (3 / 5) (p 1 ^ 2)), -p 1⟩ := by
  constructor
  · rw [fderiv_apply_eq_of_line contDiff_crossingFunction (k := fun t => (p 1 : ℂ) +
      ((-(bend (t ^ 2) * cutoff (3 / 10) (3 / 5) (p 1 ^ 2)) : ℝ) : ℂ) * Complex.I)
      (by fun_prop) (Eventually.of_forall fun t => by simp [crossingFunction, h0, h2])]
    apply Complex.ext <;> simp
  · rw [fderiv_apply_eq_of_line contDiff_crossingFunction (k := fun t => -Complex.I *
      ((p 1 : ℂ) + ((t - bend 0 * cutoff (3 / 10) (3 / 5) (p 1 ^ 2 + t ^ 2) : ℝ) : ℂ) * Complex.I))
      (by fun_prop) (Eventually.of_forall fun t => by
        simp [crossingFunction, vertical, h0, h2]; ring)]
    apply Complex.ext <;> simp

/-- The derivatives at a point of the upper strand. -/
private lemma fderiv_crossingFunction_over {p : R3} (h1 : p 1 = 0) (h2 : p 2 = bend (p 0 ^ 2)) :
    fderiv ℝ crossingFunction p (EuclideanSpace.single 1 1) = ⟨p 0, -p 2⟩ ∧
      fderiv ℝ crossingFunction p vertical = ⟨p 2, p 0⟩ := by
  have hsmall : p 2 ^ 2 < 3 / 10 := by
    nlinarith [bend_nonneg (p 0 ^ 2), bend_le (p 0 ^ 2)]
  constructor
  · rw [fderiv_apply_eq_of_line contDiff_crossingFunction
      (k := fun _ => (p 0 : ℂ) - (p 2 : ℂ) * Complex.I) continuous_const ?_]
    · apply Complex.ext <;> simp
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 + p 2 ^ 2 < 3 / 10 :=
      (((continuous_pow 2).add continuous_const).tendsto' 0 _ (by simp)).eventually
        (eventually_lt_nhds hsmall)
    filter_upwards [hev] with t ht
    rw [h2] at ht
    simp [crossingFunction, h1, cutoff_eq_one (show (3 : ℝ) / 10 < 3 / 5 by norm_num) ht.le, h2]
    ring
  · rw [fderiv_apply_eq_of_line contDiff_crossingFunction
      (k := fun t => ((p 0 : ℂ) - ((p 2 + t : ℝ) : ℂ) * Complex.I) * Complex.I) (by fun_prop) ?_]
    · apply Complex.ext <;> simp
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (p 2 + t) ^ 2 < 3 / 10 :=
      (((continuous_const.add continuous_id).pow 2).tendsto' 0 _ (by simp)).eventually
        (eventually_lt_nhds hsmall)
    filter_upwards [hev] with t ht
    rw [h2] at ht
    simp [crossingFunction, vertical, h1,
      cutoff_eq_one (show (3 : ℝ) / 10 < 3 / 5 by norm_num) ht.le, h2]
    ring

/-- The root jumps on the lower strand at the origin. -/
private lemma not_tendsto_verticalRoot_crossingFunction (b : Circle) :
    ¬Tendsto (verticalRoot crossingFunction) (𝓝[crossingModel \ {0}] 0) (𝓝 b) := by
  intro hb
  let γ : ℝ → R3 := fun t => modelPoint 0 t 0
  let c : ℝ := bend 0 * cutoff (3 / 10) (3 / 5) 0
  have hc : 0 < c := mul_pos (bend_pos (by norm_num))
    (by rw [cutoff_eq_one (by norm_num) (by norm_num)]; exact one_pos)
  let d : ℝ → ℂ := fun t =>
    ((-(bend 0 * cutoff (3 / 10) (3 / 5) (t ^ 2)) : ℝ) : ℂ) - (t : ℂ) * Complex.I
  have hd : ∀ t, fderiv ℝ crossingFunction (γ t) vertical = d t := fun t => by
    rw [(fderiv_crossingFunction_under (p := γ t) (by simp [γ]) (by simp [γ])).2]
    apply Complex.ext <;> simp [γ, d]
  have hd0 : Tendsto d (𝓝 0) (𝓝 (-(c : ℂ))) :=
    (show Continuous d by fun_prop).tendsto' 0 _ (by simp [d, c])
  have hγ : Tendsto γ (𝓝[≠] 0) (𝓝[crossingModel \ {0}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((show Continuous γ by fun_prop).tendsto' 0 0
      (eq_modelPoint_iff (p := (0 : R3)).2 ⟨rfl, rfl, rfl⟩).symm).mono_left
        nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨.inr ⟨by simp [γ], by simp [γ]⟩, fun h => ht (by simpa [γ] using congrArg (· 1) h)⟩
  have key : ∀ {s : Set ℝ} {T : Set ℂ} {θ : ℝ}, s ⊆ {0}ᶜ → (𝓝[s] (0 : ℝ)).NeBot →
      (∀ t ∈ s, d t ∈ T) → Tendsto Complex.arg (𝓝[T] (-(c : ℂ))) (𝓝 θ) →
      b = Circle.exp (θ / 2) := fun {s T θ} hs hne hT harg => by
    have h1 : Tendsto (fun t => halfTurn (d t)) (𝓝[s] 0) (𝓝 b) := by
      simpa only [verticalRoot, Function.comp_def, hd] using
        (hb.comp hγ).mono_left (nhdsWithin_mono 0 hs)
    have h2 : Tendsto (fun t => halfTurn (d t)) (𝓝[s] 0) (𝓝 (Circle.exp (θ / 2))) :=
      (Circle.exp.continuous.tendsto _).comp ((harg.comp (tendsto_nhdsWithin_iff.2
        ⟨hd0.mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall hT⟩)).div_const 2)
    exact tendsto_nhds_unique h1 h2
  have hre : (-(c : ℂ)).re < 0 := by simpa using hc
  have him : (-(c : ℂ)).im = 0 := by simp
  have e₁ := key (s := Ioi 0) (fun t ht => ne_of_gt ht) inferInstance
    (fun t ht => show (d t).im < 0 by simpa [d] using ht)
    (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him)
  have e₂ := key (s := Iio 0) (fun t ht => ne_of_lt ht) inferInstance
    (fun t ht => show 0 ≤ (d t).im by simpa [d] using ht.le)
    (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him)
  have hπ := congrArg (fun u : Circle => (u : ℂ).im) (e₁.symm.trans e₂)
  simp [neg_div] at hπ
  linarith

/-- The function of the crossing, whose root jumps once. -/
private theorem isModelCut_crossing :
    IsModelCut crossingModel crossingFunction (verticalRoot crossingFunction) {0} where
  contDiff := contDiff_crossingFunction
  eq_zero_iff p _ := crossingFunction_eq_zero_iff p
  surjective p _ hS := by
    rcases hS with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · obtain ⟨e₁, e₂⟩ := fderiv_crossingFunction_over h1 h2
      refine surjective_of_apply_eq e₁ e₂ ?_
      rcases eq_or_ne (p 0) 0 with h | h
      · have : (0 : ℝ) < p 2 := by rw [h2, h]; exact bend_pos (by norm_num)
        nlinarith [sq_nonneg (p 0), mul_pos this this]
      · nlinarith [sq_nonneg (p 2), mul_self_pos.2 h]
    · obtain ⟨e₁, e₂⟩ := fderiv_crossingFunction_under h0 h2
      refine surjective_of_apply_eq e₁ e₂ ?_
      rcases eq_or_ne (p 1) 0 with h | h
      · have : 0 < bend 0 * cutoff (3 / 10) (3 / 5) (p 1 ^ 2) := mul_pos (bend_pos (by norm_num))
          (by rw [h, cutoff_eq_one (by norm_num) (by norm_num)]; exact one_pos)
        nlinarith [sq_nonneg (p 1), mul_pos this this]
      · nlinarith [sq_nonneg (bend 0 * cutoff (3 / 10) (3 / 5) (p 1 ^ 2)), mul_self_pos.2 h]
  sq p _ _ := halfTurn_sq _
  subset := by
    simp only [Finset.coe_singleton, singleton_subset_iff]
    exact ⟨.inr ⟨rfl, rfl⟩, fun i => by norm_num⟩
  continuousWithinAt p _ hS hp := by
    refine (continuousAt_verticalRoot contDiff_crossingFunction ?_).continuousWithinAt
    rcases hS with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · rw [(fderiv_crossingFunction_over h1 h2).2, Complex.mem_slitPlane_iff]
      rcases eq_or_ne (p 0) 0 with h | h
      · exact .inl (show 0 < p 2 by rw [h2, h]; exact bend_pos (by norm_num))
      · exact .inr h
    · rw [(fderiv_crossingFunction_under h0 h2).2, Complex.mem_slitPlane_iff]
      exact .inr (neg_ne_zero.2 fun h1 => hp (Finset.mem_singleton.2 (by
        ext i; fin_cases i <;> simp [h0, h1, h2])))
  not_tendsto p hp b := Finset.mem_singleton.1 hp ▸ not_tendsto_verticalRoot_crossingFunction b

/-! ### The A-smoothing -/

/-- On the A-smoothing the switched bend is the bend. -/
private lemma sq_sub_lt_of_mem_smoothingModelA {p : R3} (h : p ∈ smoothingModelA)
    (hb : bend ((p 0 + p 1) ^ 2) ≠ 0) : (p 0 - p 1) ^ 2 + p 2 ^ 2 < 3 / 5 := by
  have h4 : (p 0 + p 1) ^ 2 < 1 / 4 := lt_of_not_ge fun h' => hb (bend_eq_zero h')
  rw [h.2]
  nlinarith [h.1, bend_le ((p 0 + p 1) ^ 2)]

private lemma smoothingFunctionA_eq_zero_iff (p : R3) :
    smoothingFunctionA p = 0 ↔ p ∈ smoothingModelA := by
  set β := bend ((p 0 + p 1) ^ 2) * cutoff (3 / 5) (9 / 10) ((p 0 - p 1) ^ 2 + p 2 ^ 2) with hβ
  simp only [smoothingFunctionA, ← hβ, Complex.ext_iff, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero, mul_one, sub_zero, add_zero,
    zero_add]
  constructor
  · rintro ⟨hre, him⟩
    have hβ0 : 0 ≤ β := mul_nonneg (bend_nonneg _) (cutoff_nonneg _ _ _)
    have h2 : p 2 = 0 := by
      rcases mul_eq_zero.1 him with h | h
      · exact h
      · have h' : p 1 = p 0 := (sub_eq_zero.1 h).symm
        exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by nlinarith [sq_nonneg (p 0)])
    refine ⟨?_, h2⟩
    rw [h2] at hre
    by_cases hb : bend ((p 0 + p 1) ^ 2) = 0
    · rw [hb]; rw [show β = 0 by rw [hβ, hb, zero_mul]] at hre; linarith
    · have h4 : (p 0 + p 1) ^ 2 < 1 / 4 := lt_of_not_ge fun h' => hb (bend_eq_zero h')
      have hβ1 : β ≤ 1 / 16 :=
        (mul_le_of_le_one_right (bend_nonneg _) (cutoff_le_one _ _ _)).trans (bend_le _)
      rw [cutoff_eq_one (by norm_num) (by rw [h2]; nlinarith), mul_one] at hβ
      linarith
  · intro h
    have hb : β = bend ((p 0 + p 1) ^ 2) := by
      by_cases hb : bend ((p 0 + p 1) ^ 2) = 0
      · rw [hβ, hb, zero_mul]
      · rw [hβ, cutoff_eq_one (by norm_num) (sq_sub_lt_of_mem_smoothingModelA h hb).le, mul_one]
    rw [h.2, hb, h.1]
    exact ⟨by ring, by ring⟩

/-- The derivatives at a point of the A-smoothing. -/
private lemma fderiv_smoothingFunctionA {p : R3} (h : p ∈ smoothingModelA) :
    fderiv ℝ smoothingFunctionA p (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1) =
        ⟨p 1 - p 0, 0⟩ ∧
      fderiv ℝ smoothingFunctionA p vertical = ⟨0, p 0 - p 1⟩ := by
  have hconst : ∀ w : ℝ → ℝ, Continuous w → w 0 = (p 0 - p 1) ^ 2 + p 2 ^ 2 →
      ∀ᶠ t in 𝓝 (0 : ℝ), bend ((p 0 + p 1) ^ 2) * cutoff (3 / 5) (9 / 10) (w t) =
        bend ((p 0 + p 1) ^ 2) := fun w hw hw0 => by
    by_cases hb : bend ((p 0 + p 1) ^ 2) = 0
    · exact Eventually.of_forall fun t => by rw [hb, zero_mul]
    · filter_upwards [(hw.tendsto' 0 _ hw0).eventually
        (eventually_lt_nhds (sq_sub_lt_of_mem_smoothingModelA h hb))] with t ht
      rw [cutoff_eq_one (by norm_num) ht.le, mul_one]
  constructor
  · rw [fderiv_apply_eq_of_line contDiff_smoothingFunctionA
      (k := fun t => ((p 1 - p 0 - t : ℝ) : ℂ)) (by fun_prop) ?_]
    · apply Complex.ext <;> simp
    filter_upwards [hconst (fun t => (p 0 + t - (p 1 - t)) ^ 2 + p 2 ^ 2) (by fun_prop) (by simp)]
      with t ht
    apply Complex.ext <;>
      simp [smoothingFunctionA, h.2, ← sub_eq_add_neg]
        at ht ⊢
    rw [ht]
    linear_combination h.1
  · rw [fderiv_apply_eq_of_line contDiff_smoothingFunctionA
      (k := fun t => (t : ℂ) + ((p 0 - p 1 : ℝ) : ℂ) * Complex.I) (by fun_prop) ?_]
    · apply Complex.ext <;> simp
    filter_upwards [hconst (fun t => (p 0 - p 1) ^ 2 + t ^ 2) (by fun_prop) (by simp [h.2])]
      with t ht
    apply Complex.ext <;> simp [smoothingFunctionA, vertical, h.2, sq] at ht ⊢
    rw [ht, ← sq]
    linear_combination h.1

private lemma ne_of_mem_smoothingModelA {p : R3} (h : p ∈ smoothingModelA) :
    p 0 ≠ p 1 := fun e => by
  have := h.1
  rw [e] at this
  rcases lt_or_ge ((p 1 + p 1) ^ 2) (1 / 4) with h' | h'
  · nlinarith [bend_pos h', sq_nonneg (p 1)]
  · nlinarith [bend_eq_zero h']

/-- The function of the A-smoothing, whose root does not jump. -/
private theorem isModelCut_smoothingA :
    IsModelCut smoothingModelA smoothingFunctionA (verticalRoot smoothingFunctionA) ∅ where
  contDiff := contDiff_smoothingFunctionA
  eq_zero_iff p _ := smoothingFunctionA_eq_zero_iff p
  surjective p _ h := by
    obtain ⟨e₁, e₂⟩ := fderiv_smoothingFunctionA h
    refine surjective_of_apply_eq e₁ e₂ ?_
    have := sub_ne_zero.2 (ne_of_mem_smoothingModelA h)
    nlinarith [mul_self_pos.2 this]
  sq p _ _ := halfTurn_sq _
  subset := by simp
  continuousWithinAt p _ h _ := by
    refine (continuousAt_verticalRoot contDiff_smoothingFunctionA ?_).continuousWithinAt
    rw [(fderiv_smoothingFunctionA h).2, Complex.mem_slitPlane_iff]
    exact .inr (sub_ne_zero.2 (ne_of_mem_smoothingModelA h))
  not_tendsto p hp := absurd hp (Finset.notMem_empty p)

/-! ### Outside a smaller cube -/

private lemma crossingFunction_eq_smoothingFunctionA {p : R3} (h : p ∉ innerCube) :
    crossingFunction p = smoothingFunctionA p := by
  have hf : bend (p 0 ^ 2) * cutoff (3 / 10) (3 / 5) (p 1 ^ 2 + p 2 ^ 2) = 0 := by
    by_contra hne
    obtain ⟨hb, hc⟩ := mul_ne_zero_iff.1 hne
    have h4 : p 0 ^ 2 < 1 / 4 := lt_of_not_ge fun h' => hb (bend_eq_zero h')
    have h6 : p 1 ^ 2 + p 2 ^ 2 < 3 / 5 :=
      lt_of_not_ge fun h' => hc (cutoff_eq_zero (by norm_num) h')
    exact h fun i => abs_le_of_sq_le_sq (by fin_cases i <;> simp <;> nlinarith) (by norm_num)
  have hg : bend ((p 0 + p 1) ^ 2) * cutoff (3 / 5) (9 / 10) ((p 0 - p 1) ^ 2 + p 2 ^ 2) = 0 := by
    by_contra hne
    obtain ⟨hb, hc⟩ := mul_ne_zero_iff.1 hne
    have h4 : (p 0 + p 1) ^ 2 < 1 / 4 := lt_of_not_ge fun h' => hb (bend_eq_zero h')
    have h6 : (p 0 - p 1) ^ 2 + p 2 ^ 2 < 9 / 10 :=
      lt_of_not_ge fun h' => hc (cutoff_eq_zero (by norm_num) h')
    have h45 : (p 0 - p 1) ^ 2 < (96 / 100) ^ 2 := by nlinarith [sq_nonneg (p 2)]
    have a₁ := abs_lt.1 (abs_lt_of_sq_lt_sq (show (p 0 + p 1) ^ 2 < (1 / 2) ^ 2 by linarith)
      (by norm_num))
    have a₂ := abs_lt.1 (abs_lt_of_sq_lt_sq h45 (by norm_num))
    refine h fun i => ?_
    fin_cases i
    · exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    · exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    · exact abs_le_of_sq_le_sq (by simp; nlinarith) (by norm_num)
  rw [crossingFunction, smoothingFunctionA, hf, hg]
  apply Complex.ext <;> simp [sq]
  ring

/-- Functions that cut out the crossing and the A-smoothing and agree outside the inner cube, with
roots along the vertical framing that agree there, of which only the first jumps, once. -/
theorem exists_modelCut_crossing_smoothingA :
    ∃ (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (q r : EuclideanSpace ℝ (Fin 3) → Circle),
      IsModelCut crossingModel f q {0} ∧
      IsModelCut smoothingModelA g r ∅ ∧ EqOn f g (modelBox \ innerCube) ∧
      EqOn q r ((crossingModel ∩ modelBox) \ innerCube) := by
  refine ⟨_, _, _, _, isModelCut_crossing, isModelCut_smoothingA,
    fun p hp => crossingFunction_eq_smoothingFunctionA hp.2, fun p hp => ?_⟩
  have hclosed : IsClosed (innerCube : Set R3) := by
    simp only [innerCube, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  refine verticalRoot_eq_of_eventuallyEq ?_
  filter_upwards [hclosed.isOpen_compl.mem_nhds hp.2] with q hq using
    crossingFunction_eq_smoothingFunctionA hq

end Canon.Skein
