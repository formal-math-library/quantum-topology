import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.CrossingLinking
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Difference
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The loop over a crossing links the shifted link

The loop over the middle of the upper strand of a crossing, shrunk towards the shifted lower
strand, sees only that strand, so its linking numbers with the shifted components, counted with
their signs, add up to the sign of the lower strand.
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace Real

namespace Canon.Skein.WritheForm

open FrameParity

lemma bend_antitone : Antitone bend := fun a b hab =>
  div_le_div_of_nonneg_right (Real.smoothTransition.monotone (by linarith)) (by norm_num)

/-- Over the cube the crossing lies between the floor and height one sixteenth. -/
lemma crossingModel_height {q : E3} (hq : q ∈ crossingModel) : 0 ≤ q 2 ∧ q 2 ≤ 1 / 16 := by
  rcases hq with ⟨-, h⟩ | ⟨-, h⟩
  · exact h ▸ ⟨bend_nonneg _, bend_le _⟩
  · rw [h]; norm_num

lemma abs_spanLoop_zero_le (s : ℝ) : |spanLoop s 0| ≤ 3 / 4 := by
  simp only [spanLoop, modelPoint_zero, abs_mul, abs_neg]
  rw [abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

lemma spanLoop_one (s : ℝ) : spanLoop s 1 = 0 := rfl

lemma spanLoop_two_mem (s : ℝ) : spanLoop s 2 ∈ Icc 0 (bend (spanLoop s 0 ^ 2)) := by
  simp only [spanLoop, modelPoint_zero, modelPoint_two, neg_mul, neg_sq]
  exact ⟨mul_nonneg (bend_nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (bend_nonneg _) (Real.smoothTransition.le_one _)⟩

lemma spanLoop_mem_slab (s : ℝ) : spanLoop s ∈ slab (3 / 4) (1 / 2) := by
  have h := spanLoop_two_mem s
  have h' := bend_le (spanLoop s 0 ^ 2)
  exact ⟨abs_spanLoop_zero_le s, by rw [spanLoop_one]; norm_num,
    abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩⟩

lemma spanLoop_two_of_zero {s : ℝ} (h : spanLoop s 0 = 0) :
    spanLoop s 2 = 1 / 16 ∨ spanLoop s 2 = 0 := by
  simp [spanLoop] at h
  simp only [spanLoop, modelPoint_two, h, mul_zero, zero_pow two_ne_zero, bend_zero]
  have hs := Real.sin_sq_add_cos_sq (2 * π * s)
  rw [h] at hs
  rcases sq_eq_one_iff.1 (by linarith : Real.sin (2 * π * s) ^ 2 = 1) with e | e
  · left; rw [e, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
  · right; rw [e, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]

/-- The loop over the crossing shrunk by `τ` towards the shifted lower strand. -/
def shrunkSpan (ε τ s : ℝ) : E3 := ε • vertical + τ • (spanLoop s - ε • vertical)

lemma shrunkSpan_apply (ε τ s : ℝ) :
    shrunkSpan ε τ s 0 = τ * spanLoop s 0 ∧ shrunkSpan ε τ s 1 = 0 ∧
      shrunkSpan ε τ s 2 = (1 - τ) * ε + τ * spanLoop s 2 := by
  simp [shrunkSpan, vertical, spanLoop_one]
  ring

lemma shrunkSpan_mem_slab {ε τ : ℝ} (hε : |ε| ≤ 1 / 2) (hτ : τ ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    shrunkSpan ε τ s ∈ slab (3 / 4) (1 / 2) :=
  segment_mem_slab (q := ε • vertical) (c := spanLoop s)
    ⟨by simp [vertical]; norm_num, by simp [vertical]; norm_num, by simpa [vertical] using hε⟩
    (spanLoop_mem_slab s) hτ

lemma lineLoop_eq {ε u : ℝ} (hu : 0 ≤ Real.cos (2 * π * u)) :
    lineLoop ε u = modelPoint 0 (Real.sin (2 * π * u)) ε := by
  rw [lineLoop, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

lemma eq_of_sin_eq {a b : ℝ} (ha : 0 ≤ Real.cos (2 * π * a)) (hb : 0 ≤ Real.cos (2 * π * b))
    (h : Real.sin (2 * π * a) = Real.sin (2 * π * b)) : ∃ n : ℤ, b = a + n := by
  have hc : Real.cos (2 * π * b) = Real.cos (2 * π * a) := by
    have ha' := Real.sin_sq_add_cos_sq (2 * π * a)
    have hb' := Real.sin_sq_add_cos_sq (2 * π * b)
    rw [h] at ha'
    exact (sq_eq_sq₀ hb ha).1 (by linarith)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc h.symm)
  exact ⟨k, by apply mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity); linarith⟩

variable {φ : E3 → E3} {χ : E3 → ℝ} {ε : ℝ} {K : Set (TangentBundle (𝓡 3) E3)}
  {L : FramedLink (𝓡 3) E3} {σ : Fin L.numComponents → ℤˣ}

lemma det_fderiv_pos (hφ : IsPositiveEmbedding (standardOrientation 3) φ) (p : E3) :
    0 < (Matrix.of fun i j => fderiv ℝ φ p (EuclideanSpace.single j 1) i).det := by
  obtain ⟨-, -, h, hpos⟩ := hφ
  have h1 := (Closure.isPositiveFrame_std (φ p)
    (fun j => differential (𝓡 3) (𝓡 3) φ p (EuclideanSpace.single j (1 : ℝ))) h).1 (hpos p)
  simpa only [Closure.differential_eq_fderiv] using h1

variable (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
  (hL : AgreesWith φ K crossingModel L)
  (hg : IsGoodShift φ χ (S := crossingModel) L ε)
  (hχ1 : ∀ q ∈ slab (9 / 10) (6 / 10), χ (φ q) = 1)

include hg in
lemma modifiedPush_ne_shrunkSpan {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (s : ℝ)
    (j : Fin L.numComponents) (t : ℝ) :
    φ (shrunkSpan ε τ s) ≠ modifiedPush φ χ ε (L.band j t) := by
  intro e
  have hε := hg.pos
  have hε' := hg.lt
  have hmem := shrunkSpan_mem_slab (ε := ε) (τ := τ)
    (abs_le.2 ⟨by linarith, by linarith⟩) ⟨hτ.1.le, hτ.2⟩ s
  obtain ⟨p, -, hp, -, hqp⟩ :=
    hg.chart j t _ (slab_mono (by norm_num) le_rfl hmem) e.symm
  obtain ⟨h0, h1, h2⟩ := shrunkSpan_apply ε τ s
  rw [hqp] at h0 h1 h2
  simp [vertical] at h0 h1 h2
  obtain ⟨hz0, hz1⟩ := spanLoop_two_mem s
  rcases hp with ⟨-, hp2⟩ | ⟨hp0, hp2⟩
  · have hb : bend (spanLoop s 0 ^ 2) ≤ bend (p 0 ^ 2) := bend_antitone (by
      rw [h0, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hτ.1, hτ.2]))
    rw [hp2] at h2
    nlinarith [hτ.1, hτ.2, bend_nonneg (spanLoop s 0 ^ 2)]
  · rw [hp0, eq_comm, mul_eq_zero, or_iff_right hτ.1.ne'] at h0
    rw [hp2] at h2
    rcases spanLoop_two_of_zero h0 with e' | e' <;> rw [e'] at h2 <;> nlinarith [hτ.1]

lemma lineLoop_ne_shrunkSpan (hε : 0 < ε) (hε' : ε < 1 / 16) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (s u : ℝ) : shrunkSpan ε τ s ≠ lineLoop ε u := by
  intro e
  obtain ⟨h0, h1, h2⟩ := shrunkSpan_apply ε τ s
  rw [e] at h0 h1 h2
  simp [lineLoop] at h0 h1 h2
  rcases h0 with h0 | h0
  · exact hτ.1.ne' h0
  rcases spanLoop_two_of_zero h0 with e' | e' <;>
    rcases sq_eq_one_iff.1 (show Real.cos (2 * π * u) ^ 2 = 1 by
      have := Real.sin_sq_add_cos_sq (2 * π * u)
      rw [h1] at this
      linarith) with hc | hc <;>
    norm_num [e', hc, Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos]
      at h2 <;> nlinarith [hτ.1, hτ.2]

include hφ in
lemma contDiff_shrunk_family :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => φ (shrunkSpan ε p.1 p.2) :=
  (contDiff_of_isPositiveEmbedding hφ).comp (contDiff_const.add
    (contDiff_fst.smul ((contDiff_spanLoop.comp contDiff_snd).sub contDiff_const)))

include hφ in
/-- Linking with the shrunk loop does not depend on the factor. -/
lemma gaussLinkingIntegral_shrunkSpan {η : ℝ → E3} (hη : ContDiff ℝ 1 η) (hηp : Periodic η 1)
    (hne : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ s t, φ (shrunkSpan ε τ s) ≠ η t) {τ : ℝ}
    (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    gaussLinkingIntegral (fun s => φ (shrunkSpan ε τ s)) η =
      gaussLinkingIntegral (fun s => φ (spanLoop s)) η := by
  have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Ioc (a := (0 : ℝ)) (b := 1))
  have hF := contDiff_shrunk_family (ε := ε) hφ
  have key := gaussLinkingIntegral_eq_of_homotopy (X := Ioc (0 : ℝ) 1)
    (Γ := fun w s => φ (shrunkSpan ε w s)) (Δ := fun _ => η)
    (hF.continuous.comp (f := fun p : Ioc (0 : ℝ) 1 × ℝ => ((p.1 : ℝ), p.2)) (by fun_prop))
    ((contDiff_deriv_snd (f := fun w s => φ (shrunkSpan ε w s)) hF).continuous.comp
      (f := fun p : Ioc (0 : ℝ) 1 × ℝ => ((p.1 : ℝ), p.2)) (by fun_prop))
    (hη.continuous.comp continuous_snd) ((hη.continuous_deriv le_rfl).comp continuous_snd)
    (fun w => ⟨(hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp), hη,
      fun s => by simp only [shrunkSpan, periodic_spanLoop s], hηp, hne w w.2⟩)
    ⟨τ, hτ⟩ ⟨1, one_pos, le_rfl⟩
  simpa [shrunkSpan] using key

include hφ hL hg hχ1 in
/-- The loop over the crossing links the shifted components, counted with their signs, as often as
the sign of the lower strand. -/
theorem sum_linkingNumber_spanLoop (e : ℤˣ)
    (he : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < ((e : ℤ) : ℝ) *
      ⟪deriv (fun y => φ (modelPoint 0 y 0)) x, velocityField L σ (φ (modelPoint 0 x 0))⟫)
    (hD : ∀ j, AreDisjointLoops (fun s => φ (spanLoop s))
      fun t => modifiedPush φ χ ε (L.band j t)) :
    ∑ j, (σ j : ℤ) * linkingNumber (hD j) = e := by
  have hε := hg.pos
  have hε' := hg.lt
  have hF := contDiff_shrunk_family (ε := ε) hφ
  have hsm := contDiff_of_isPositiveEmbedding hφ
  set r := min (1 / 10) (bend (1 / 100))
  have hr : 0 < r := lt_min (by norm_num) (bend_pos (by norm_num))
  have hr1 : r ≤ 1 / 10 := min_le_left _ _
  set B : Set E3 := {q | |q 0| < r ∧ |q 1| < r ∧ |q 2 - ε| < r}
  have hB : IsOpen (φ '' B) := by
    have h0 : Continuous fun q : E3 => |q 0| := by fun_prop
    have h1 : Continuous fun q : E3 => |q 1| := by fun_prop
    have h2 : Continuous fun q : E3 => |q 2 - ε| := by fun_prop
    exact hφ.1.isOpenMap B ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hB (φ (ε • vertical))
    ⟨ε • vertical, by simp [B, vertical, hr], rfl⟩
  obtain ⟨τ, hτ, hnear⟩ : ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ s,
      ‖φ (shrunkSpan ε τ s) - φ (ε • vertical)‖ ≤ ρ / 2 ∧
        ‖deriv (fun u => φ (shrunkSpan ε τ u)) s‖ ≤ ρ / 12 := by
    have hd := (contDiff_deriv_snd (f := fun w s => φ (shrunkSpan ε w s)) hF).continuous
    have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
        ‖φ (shrunkSpan ε τ s) - φ (ε • vertical)‖ < ρ / 2 ∧
          ‖deriv (fun u => φ (shrunkSpan ε τ u)) s‖ < ρ / 12 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
      refine (((hF.continuous.sub continuous_const).norm.continuousAt (x := (0, s))).eventually_lt
        continuousAt_const ?_).and ((hd.norm.continuousAt (x := (0, s))).eventually_lt
        continuousAt_const ?_)
      · simp [shrunkSpan, hρ]
      · show ‖deriv (fun u => φ (shrunkSpan ε 0 u)) s‖ < _
        simp [shrunkSpan, hρ]
    obtain ⟨τ, hτ1, hτ2⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      (Ioc_mem_nhdsGT one_pos)).exists
    refine ⟨τ, hτ2, fun s => ?_⟩
    have hp : Periodic (fun u => φ (shrunkSpan ε τ u)) 1 := fun u => by
      simp only [shrunkSpan, periodic_spanLoop u]
    have e1 : ∀ n : ℤ, φ (shrunkSpan ε τ (s + n)) = φ (shrunkSpan ε τ s) ∧
        deriv (fun u => φ (shrunkSpan ε τ u)) (s + n) =
          deriv (fun u => φ (shrunkSpan ε τ u)) s := fun n =>
      ⟨by simpa using hp.int_mul n s,
        by simpa using (GaussIntegral.periodic_deriv hp).int_mul n s⟩
    obtain ⟨e2, e3⟩ := e1 (-⌊s⌋)
    obtain ⟨b1, b2⟩ := hτ1 (s + ((-⌊s⌋ : ℤ) : ℝ)) ⟨by
      push_cast; linarith [Int.floor_le s], by push_cast; linarith [Int.lt_floor_add_one s]⟩
    rw [e2] at b1
    rw [e3] at b2
    exact ⟨b1.le, b2.le⟩
  set δ := fun s => φ (shrunkSpan ε τ s)
  have hline : ContDiff ℝ 1 fun u => φ (lineLoop ε u) :=
    ((hsm.comp (contDiff_lineLoop ε))).of_le (by simp)
  have hlinep : Periodic (fun u => φ (lineLoop ε u)) 1 := (periodic_lineLoop ε).comp φ
  have hδc : ContDiff ℝ 1 δ := (hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hδp : Periodic δ 1 := fun s => by simp only [δ, shrunkSpan, periodic_spanLoop s]
  have hα : ∀ j, AreDisjointLoops δ fun t => modifiedPush φ χ ε (L.band j t) := fun j =>
    ⟨hδc, (hD j).contDiff_right, hδp, (hD j).periodic_right,
      fun s t => modifiedPush_ne_shrunkSpan hg hτ s j t⟩
  have hβ : AreDisjointLoops δ fun u => φ (lineLoop ε u) :=
    ⟨hδc, hline, hδp, hlinep, fun s u h =>
      lineLoop_ne_shrunkSpan hε (by linarith) hτ s u (hφ.1.injective h)⟩
  let S : Set Circle := {z | 1 / 2 < ‖(z : ℂ) - 1‖}
  have hS : IsOpen S := isOpen_lt continuous_const
    ((continuous_subtype_val.sub continuous_const).norm)
  have hSne : S.Nonempty := ⟨Circle.exp π, by
    simp [S, Circle.coe_exp, Complex.exp_pi_mul_I]; norm_num⟩
  have hin : ∀ x, gaussCircle δ x ∈ S → x ∈ φ '' B := fun x hx => by
    refine hball (Metric.mem_ball.2 (lt_of_not_ge fun hle => ?_))
    rw [dist_eq_norm] at hle
    have := norm_gaussPhase_sub_one_le hδc hδp (x := x) (half_pos hρ) (fun s => (hnear s).1)
      (fun s => (hnear s).2) (by linarith)
    rw [show 3 * (ρ / 12) / (ρ / 2) = 1 / 2 by field_simp; norm_num] at this
    exact (not_lt.2 this) hx
  -- the shifted points near the centre lie on the shifted lower strand
  have hunder : ∀ j t, modifiedPush φ χ ε (L.band j t) ∈ φ '' B →
      ∃ y, |y| < r ∧ L.band j t = tangentMap (𝓡 3) (𝓡 3) φ ⟨modelPoint 0 y 0, vertical⟩ ∧
        modifiedPush φ χ ε (L.band j t) = φ (modelPoint 0 y ε) := by
    rintro j t ⟨q, ⟨h0, h1, h2⟩, hq⟩
    obtain ⟨a0, b0⟩ := abs_lt.1 h2
    obtain ⟨p, -, hp, hband, rfl⟩ := hg.chart j t q
      ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩ hq.symm
    simp [vertical] at h0 h1 h2
    rcases hp with ⟨-, hp2⟩ | ⟨hp0, hp2⟩
    · have hb : r ≤ p 2 := hp2 ▸ (min_le_right _ _).trans (bend_antitone (by
        nlinarith [sq_abs (p 0), abs_nonneg (p 0)]))
      linarith [le_abs_self (p 2)]
    · have hpe : p = modelPoint 0 (p 1) 0 := eq_modelPoint_iff.2 ⟨hp0, rfl, hp2⟩
      refine ⟨p 1, h1, hpe ▸ hband, ?_⟩
      rw [← hq]
      refine congrArg φ (eq_modelPoint_iff.2 ⟨?_, ?_, ?_⟩) <;> simp [vertical, hp0, hp2]
  have hlineB : ∀ u, φ (lineLoop ε u) ∈ φ '' B →
      0 ≤ Real.cos (2 * π * u) ∧ |Real.sin (2 * π * u)| < r := by
    rintro u ⟨q, ⟨-, h1, h2⟩, hq⟩
    rw [hφ.1.injective hq] at h1 h2
    simp [lineLoop] at h1 h2
    refine ⟨?_, h1⟩
    by_contra hlt
    have hc : Real.cos (2 * π * u) ≤ -(1 / 2) := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * π * u), sq_abs (Real.sin (2 * π * u)),
        abs_nonneg (Real.sin (2 * π * u))]
    rw [Real.smoothTransition.one_of_one_le (by linarith)] at h2
    norm_num at h2
    linarith
  have hpushline : ∀ y, |y| < 1 → ∀ j t, L.curve j t = φ (modelPoint 0 y 0) →
      L.band j t = tangentMap (𝓡 3) (𝓡 3) φ ⟨modelPoint 0 y 0, vertical⟩ := fun y hy j t hjt =>
    (eq_tangentMap_of_mem_support hφ.1 hL (mem_iUnion.2 ⟨j, t, rfl⟩)
      (modelPoint_mem_modelBox.2 ⟨by norm_num, hy, by norm_num⟩) hjt).2
  have key := sum_linkingNumber_eq_of_match (δ := δ) (σ := σ) (σ' := fun _ : Unit => e)
    (β := fun _ u => φ (lineLoop ε u)) hα (fun _ => hβ)
    (key := fun j t => modifiedPush φ χ ε (L.band j t)) (key' := fun _ u => φ (lineLoop ε u))
    (fun j => (hD j).periodic_right) (fun _ => hlinep) hS hSne ?_ ?_ ?_ ?_
  · have e1 : ∀ j, linkingNumber (hα j) = linkingNumber (hD j) := fun j =>
      linkingNumber_eq_of_eq_intCast _ (by
        rw [gaussLinkingIntegral_shrunkSpan hφ (hD j).contDiff_right (hD j).periodic_right
          (fun w hw s t => modifiedPush_ne_shrunkSpan hg hw s j t) hτ, ← linkingNumber_cast])
    have e2 : linkingNumber hβ = 1 := linkingNumber_eq_of_eq_intCast _ (by
      rw [gaussLinkingIntegral_shrunkSpan hφ hline hlinep (fun w hw s t h =>
          lineLoop_ne_shrunkSpan hε (by linarith) hw s t (hφ.1.injective h)) hτ,
        gaussLinkingIntegral_comp_embedding (areDisjointLoops_spanLoop hε (by linarith)) hsm
          hφ.1.injective (det_fderiv_pos hφ 0), gaussLinkingIntegral_spanLoop hε (by linarith)]
      norm_num)
    simpa [e1, e2] using key
  · intro i i' s t hs h
    obtain ⟨y, -, hb, hp⟩ := hunder i s (hin _ hs)
    obtain ⟨y', -, hb', hp'⟩ := hunder i' t (h ▸ hin _ hs)
    have hy : modelPoint 0 y ε = modelPoint 0 y' ε := hφ.1.injective (by rw [← hp, ← hp']; exact h)
    obtain rfl : y = y' := by simpa using congrArg (· 1) hy
    exact L.isFramedLinkBand.injective i i' s t (congrArg (·.proj) (hb.trans hb'.symm))
  · intro _ _ s t hs h
    obtain ⟨hc, -⟩ := hlineB s (hin _ hs)
    obtain ⟨hc', -⟩ := hlineB t (h ▸ hin _ hs)
    have hy := hφ.1.injective h
    rw [lineLoop_eq hc, lineLoop_eq hc'] at hy
    exact ⟨Subsingleton.elim _ _, eq_of_sin_eq hc hc' (by simpa using congrArg (· 1) hy)⟩
  · intro i t ht
    obtain ⟨y, hy, hb, hp⟩ := hunder i t (hin _ ht)
    have hct : φ (modelPoint 0 y 0) = L.curve i t := (congrArg (·.proj) hb).symm
    obtain ⟨v, d, hv0, hv, hev, -⟩ := tangent_of_eventually_chart hφ hct
    let g : ℝ → ℝ := fun x => v x 1
    have hg' : HasDerivAt g (d 1) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hv
    have hgy : g t = y := by simp [g, hv0]
    -- near the parameter the shifted component runs along the shifted lower strand
    have hev' : ∀ᶠ x in 𝓝 t, |g x| < r ∧
        L.band i x = tangentMap (𝓡 3) (𝓡 3) φ ⟨modelPoint 0 (g x) 0, vertical⟩ ∧
        modifiedPush φ χ ε (L.band i x) = φ (modelPoint 0 (g x) ε) := by
      have hmem : modifiedPush φ χ ε (L.band i t) ∈ φ '' B := hin _ ht
      filter_upwards [((hD i).contDiff_right.continuous.continuousAt).eventually_mem
        (hB.mem_nhds hmem), hev] with x hx hx'
      obtain ⟨y', hy', hb', hp'⟩ := hunder i x hx
      have : g x = y' := by
        rw [show g x = v x 1 from rfl,
          hφ.1.injective (hx'.trans (congrArg (·.proj) hb'))]
        rfl
      exact this ▸ ⟨hy', hb', hp'⟩
    let u : ℝ → ℝ := fun x => Real.arcsin (g x) / (2 * π)
    have hus : ∀ x, |g x| < r → φ (lineLoop ε (u x)) = φ (modelPoint 0 (g x) ε) := fun x hx => by
      have e : 2 * π * u x = Real.arcsin (g x) := by simp only [u]; field_simp
      obtain ⟨l1, l2⟩ := abs_lt.1 hx
      rw [lineLoop_eq (by rw [e]; exact Real.cos_arcsin_nonneg _), e,
        Real.sin_arcsin (by linarith) (by linarith)]
    obtain ⟨ly1, ly2⟩ := abs_lt.1 hy
    have hu : HasDerivAt u ((1 / √(1 - y ^ 2)) * d 1 / (2 * π)) t := by
      have h := (Real.hasDerivAt_arcsin (x := g t) (by rw [hgy]; linarith)
        (by rw [hgy]; linarith)).comp t hg'
      rw [hgy] at h
      exact h.div_const _
    refine ⟨(), u, ?_, hu.differentiableAt, hev'.mono fun x hx => hx.2.2.trans (hus x hx.1).symm,
      ?_⟩
    · exact (hus t (hgy.symm ▸ hy)).trans (hgy.symm ▸ hp.symm)
    · rw [hu.deriv]
      have hh := he y ⟨by linarith, by linarith⟩
      have hvel : deriv (L.curve i) t = d 1 • deriv (fun z => φ (modelPoint 0 z 0)) y := by
        have hc : L.curve i =ᶠ[𝓝 t] (fun z => φ (modelPoint 0 z 0)) ∘ g :=
          hev'.mono fun x hx => congrArg (·.proj) hx.2.1
        have hf : HasDerivAt (fun z => φ (modelPoint 0 z 0))
            (deriv (fun z => φ (modelPoint 0 z 0)) y) (g t) := by
          rw [hgy]
          exact ((hsm.comp (contDiff_modelPoint contDiff_const contDiff_id
            contDiff_const)).differentiable (by simp) y).hasDerivAt
        rw [hc.deriv_eq, (hf.scomp t hg').deriv]
      rw [hct, velocityField_curve, show tangent L i t = deriv (L.curve i) t from rfl, hvel,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hh
      have hpos : 0 < 1 / √(1 - y ^ 2) := by
        have : 0 < 1 - y ^ 2 := by nlinarith
        positivity
      have h1 : 0 < ((σ i : ℤ) : ℝ) * ((e : ℤ) : ℝ) * d 1 := by
        by_contra hle
        nlinarith [sq_nonneg ‖deriv (fun z => φ (modelPoint 0 z 0)) y‖]
      calc (0 : ℝ) < ((σ i : ℤ) : ℝ) * ((e : ℤ) : ℝ) * d 1 * (1 / √(1 - y ^ 2)) / (2 * π) :=
            div_pos (mul_pos h1 hpos) (by positivity)
        _ = _ := by ring
  · intro _ u hu
    obtain ⟨hc, hs⟩ := hlineB u (hin _ hu)
    have hbox : modelPoint 0 (Real.sin (2 * π * u)) 0 ∈ crossingModel ∩ modelBox :=
      ⟨.inr ⟨rfl, rfl⟩, modelPoint_mem_modelBox.2
        ⟨by norm_num, by linarith, by norm_num⟩⟩
    obtain ⟨i, t, hit⟩ : ∃ i t, L.curve i t = φ (modelPoint 0 (Real.sin (2 * π * u)) 0) :=
      exists_curve_eq (by rw [image_of_agreesWith hL]; exact .inr ⟨_, hbox, rfl⟩)
    have : modifiedPush φ χ ε (L.band i t) = φ (lineLoop ε u) := by
      rw [lineLoop_eq hc]
      obtain ⟨y, hy, hb, hp⟩ := hunder i t (by
        have hb := hpushline _ (by linarith) i t hit
        refine ⟨modelPoint 0 (Real.sin (2 * π * u)) ε, ⟨by simpa using hr, by simpa using hs,
          by simpa using hr⟩, ?_⟩
        rw [modifiedPush_chart hφ hχ1 (p := modelPoint 0 (Real.sin (2 * π * u)) 0)
          ⟨by norm_num, by simp; linarith, by norm_num⟩ ε (congrArg (·.proj) hb)]
        exact congrArg φ (eq_modelPoint_iff.2 ⟨by simp [vertical], by simp [vertical],
          by simp [vertical]⟩).symm)
      have hy' := hφ.1.injective (hit.symm.trans (congrArg (·.proj) hb))
      rw [hp, show y = Real.sin (2 * π * u) by simpa using (congrArg (· 1) hy').symm]
    exact ⟨i, t, this, this⟩

end Canon.Skein.WritheForm

end
