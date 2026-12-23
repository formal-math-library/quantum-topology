import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.Blend
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Standard critical points

At a non-degenerate critical time of the level a strand is moved, keeping the lines, to an upright
parabola in the coordinates. The framing is first turned to the level direction, then position and
vector are blended.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- An upright parabola through `q`. -/
def standardCurve (q : ℝ × ℂ) (a m : ℝ) : ℝ → (ℝ × ℂ) × (ℝ × ℂ) :=
  fingerCurve (fun u => q.1 + a * u ^ 2) (fun u => m * u) 0 q.2

/-- The parabola has its centre at `q`. -/
lemma standardCurve_zero (q : ℝ × ℂ) (a m : ℝ) :
    standardCurve q a m 0 = (q, (0, Complex.I)) := by
  simp [standardCurve, fingerCurve]

/-- The parabola has an upright finger profile. -/
lemma isFingerProfile_standard (q : ℝ × ℂ) {a m : ℝ} (ha : a ≠ 0) (hm : m ≠ 0) (η : ℝ) :
    IsFingerProfile η a m (fun u => q.1 + a * u ^ 2) (fun u => m * u) 0 := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => q.1 + a * u ^ 2) (a * (2 * u)) u := fun u =>
    (((hasDerivAt_id u).fun_pow 2).const_mul a).const_add q.1 |>.congr_deriv (by simp)
  refine ⟨contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)),
    contDiff_const.mul contDiff_id, contDiff_const, fun u _ hu => ?_, by rw [(hd 0).deriv]; simp,
    fun u _ hu => ?_, mul_zero m, ?_⟩
  · rw [(hd u).deriv, show a * u * (a * (2 * u)) = 2 * (a * u) ^ 2 by ring]
    positivity
  · rw [show m * u * (m * u) = (m * u) ^ 2 by ring]
    positivity
  · rw [((hasDerivAt_id' (0 : ℝ)).const_mul m).deriv]
    simpa using mul_self_pos.2 hm

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {γ : Strands F n m}

/-- Near the time `s₀` the strand is an upright parabola in the coordinates. -/
def IsStandardAt (b : LevelBand F) (γ : Strands F n m) (k₀ : Fin n ⊕ Fin m) (s₀ a κ : ℝ) : Prop :=
  windowCurve b γ k₀ s₀ =ᶠ[𝓝 0] standardCurve (windowCurve b γ k₀ s₀ 0).1 a κ

/-- A real linear form positive on a given vector and non-zero on `1 - i`. -/
lemma exists_form {z : ℂ} (hz : z ≠ 0) : ∃ φ : ℂ →L[ℝ] ℝ, 0 < φ z ∧ φ (1 - Complex.I) ≠ 0 := by
  by_cases hre : z.re = 0
  · have him : z.im ≠ 0 := fun h => hz (Complex.ext hre h)
    exact ⟨z.im • Complex.imCLM, by simpa using mul_self_pos.2 him, by simpa using him⟩
  · exact ⟨z.re • Complex.reCLM, by simpa using mul_self_pos.2 hre, by simpa using hre⟩

/-- An increasing coordinate of the places makes a curve injective. -/
lemma injOn_of_form {f : ℝ → (ℝ × ℂ) × (ℝ × ℂ)} {η : ℝ} (φ : ℂ →L[ℝ] ℝ)
    (hf : ∀ u ∈ Ioo (-η) η, DifferentiableAt ℝ f u)
    (h : ∀ u ∈ Ioo (-η) η, 0 < φ (deriv (fun x => (f x).1) u).2) :
    InjOn (fun u => (f u).1) (Ioo (-η) η) := by
  have hd : ∀ u ∈ Ioo (-η) η, HasDerivAt (fun x => φ (f x).1.2)
      (φ (deriv (fun x => (f x).1) u).2) u := fun u hu =>
    (φ.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt u (hf u hu).fst.hasDerivAt
  intro u hu u' hu' e
  exact (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact h x (interior_subset hx)).injOn
    hu hu' (congrArg (fun p => φ p.2) e)

/-- A place that moves and a vector along the levels are independent. -/
lemma independent_of_form {w : ℝ × ℂ} {σ : ℝ} (hσ : σ ≠ 0) (φ : ℂ →L[ℝ] ℝ) (h : 0 < φ w.2) :
    LinearIndependent ℝ ![w, ((σ, 0) : ℝ × ℂ)] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have h₂ : s • w.2 = 0 := by simpa using congrArg Prod.snd e
  obtain rfl : s = 0 := (smul_eq_zero.1 h₂).resolve_right fun h0 => by simp [h0] at h
  exact ⟨rfl, by simpa [hσ] using congrArg Prod.fst e⟩

variable {b : LevelBand F} {k₀ : Fin n ⊕ Fin m} {s₀ : ℝ}

/-- Near a non-degenerate critical time one coordinate of the place increases, the level leaves
its value at least like a parabola, and the segment of vectors to a level direction stays off the
velocity. -/
lemma exists_good_radius (hT : IsTangle γ) (hs : s₀ ∈ times k₀)
    (hr : (γ k₀ s₀).proj.1 ∈ b.range) (h1 : deriv (fun x => (windowCurve b γ k₀ s₀ x).1.1) 0 = 0)
    (h2 : deriv (deriv fun x => (windowCurve b γ k₀ s₀ x).1.1) 0 ≠ 0) :
    ∃ a μ : ℝ, ∃ φ : ℂ →L[ℝ] ℝ, ∃ σ : ℝ, ∃ r > 0, a ≠ 0 ∧ μ ≠ 0 ∧ σ ≠ 0 ∧
      0 < μ * φ (1 - Complex.I) ∧
      ∀ u ∈ Ioo (-r) r, DifferentiableAt ℝ (windowCurve b γ k₀ s₀) u ∧
        0 ≤ a * u * (deriv (fun x => (windowCurve b γ k₀ s₀ x).1.1) u - a * (2 * u)) ∧
        0 ≤ a * ((windowCurve b γ k₀ s₀ u).1.1 -
          ((windowCurve b γ k₀ s₀ 0).1.1 + a * u ^ 2)) ∧
        μ * φ (1 - Complex.I) ≤ φ (deriv (fun x => (windowCurve b γ k₀ s₀ x).1) u).2 ∧
        0 ≤ u * (φ ((windowCurve b γ k₀ s₀ u).1.2 - (windowCurve b γ k₀ s₀ 0).1.2) -
          μ * φ (1 - Complex.I) * u) ∧
        ∀ l ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
          ![deriv (fun x => (windowCurve b γ k₀ s₀ x).1) u,
            (1 - l) • (windowCurve b γ k₀ s₀ u).2 + l • ((σ, 0) : ℝ × ℂ)] := by
  set f := windowCurve b γ k₀ s₀
  have hi : s₀ ∈ innerTimes k₀ := hT.mem_innerTimes hs (b.isInteriorPoint hr)
  have hf : ∀ᶠ u in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ f u := by
    have hc : ContinuousAt (fun u => (γ k₀ u).proj.1) s₀ :=
      (hT.continuousWithinAt_base hs).continuousAt
        (mem_of_superset ((isOpen_innerTimes k₀).mem_nhds hi) (innerTimes_subset_times k₀))
    filter_upwards [((continuous_const.add continuous_id).tendsto' 0 s₀ (add_zero s₀)).eventually
      (((isOpen_innerTimes k₀).eventually_mem hi).and
        (hc.eventually_mem (b.isOpen_range.mem_nhds hr)))] with u hu
    exact (hT.contDiffAt_coords (innerTimes_subset_times _ hu.1) hu.2).comp (f := fun x => s₀ + x) u
      (contDiffAt_const.add contDiffAt_id)
  have hD : ∀ {u}, ContDiffAt ℝ ∞ f u → HasDerivAt (fun x => (f x).1.1)
      (deriv (fun x => (f x).1) u).1 u := fun h =>
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt _
      (h.fst.differentiableAt (by simp)).hasDerivAt
  have hw0 : (deriv (fun x => (f x).1) 0).1 = 0 := (hD hf.self_of_nhds).deriv ▸ h1
  have hind0 : LinearIndependent ℝ ![deriv (fun x => (f x).1) 0, (f 0).2] := by
    have h := (b.linearIndependent_curve_iff (hT.contMDiffAt hi) hr).2 (hT.independent hi)
    simp only [f, windowCurve]
    rw [deriv_comp_const_add (f := fun x => (b.coords (γ k₀ x)).1) s₀ 0, add_zero]
    exact h
  have hP0 : (deriv (fun x => (f x).1) 0).2 ≠ 0 := fun h =>
    hind0.ne_zero 0 (Prod.ext hw0 h)
  obtain ⟨φ, hφ, hφ1⟩ := exists_form hP0
  set α := deriv (deriv fun x => (f x).1.1) 0
  set σ : ℝ := if 0 ≤ (f 0).2.1 then 1 else -1 with hσdef
  have hσ0 : σ ≠ 0 := by simp only [σ]; split_ifs <;> norm_num
  have hσ1 : 0 ≤ σ * (f 0).2.1 ∧ σ * σ = 1 := by
    simp only [σ]; split_ifs with h <;> constructor <;> linarith
  set μ := φ (deriv (fun x => (f x).1) 0).2 / 2 / φ (1 - Complex.I)
  have hμφ : μ * φ (1 - Complex.I) = φ (deriv (fun x => (f x).1) 0).2 / 2 := div_mul_cancel₀ _ hφ1
  have hμ : μ ≠ 0 := div_ne_zero (half_pos hφ).ne' hφ1
  have hdc : ∀ {u}, ContDiffAt ℝ ∞ f u → ContDiffAt ℝ ∞ (deriv fun x => (f x).1) u := fun h =>
    ((h.fst.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq
      (.of_forall fun x => fderiv_apply_one_eq_deriv.symm)
  have hdd : ∀ {u}, ContDiffAt ℝ ∞ f u → ContDiffAt ℝ ∞ (deriv fun x => (f x).1.1) u := fun h =>
    ((h.fst.fst.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq
      (.of_forall fun x => fderiv_apply_one_eq_deriv.symm)
  have hddc : ContinuousAt (deriv (deriv fun x => (f x).1.1)) 0 :=
    ((((hdd hf.self_of_nhds).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
      ).congr_of_eventuallyEq (.of_forall fun x => fderiv_apply_one_eq_deriv.symm)).continuousAt
  have e₁ : ∀ᶠ u in 𝓝 0, α ^ 2 / 2 < α * deriv (deriv fun x => (f x).1.1) u :=
    (continuousAt_const.mul hddc).eventually (lt_mem_nhds (show α ^ 2 / 2 < α * α by
      nlinarith [sq_pos_of_ne_zero h2]))
  have e₂ : ∀ᶠ u in 𝓝 0, φ (deriv (fun x => (f x).1) 0).2 / 2 <
      φ (deriv (fun x => (f x).1) u).2 :=
    (φ.continuous.continuousAt.comp (hdc hf.self_of_nhds).continuousAt.snd).eventually
      (lt_mem_nhds (half_lt_self hφ))
  have e₃ : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ l ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![deriv (fun x => (f x).1) u, (1 - l) • (f u).2 + l • ((σ, 0) : ℝ × ℂ)] := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun u l => l ∈ Icc (0 : ℝ) 1 → LinearIndependent ℝ
        ![deriv (fun x => (f x).1) u, (1 - l) • (f u).2 + l • ((σ, 0) : ℝ × ℂ)])
      (fun l hl => ?_) |>.mono fun u hu l hl => hu l hl hl
    have hind : LinearIndependent ℝ
        ![deriv (fun x => (f x).1) 0, (1 - l) • (f 0).2 + l • ((σ, 0) : ℝ × ℂ)] := by
      rcases hl.1.eq_or_lt with rfl | hpos
      · simpa using hind0
      refine LinearIndependent.pair_iff.2 fun s t h => ?_
      have h₁ : t * ((1 - l) * (f 0).2.1 + l * σ) = 0 := by
        have e := congrArg Prod.fst h
        simp [hw0] at e
        linarith
      obtain rfl : t = 0 := (mul_eq_zero.1 h₁).resolve_right fun h0 => by
        have := congrArg (fun z => σ * z) h0
        simp only [mul_zero] at this
        nlinarith [mul_nonneg (sub_nonneg.2 hl.2) hσ1.1, hσ1.2]
      exact ⟨(smul_eq_zero.1 (show s • (deriv (fun x => (f x).1) 0).2 = 0 by
        simpa using congrArg Prod.snd h)).resolve_right hP0, rfl⟩
    have hpair : Continuous fun p : (ℝ × ℂ) × (ℝ × ℂ) => (![p.1, p.2] : Fin 2 → ℝ × ℂ) := by
      fun_prop
    have hcd : ContinuousAt (fun p : ℝ × ℝ => deriv (fun x => (f x).1) p.1) (0, l) :=
      ContinuousAt.comp (g := deriv fun x => (f x).1) (f := Prod.fst) (x := ((0 : ℝ), l))
        (hdc hf.self_of_nhds).continuousAt continuousAt_fst
    have hfd : ContinuousAt (fun p : ℝ × ℝ => (f p.1).2) (0, l) :=
      ContinuousAt.comp (g := fun x => (f x).2) (f := Prod.fst) (x := ((0 : ℝ), l))
        hf.self_of_nhds.continuousAt.snd continuousAt_fst
    have hc : ContinuousAt (fun p : ℝ × ℝ => (![deriv (fun x => (f x).1) p.1,
        (1 - p.2) • (f p.1).2 + p.2 • ((σ, 0) : ℝ × ℂ)] : Fin 2 → ℝ × ℂ)) (0, l) :=
      hpair.continuousAt.comp (f := fun p : ℝ × ℝ => (deriv (fun x => (f x).1) p.1,
        (1 - p.2) • (f p.1).2 + p.2 • ((σ, 0) : ℝ × ℂ)))
        (hcd.prodMk (((continuousAt_const.sub continuousAt_snd).smul hfd).add
          (continuousAt_snd.smul continuousAt_const)))
    exact (hc.eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds hind)).mono
      fun p hp _ => hp
  obtain ⟨r, hr0, hr'⟩ := Metric.eventually_nhds_iff.1 (((hf.and e₁).and e₂).and e₃)
  have hball : ∀ {u}, u ∈ Ioo (-r) r → dist u 0 < r := fun {u} hu => by
    rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hu.1], hu.2⟩
  refine ⟨α / 4, μ, φ, σ, r, hr0, div_ne_zero h2 four_ne_zero, hμ, hσ0, hμφ ▸ half_pos hφ,
    fun u hu => ?_⟩
  have hfu := fun x (hx : x ∈ Ioo (-r) r) => (hr' (hball hx)).1.1.1
  have key : ∀ x ∈ Ioo (-r) r,
      0 ≤ x * (α * (deriv (fun y => (f y).1.1) x - α / 2 * x)) := by
    refine fun x hx => mul_self_nonneg_of_deriv_nonneg
      (f := fun x => α * (deriv (fun y => (f y).1.1) x - α / 2 * x)) (by simp [h1]) (fun z hz =>
        (((hdd (hfu z hz)).differentiableAt (by simp)).sub
          (differentiableAt_id.const_mul _)).const_mul _) (fun z hz => ?_) hx
    have hd : HasDerivAt (fun x => α * (deriv (fun y => (f y).1.1) x - α / 2 * x))
        (α * (deriv (deriv fun y => (f y).1.1) z - α / 2 * 1)) z :=
      (((hdd (hfu z hz)).differentiableAt (by simp)).hasDerivAt.sub
        ((hasDerivAt_id' z).const_mul (α / 2))).const_mul α
    rw [hd.deriv]
    nlinarith [(hr' (hball hz)).1.1.2]
  refine ⟨(hfu u hu).differentiableAt (by simp), ?_, ?_,
    hμφ ▸ (hr' (hball hu)).1.2.le, ?_, (hr' (hball hu)).2⟩
  · have := key u hu
    linarith
  · have hH : ∀ x ∈ Ioo (-r) r, HasDerivAt
        (fun x => α / 4 * ((f x).1.1 - ((f 0).1.1 + α / 4 * x ^ 2)))
        (α / 4 * (deriv (fun y => (f y).1.1) x - α / 4 * (2 * x))) x := fun x hx =>
      (((hfu x hx).fst.fst.differentiableAt (by simp)).hasDerivAt.sub
        ((((hasDerivAt_id x).fun_pow 2).const_mul _).const_add _)).const_mul _ |>.congr_deriv
          (by simp)
    refine nonneg_of_mul_deriv_nonneg (f := fun x => α / 4 * ((f x).1.1 -
      ((f 0).1.1 + α / 4 * x ^ 2))) (by simp) (fun x hx => (hH x hx).differentiableAt)
      (fun x hx => ?_) hu
    rw [(hH x hx).deriv]
    linarith [key x hx]
  · have hH : ∀ x ∈ Ioo (-r) r, HasDerivAt
        (fun x => φ ((f x).1.2 - (f 0).1.2) - μ * φ (1 - Complex.I) * x)
        (φ (deriv (fun y => (f y).1) x).2 - μ * φ (1 - Complex.I)) x := fun x hx =>
      ((φ.hasFDerivAt.comp_hasDerivAt x (((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt
        |>.comp_hasDerivAt x ((hfu x hx).fst.differentiableAt (by simp)).hasDerivAt).sub_const
          _)).sub ((hasDerivAt_id x).const_mul _)).congr_deriv (by simp)
    refine mul_self_nonneg_of_deriv_nonneg
      (f := fun x => φ ((f x).1.2 - (f 0).1.2) - μ * φ (1 - Complex.I) * x) (by simp)
      (fun x hx => (hH x hx).differentiableAt) (fun x hx => ?_) hu
    rw [(hH x hx).deriv, hμφ]
    linarith [(hr' (hball hx)).1.2]

variable {ι : Type*} [Finite ι] [DecidableEq ι] {B : ι → LevelBand F} {V : Type*}
  {hb : Pairwise (Disjoint on fun e => (B e).range)} {v : StatedTangle F → V} {e : ι} {y y' : ℝ}
  {σ : Fin m × Bool → ℤˣ}

omit [Finite ι] in
/-- The level of a critical time lies strictly between two transversal lines. -/
lemma strandLevel_mem_Ioo (hT : IsTangle γ) (hA : IsAdmissible B (lineLevels e y) γ)
    (hA' : IsAdmissible B (lineLevels e y') γ) {z : (Fin n ⊕ Fin m) × ℝ}
    (hz : z ∈ critTimes (B e) y y' γ) : strandLevel (B e) (γ z.1) z.2 ∈ Ioo y y' :=
  have h := ((B e).mem_strip.1 hz.2.1).2
  ⟨h.1.lt_of_ne (hT.strandLevel_ne_of_isTransverseAt
      (isAdmissible_lineLevels.1 hA).2.transverse hz).symm,
    h.2.lt_of_ne (hT.strandLevel_ne_of_isTransverseAt
      (isAdmissible_lineLevels.1 hA').2.transverse hz)⟩

/-- **Standard critical points**: at a non-degenerate critical time a move keeping the lines makes
an upright parabola, at the same level and without changing the levels of the critical times. -/
theorem exists_standard (hP : IsStepInvariant B v) (hT : IsTangle γ)
    (hA : IsAdmissible B (lineLevels e y) γ) (hA' : IsAdmissible B (lineLevels e y') γ)
    (hz : (k₀, s₀) ∈ critTimes (B e) y y' γ) (hM : IsMorseOn (B e) y y' γ) :
    ∃ δ a κ, KeepsLines hb v e y y' σ hT δ ∧ a ≠ 0 ∧ κ ≠ 0 ∧ IsStandardAt (B e) δ k₀ s₀ a κ ∧
      ∀ z ∈ critTimes (B e) y y' γ,
        strandLevel (B e) (δ z.1) z.2 = strandLevel (B e) (γ z.1) z.2 := by
  have hs : s₀ ∈ times k₀ := Icc_subset_times k₀ (Ico_subset_Icc_self hz.1)
  have hr : (γ k₀ s₀).proj.1 ∈ (B e).range := (B e).strip_subset_range _ _ hz.2.1
  have hlev := strandLevel_mem_Ioo hT hA hA' hz
  set f₀ := windowCurve (B e) γ k₀ s₀ with hf₀
  have h1 : deriv (fun x => (f₀ x).1.1) 0 = 0 := by
    rw [← deriv_strandLevel_window, add_zero]
    exact hz.2.2
  have h2 : deriv (deriv fun x => (f₀ x).1.1) 0 ≠ 0 := by
    rw [show deriv (fun x => (f₀ x).1.1) = fun u => deriv (strandLevel (B e) (γ k₀)) (s₀ + u) from
      funext fun u => (deriv_strandLevel_window u).symm, deriv_comp_const_add, add_zero]
    exact hM _ hz
  obtain ⟨a, μ, φ, σ₁, r₀, hr₀, ha, hμ, hσ₁, hμφ, hgood⟩ := exists_good_radius hT hs hr h1 h2
  set c := strandLevel (B e) (γ k₀) s₀
  obtain ⟨η, R, hη, hR, W⟩ := exists_isWindowAt (b := B e) hT
    (hT.mem_innerTimes hs ((B e).isInteriorPoint hr)) hr hr₀
    (ε := min (c - y) (y' - c) / 2) (half_pos (lt_min (sub_pos.2 hlev.1) (sub_pos.2 hlev.2)))
  set q := ((B e).coords (γ k₀ s₀)).1
  have hq : (f₀ 0).1 = q := by simp [f₀, windowCurve, q]
  have hqc : q.1 = c := rfl
  have hy : y < q.1 - R := by linarith [min_le_left (c - y) (y' - c), hlev.1]
  have hy' : q.1 + R < y' := by linarith [min_le_right (c - y) (y' - c), hlev.2]
  have hI : ∀ {u}, u ∈ Ioo (-η) η → u ∈ Ioo (-r₀) r₀ := fun hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨neg_lt_zero.2 W.pos, W.pos⟩
  have hcont : ContinuousAt (fun u => (f₀ u).1) 0 :=
    (W.contDiffAt_windowCurve hT h0).continuousAt.fst
  have h0r : ∀ {r : ℝ}, 0 < r → |(0 : ℝ)| < r := fun h => by simpa using h
  have hstd := isFingerProfile_standard q ha hμ η
  have hstd' : ∀ u, HasDerivAt (fun x => (standardCurve q a μ x).1)
      ((a * (2 * u), μ • (1 - Complex.I)) : ℝ × ℂ) u := fun u => by
    refine HasDerivAt.prodMk ((((hasDerivAt_id u).fun_pow 2).const_mul a).const_add q.1
      |>.congr_deriv (by simp)) ?_
    simpa using ((((hasDerivAt_id u).const_mul μ).smul_const (1 - Complex.I)).const_add
      (q.2 + (0 : ℝ) • Complex.I))
  obtain ⟨r, hr1, hr2⟩ : ∃ r ∈ Ioo (0 : ℝ) η, ∀ u, |u| < r →
      dist (f₀ u).1 q ≤ R ∧ dist (standardCurve q a μ u).1 q ≤ R := by
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), dist (f₀ u).1 q < R ∧ dist (standardCurve q a μ u).1 q < R := by
      refine ((hcont.dist continuousAt_const).eventually (gt_mem_nhds ?_)).and
        (((hstd' 0).continuousAt.dist continuousAt_const).eventually (gt_mem_nhds ?_))
      · simpa [hq] using W.radius_pos
      · simpa [standardCurve_zero] using W.radius_pos
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min r (η / 2), ⟨lt_min hr (half_pos W.pos),
      (min_le_right _ _).trans_lt (half_lt_self W.pos)⟩, fun u hu => ?_⟩
    have := h (y := u) (by rw [Real.dist_eq, sub_zero]; exact hu.trans_le (min_le_left _ _))
    exact ⟨this.1.le, this.2.le⟩
  have hslope : ∀ u ∈ Ioo (-η) η, u ≠ 0 → 0 < a * u * deriv (fun x => (f₀ x).1.1) u :=
    fun u hu hu0 => by
      have := (hgood u (hI hu)).2.1
      nlinarith [mul_self_pos.2 (mul_ne_zero ha hu0)]
  have hzero : ∀ u ∈ Ioo (-η) η, u ≠ 0 → deriv (fun x => (f₀ x).1.1) u ≠ 0 :=
    fun u hu hu0 h => by simpa [h] using hslope u hu hu0
  -- the framing is turned along the levels
  set g₁ : ℝ → (ℝ × ℂ) × (ℝ × ℂ) := fun u => ((f₀ u).1, ((σ₁, 0) : ℝ × ℂ))
  have hb₁ : ∀ l x, (blendCurve r l (windowCurve (B e) γ k₀ s₀) g₁ x).1 =
      (windowCurve (B e) γ k₀ s₀ x).1 := fun l x => by simp [blendCurve, g₁, f₀]
  obtain ⟨δ₁, K₁, W₁, e₁, o₁⟩ := exists_keepsLines_blend (hb := hb) (σ := σ) hP hT hA hA' W hy hy'
    hz hr1.1 hr1.2 (g := g₁)
    (fun u hu => (W.contDiffAt_windowCurve hT hu).fst.prodMk contDiffAt_const)
    (fun u hu => (hr2 u hu).1) (fun u hu => (hr2 u hu).1)
    (fun l hl => ⟨by
      simp only [hb₁]
      exact injOn_of_form φ (fun u hu => (hgood u (hI hu)).1) fun u hu =>
        hμφ.trans_le (hgood u (hI hu)).2.2.2.1, fun u hu => by
      simp only [hb₁]
      rw [show (blendCurve r l f₀ g₁ u).2 = (1 - l * centreBump r u) • (f₀ u).2 +
        (l * centreBump r u) • ((σ₁, 0) : ℝ × ℂ) by
          simp only [blendCurve, g₁, f₀, Prod.snd_add, Prod.smul_snd, Prod.snd_sub]
          module]
      exact (hgood u (hI hu)).2.2.2.2.2 _ ⟨mul_nonneg hl.1 (centreBump_mem r u).1,
        mul_le_one₀ hl.2 (centreBump_mem r u).1 (centreBump_mem r u).2⟩⟩)
    hzero (by simpa only [hb₁] using hzero) h1 h2
  set f₁ := windowCurve (B e) δ₁ k₀ s₀
  have hp₁ : ∀ u ∈ Ioo (-η) η, (f₁ u).1 = (f₀ u).1 := fun u hu => by
    rw [show f₁ u = _ from e₁ hu]; exact hb₁ 1 u
  have hd₁ : ∀ u ∈ Ioo (-η) η, deriv (fun x => (f₁ x).1) u = deriv (fun x => (f₀ x).1) u :=
    fun u hu => EventuallyEq.deriv_eq ((isOpen_Ioo.eventually_mem hu).mono hp₁)
  have hd₁' : ∀ u ∈ Ioo (-η) η, deriv (fun x => (f₁ x).1.1) u = deriv (fun x => (f₀ x).1.1) u :=
    fun u hu => EventuallyEq.deriv_eq
      ((isOpen_Ioo.eventually_mem hu).mono fun x hx => congrArg Prod.fst (hp₁ x hx))
  have hind₁ : ∀ u ∈ Ioo (-η) η,
      LinearIndependent ℝ ![deriv (fun x => (f₁ x).1) u, (f₁ u).2] := fun u hu => by
    obtain ⟨hi, hru⟩ := W₁.mem u (Ioo_subset_Icc_self hu)
    simp only [f₁, windowCurve]
    rw [deriv_comp_const_add (f := fun x => ((B e).coords (δ₁ k₀ x)).1) s₀ u]
    exact ((B e).linearIndependent_curve_iff (K₁.isTangle.contMDiffAt hi) hru).2
      (K₁.isTangle.independent hi)
  have hv₁ : ∀ u, |u| ≤ r / 2 → (f₁ u).2 = ((σ₁, 0) : ℝ × ℂ) := fun u hu => by
    have hu' : u ∈ Ioo (-η) η := by
      rw [abs_le] at hu; constructor <;> linarith [hu.1, hu.2, hr1.1, hr1.2]
    rw [show f₁ u = _ from e₁ hu', blendCurve, centreBump_one hr1.1 hu, mul_one, one_smul,
      add_sub_cancel]
  -- the position is blended into the parabola
  set r₂ := r / 2
  have hr₂ : r₂ ∈ Ioo 0 η := ⟨half_pos hr1.1, (half_lt_self hr1.1).trans hr1.2⟩
  set g₂ : ℝ → (ℝ × ℂ) × (ℝ × ℂ) := fun u => ((standardCurve q a μ u).1, (f₁ u).2)
  have hb₂ : ∀ l x, (blendCurve r₂ l f₁ g₂ x).2 = (f₁ x).2 := fun l x => by simp [blendCurve, g₂]
  have hder : ∀ l ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo (-η) η,
      DifferentiableAt ℝ (blendCurve r₂ l f₁ g₂) u ∧
      0 < φ (deriv (fun x => (blendCurve r₂ l f₁ g₂ x).1) u).2 ∧
      (u ≠ 0 → deriv (fun x => (blendCurve r₂ l f₁ g₂ x).1.1) u ≠ 0) := by
    intro l hl u hu
    obtain ⟨hdf, hs₁, hG, hφP, hH, -⟩ := hgood u (hI hu)
    have hf₁d : HasDerivAt (fun x => (f₁ x).1) (deriv (fun x => (f₀ x).1) u) u :=
      hd₁ u hu ▸ ((W₁.contDiffAt_windowCurve K₁.isTangle hu).fst.differentiableAt
        (by simp)).hasDerivAt
    have hfx : (deriv (fun x => (f₀ x).1) u).1 = deriv (fun x => (f₀ x).1.1) u :=
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt u
        hdf.fst.hasDerivAt).deriv.symm
    have hw : HasDerivAt (fun x => l * centreBump r₂ x) (l * deriv (centreBump r₂) u) u :=
      ((contDiff_centreBump r₂).differentiable (by simp) u).hasDerivAt.const_mul l
    set w := l * centreBump r₂ u
    set w' := l * deriv (centreBump r₂) u
    have hw1 : w ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hl.1 (centreBump_mem r₂ u).1,
        mul_le_one₀ hl.2 (centreBump_mem r₂ u).1 (centreBump_mem r₂ u).2⟩
    have huw : u * w' ≤ 0 := by
      have := mul_deriv_centreBump_nonpos r₂ u
      simp only [w']; nlinarith [hl.1]
    have hpos : HasDerivAt (fun x => (blendCurve r₂ l f₁ g₂ x).1)
        (deriv (fun x => (f₀ x).1) u + (w • ((a * (2 * u), μ • (1 - Complex.I)) -
          deriv (fun x => (f₀ x).1) u) + w' • ((standardCurve q a μ u).1 - (f₁ u).1))) u :=
      hf₁d.add (hw.smul ((hstd' u).sub hf₁d))
    refine ⟨DifferentiableAt.add ((W₁.contDiffAt_windowCurve K₁.isTangle hu).differentiableAt
      (by simp)) (hw.differentiableAt.smul (((hstd' u).differentiableAt.prodMk
        ((W₁.contDiffAt_windowCurve K₁.isTangle hu).snd.differentiableAt (by simp))).sub
          ((W₁.contDiffAt_windowCurve K₁.isTangle hu).differentiableAt (by simp)))), ?_,
      fun hu0 => ?_⟩
    · rw [hpos.deriv]
      have hsnd : ((standardCurve q a μ u).1 - (f₁ u).1).2 =
          μ • u • (1 - Complex.I) - ((f₀ u).1.2 - q.2) := by
        rw [hp₁ u hu]
        simp only [standardCurve, fingerCurve, Prod.snd_sub, Pi.zero_apply, zero_smul, add_zero,
          mul_smul]
        abel
      rw [Prod.snd_add, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, hsnd, Prod.snd_sub, map_add,
        map_add, map_smul, map_smul, map_sub, map_sub, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul]
      rw [hq] at hH
      have hkey : 0 ≤ w' * (μ * (u * φ (1 - Complex.I)) - φ ((f₀ u).1.2 - q.2)) := by
        rcases eq_or_ne u 0 with rfl | hu0
        · rw [show (f₀ 0).1.2 = q.2 from congrArg Prod.snd hq]
          simp
        · nlinarith [mul_self_pos.2 hu0]
      nlinarith [mul_le_mul_of_nonneg_left hφP (sub_nonneg.2 hw1.2), hμφ]
    · rw [show deriv (fun x => (blendCurve r₂ l f₁ g₂ x).1.1) u = _ from
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt u hpos).deriv]
      intro h
      have hfst : ((standardCurve q a μ u).1 - (f₁ u).1).1 = q.1 + a * u ^ 2 - (f₀ u).1.1 := by
        rw [hp₁ u hu]; rfl
      rw [ContinuousLinearMap.coe_fst', Prod.fst_add, Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
        Prod.fst_sub, hfst, hfx, smul_eq_mul, smul_eq_mul] at h
      rw [hq] at hG
      have h2a : 0 < a * a * (u * u) := mul_pos (mul_self_pos.2 ha) (mul_self_pos.2 hu0)
      have hA₂ : 2 * (a * a * (u * u)) ≤ a * u * deriv (fun x => (f₀ x).1.1) u := by linarith
      have hB₂ : 0 ≤ a * u * (w' * (q.1 + a * u ^ 2 - (f₀ u).1.1)) := by
        have h' := mul_le_mul_of_nonneg_right huw hG
        rw [zero_mul] at h'
        linarith
      have := congrArg (fun z => a * u * z) h
      simp only [mul_zero] at this
      nlinarith [mul_le_mul_of_nonneg_left hA₂ (sub_nonneg.2 hw1.2), hw1.1]
  obtain ⟨δ₂, K₂, W₂, e₂, o₂⟩ := exists_keepsLines_blend (hb := hb) (σ := σ) hP K₁.isTangle
    K₁.lower_adm K₁.upper_adm W₁ hy hy' (K₁.crit.symm ▸ hz) hr₂.1 hr₂.2 (g := g₂)
    (fun u hu => (hstd.contDiff_curve.contDiffAt.fst).prodMk
      (W₁.contDiffAt_windowCurve K₁.isTangle hu).snd)
    (fun u hu => by
      have hu' : u ∈ Ioo (-η) η := by
        rw [abs_lt] at hu; constructor <;> linarith [hu.1, hu.2, hr₂.2]
      rw [hp₁ u hu']; exact (hr2 u (hu.trans (half_lt_self hr1.1))).1)
    (fun u hu => (hr2 u (hu.trans (half_lt_self hr1.1))).2)
    (fun l hl => ⟨injOn_of_form φ (fun u hu => (hder l hl u hu).1) fun u hu => (hder l hl u hu).2.1,
      fun u hu => by
      rw [hb₂]
      rcases le_or_gt |u| (r / 2) with h | h
      · rw [hv₁ u h]
        exact independent_of_form hσ₁ φ (hder l hl u hu).2.1
      · have hev : (fun x => (blendCurve r₂ l f₁ g₂ x).1) =ᶠ[𝓝 u] fun x => (f₁ x).1 :=
          ((isOpen_lt continuous_const continuous_abs).eventually_mem h).mono fun x hx =>
            congrArg Prod.fst (blendCurve_of_le hr₂.1 f₁ g₂ (le_of_lt hx))
        rw [hev.deriv_eq]
        exact hind₁ u hu⟩)
    (fun u hu hu0 => hd₁' u hu ▸ hzero u hu hu0)
    (fun u hu hu0 => (hder 1 ⟨zero_le_one, le_rfl⟩ u hu).2.2 hu0)
    (hstd.slope_zero)
    (by
      have he : deriv (fun x => (standardCurve q a μ x).1.1) = fun x => a * (2 * x) :=
        funext fun x => ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x
          (hstd' x)).deriv
      show deriv (deriv fun x => (standardCurve q a μ x).1.1) 0 ≠ 0
      rw [he, (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_mul a).deriv]
      simpa using ha)
  -- the framing is turned upright
  set f₂ := windowCurve (B e) δ₂ k₀ s₀
  set r₃ := r₂ / 2
  have hr₃ : r₃ ∈ Ioo 0 η := ⟨half_pos hr₂.1, (half_lt_self hr₂.1).trans hr₂.2⟩
  have hf₂ : ∀ u, |u| ≤ r₃ → (f₂ u).1 = (standardCurve q a μ u).1 ∧
      (f₂ u).2 = ((σ₁, 0) : ℝ × ℂ) := fun u hu => by
    have hu' : u ∈ Ioo (-η) η := by
      rw [abs_le] at hu; constructor <;> linarith [hu.1, hu.2, hr₃.2]
    rw [show f₂ u = _ from e₂ hu']
    refine ⟨?_, by rw [hb₂]; exact hv₁ u (hu.trans (half_le_self hr₂.1.le))⟩
    simp [blendCurve, centreBump_one hr₂.1 hu, g₂]
  have hb₃ : ∀ l x, (blendCurve r₃ l (windowCurve (B e) δ₂ k₀ s₀) (standardCurve q a μ) x).1 =
      (windowCurve (B e) δ₂ k₀ s₀ x).1 := fun l x => by
    rcases le_or_gt |x| r₃ with h | h
    · have := (hf₂ x h).1
      simp [blendCurve, f₂] at this ⊢
      simp [this]
    · rw [blendCurve_of_le hr₃.1 _ _ h.le]
  have hzero₂ : ∀ u ∈ Ioo (-η) η, u ≠ 0 → deriv (fun x => (f₂ x).1.1) u ≠ 0 := fun u hu hu0 => by
    rw [(show (fun x => (f₂ x).1.1) =ᶠ[𝓝 u] fun x => (blendCurve r₂ 1 f₁ g₂ x).1.1 from
      (isOpen_Ioo.eventually_mem hu).mono fun x hx =>
        congrArg (fun p => p.1.1) (e₂ hx)).deriv_eq]
    exact (hder 1 ⟨zero_le_one, le_rfl⟩ u hu).2.2 hu0
  obtain ⟨δ₃, K₃, W₃, e₃, o₃⟩ := exists_keepsLines_blend (hb := hb) (σ := σ) hP K₂.isTangle
    K₂.lower_adm K₂.upper_adm W₂ hy hy' (K₂.crit.symm ▸ K₁.crit.symm ▸ hz) hr₃.1 hr₃.2
    (g := standardCurve q a μ) (fun u _ => hstd.contDiff_curve.contDiffAt)
    (fun u hu => by
      rw [(hf₂ u hu.le).1]
      exact (hr2 u (hu.trans ((half_lt_self hr₂.1).trans (half_lt_self hr1.1)))).2)
    (fun u hu => (hr2 u (hu.trans ((half_lt_self hr₂.1).trans (half_lt_self hr1.1)))).2)
    (fun l hl => by
      have hin : InjOn (fun u => (f₂ u).1) (Ioo (-η) η) := fun u hu u' hu' h =>
        injOn_of_form φ (fun u hu => (hder 1 ⟨zero_le_one, le_rfl⟩ u hu).1)
          (fun u hu => (hder 1 ⟨zero_le_one, le_rfl⟩ u hu).2.1) hu hu'
          (((congrArg Prod.fst (e₂ hu)).symm.trans h).trans (congrArg Prod.fst (e₂ hu')))
      refine ⟨by simpa only [hb₃] using hin, fun u hu => ?_⟩
      simp only [hb₃]
      obtain ⟨hi, hru⟩ := W₂.mem u (Ioo_subset_Icc_self hu)
      rcases lt_or_ge |u| r₃ with h | h
      · rw [show (blendCurve r₃ l f₂ (standardCurve q a μ) u).2 =
          ((1 - l * centreBump r₃ u) * σ₁, (l * centreBump r₃ u) • Complex.I) by
          simp only [blendCurve, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, (hf₂ u h.le).2,
            standardCurve, fingerCurve, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
            zero_sub, sub_zero, zero_add]
          exact Prod.ext (by ring) rfl]
        rw [(show (fun x => (f₂ x).1) =ᶠ[𝓝 u] fun x => (standardCurve q a μ x).1 from
          ((isOpen_lt continuous_abs continuous_const).eventually_mem h).mono fun x hx =>
            (hf₂ x (le_of_lt hx)).1).deriv_eq, (hstd' u).deriv]
        refine LinearIndependent.pair_iff.2 fun x z hxz => ?_
        have h₂ := congrArg (fun p => p.2) hxz
        obtain rfl : x = 0 := by simpa [hμ] using congrArg Complex.re h₂
        refine ⟨rfl, ?_⟩
        have h₃ : z * (l * centreBump r₃ u) = 0 := by simpa using congrArg Complex.im h₂
        have h₄ : z * ((1 - l * centreBump r₃ u) * σ₁) = 0 := by simpa using congrArg Prod.fst hxz
        rcases mul_eq_zero.1 h₃ with h₅ | h₅
        · exact h₅
        · simpa [h₅, hσ₁] using h₄
      · rw [blendCurve_of_le hr₃.1 _ _ h]
        simp only [windowCurve]
        rw [deriv_comp_const_add (f := fun x => ((B e).coords (δ₂ k₀ x)).1) s₀ u]
        exact ((B e).linearIndependent_curve_iff (K₂.isTangle.contMDiffAt hi) hru).2
          (K₂.isTangle.independent hi))
    hzero₂ (by simpa only [hb₃] using hzero₂) (hstd.slope_zero)
    (by
      have he : deriv (fun x => (standardCurve q a μ x).1.1) = fun x => a * (2 * x) :=
        funext fun x => ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x
          (hstd' x)).deriv
      rw [he, (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_mul a).deriv]
      simpa using ha)
  have he₀ : windowCurve (B e) δ₃ k₀ s₀ =ᶠ[𝓝 0] standardCurve q a μ := by
    filter_upwards [isOpen_Ioo.eventually_mem h0,
      eventually_blendCurve_one hr₃.1 f₂ (standardCurve q a μ) (u := 0) (h0r (half_pos hr₃.1))]
      with x hx hx'
    exact (e₃ hx).trans hx'
  have hc₃ : (windowCurve (B e) δ₃ k₀ s₀ 0).1 = q := by
    rw [he₀.self_of_nhds, standardCurve_zero]
  refine ⟨δ₃, a, μ, (K₁.trans K₂).trans K₃, ha, hμ, by rwa [IsStandardAt, hc₃], fun z hz' => ?_⟩
  by_cases hne : z = (k₀, s₀)
  · subst hne
    show strandLevel (B e) (δ₃ k₀) s₀ = c
    rw [strandLevel, ← hqc, ← hc₃]
    simp [windowCurve]
  · have hnw : ¬InWindow k₀ s₀ η z.1 z.2 := fun hw =>
      hne (eq_centre_of_critical hT hz.1 hzero hz'.1 hw hz'.2.2)
    have hzt := Icc_subset_times z.1 (Ico_subset_Icc_self hz'.1)
    rw [strandLevel, o₃ _ _ hzt hnw, o₂ _ _ hzt hnw, o₁ _ _ hzt hnw, strandLevel]

end Canon.Skein
