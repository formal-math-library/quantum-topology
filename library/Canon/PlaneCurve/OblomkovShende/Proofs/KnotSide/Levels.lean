/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.RootSystem
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Root systems on the levels between the cylinder and the sphere

For a centred root system the level `‖x‖ ^ 2 + l ‖y‖ ^ 2 = (r ^ N) ^ 2`, with `0 ≤ l`, meets each
root once over each angle of `x`, as the function increases along the rays.  Divided by `r ^ N` the
roots form loops of points, which lead from the loop over the cylinder (`l = 0`) to the points on
the sphere (`l = 1`).

## Main definitions

* `SkeinStructure.PlaneCurve.RootSystem.IsTameRadius`: a disc with increasing distances.
* `SkeinStructure.PlaneCurve.RootSystem.levelRadius`, `levelLoop`: the points on a level.

## Main results

* `SkeinStructure.PlaneCurve.RootSystem.exists_isTameRadius`: centred systems have such a disc.
* `SkeinStructure.PlaneCurve.RootSystem.IsTameRadius.planeHomotopic_levelLoop`: the homotopy.
-/

open scoped ContDiff Topology ComplexConjugate
open Filter Metric

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {n : ℕ}

/-- Scaling a loop by a positive number gives a homotopic loop. -/
theorem PlaneHomotopic.scale {A : Type*} {π : Equiv.Perm A} {Y : A → ℝ → ℂ}
    (h : IsPlaneLoop π Y) {c : ℝ} (hc : 0 < c) :
    PlaneHomotopic π Y fun a θ => (c : ℂ) * Y a θ := by
  refine .of_segment h ⟨fun a => contDiff_const.mul (h.contDiff a), fun θ a b e => ?_,
    fun a θ => by simp [h.shift]⟩ fun u hu θ a b e => h.injective θ a b ?_
  · exact h.injective θ a b (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne') e)
  · have hpos : 0 < (1 - u) + u * c := by
      rcases hu.1.lt_or_eq with h0 | rfl
      · nlinarith [mul_pos h0 hc, hu.2]
      · simp
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne') ?_
    push_cast at e ⊢
    linear_combination e

/-- An analytic function vanishing at the origin grows in absolute value along small rays. -/
theorem eventually_re_conj_mul_deriv_nonneg {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) :
    ∀ᶠ T in 𝓝 0, 0 ≤ (conj (g T) * (T * deriv g T)).re := by
  by_cases htop : analyticOrderAt g 0 = ⊤
  · filter_upwards [analyticOrderAt_eq_top.1 htop] with T hT
    simp [hT]
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
  obtain ⟨h, han, hne, heq⟩ := hg.analyticOrderAt_eq_natCast.1 hk.symm
  simp only [sub_zero, smul_eq_mul] at heq
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun hk0 => hne (by
    have e := heq.self_of_nhds
    simp only [h0, hk0, pow_zero, one_mul] at e
    exact e.symm)
  have hpos : ∀ᶠ T in 𝓝 (0 : ℂ), 0 < (conj (h T) * ((k : ℂ) * h T + T * deriv h T)).re := by
    have hc : ContinuousAt (fun T => (conj (h T) * ((k : ℂ) * h T + T * deriv h T)).re) 0 :=
      Complex.continuous_re.continuousAt.comp ((Complex.continuous_conj.continuousAt.comp
        han.continuousAt).mul ((continuousAt_const.mul han.continuousAt).add
          (continuousAt_id.mul han.deriv.continuousAt)))
    refine hc.eventually (lt_mem_nhds ?_)
    have : 0 < Complex.normSq (h 0) := Complex.normSq_pos.2 hne
    simp only [Complex.normSq_apply] at this
    simp only [zero_mul, add_zero, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.natCast_re, Complex.natCast_im, sub_zero, zero_mul, Complex.mul_im, add_zero]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  filter_upwards [heq.eventually_nhds, hpos, han.eventually_analyticAt] with T hT hp hanT
  replace hT : g =ᶠ[𝓝 T] fun T => T ^ k * h T := hT
  have hd : T * deriv g T = T ^ k * ((k : ℂ) * h T + T * deriv h T) := by
    have hd' : HasDerivAt (fun T => T ^ k * h T) _ T :=
      (hasDerivAt_pow k T).mul hanT.differentiableAt.hasDerivAt
    rw [hT.deriv_eq, hd'.deriv]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring
  rw [hT.self_of_nhds, hd, map_mul,
    show conj (T ^ k) * conj (h T) * (T ^ k * ((k : ℂ) * h T + T * deriv h T)) =
      conj (T ^ k) * T ^ k * (conj (h T) * ((k : ℂ) * h T + T * deriv h T)) by ring,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_nonneg (sq_nonneg _) hp.le

namespace RootSystem

variable (S : RootSystem n)

/-- The laws hold on the disc and the roots grow along its rays. -/
structure IsTameRadius (δ : ℝ) : Prop extends S.IsRadius δ where
  centred : S.IsCentred
  grows : ∀ i, ∀ T ∈ ball (0 : ℂ) δ, 0 ≤ (conj (S.root i T) * (T * deriv (S.root i) T)).re

variable {S}

/-- A centred system has a disc with increasing distances. -/
theorem IsCentred.exists_isTameRadius (hc : S.IsCentred) : ∃ δ, S.IsTameRadius δ := by
  obtain ⟨δ, hδ⟩ := S.exists_isRadius
  obtain ⟨η, hη, hball⟩ := eventually_nhds_iff_ball.1 (eventually_all.2 fun i =>
    eventually_re_conj_mul_deriv_nonneg (S.analyticAt i) (hc i))
  exact ⟨min δ η, hδ.mono S (lt_min hδ.pos hη) (min_le_left _ _), hc,
    fun i T hT => hball T (ball_subset_ball (min_le_right _ _) hT) i⟩

variable (S)

/-- The square of the distance, with weight `l` on `y`. -/
def level (i : Fin n) (l θ ρ : ℝ) : ℝ :=
  (ρ ^ S.N) ^ 2 + l * ‖S.root i (S.param ρ θ)‖ ^ 2

variable {δ : ℝ}

/-- The parameter of a small radius lies in the ball. -/
theorem param_mem_ball {ρ : ℝ} (hρ : |ρ| < δ) (θ : ℝ) : S.param ρ θ ∈ ball (0 : ℂ) δ :=
  mem_ball_zero_iff.2 (by rwa [norm_param])

variable {S} (h : S.IsTameRadius δ)
include h

/-- A level function vanishes at the origin. -/
theorem IsTameRadius.level_zero (i : Fin n) (l θ : ℝ) : S.level i l θ 0 = 0 := by
  simp [level, param, h.centred i, zero_pow S.N_pos.ne']

/-- The roots are smooth inside a tame radius. -/
theorem IsTameRadius.contDiffAt_root {ρ : ℝ} (hρ : |ρ| < δ) (i : Fin n) (θ : ℝ) :
    ContDiffAt ℝ ∞ (S.root i) (S.param ρ θ) :=
  ((h.analyticOnNhd i _ (param_mem_ball S hρ θ)).contDiffAt (n := ∞)).restrict_scalars ℝ

/-- The level functions are smooth in time, angle and radius. -/
theorem IsTameRadius.contDiffAt_level {q : (ℝ × ℝ) × ℝ} (hq : |q.2| < δ) (i : Fin n)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => S.level i (c q.1.1) q.1.2 q.2) q := by
  have hp : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => S.param q.2 q.1.2) q :=
    (S.contDiff_param.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))).contDiffAt
  exact ((contDiffAt_snd.pow _).pow 2).add
    (((hc.comp (contDiff_fst.comp contDiff_fst)).contDiffAt).mul
      ((((h.contDiffAt_root hq i q.1.2).comp q hp)).norm_sq ℝ))

/-- The derivative of the level along a ray. -/
theorem IsTameRadius.hasDerivAt_level {ρ : ℝ} (hρ : 0 < ρ) (hρδ : ρ < δ) (i : Fin n)
    (l θ : ℝ) :
    HasDerivAt (S.level i l θ) (2 / ρ * (S.N * (ρ ^ S.N) ^ 2 +
      l * (conj (S.root i (S.param ρ θ)) *
        (S.param ρ θ * deriv (S.root i) (S.param ρ θ))).re)) ρ := by
  have hT : HasDerivAt (fun ρ : ℝ => S.param ρ θ) (Complex.exp (θ / S.N * Complex.I)) ρ := by
    unfold param
    simpa using ((hasDerivAt_id ρ).ofReal_comp).mul_const (Complex.exp (θ / S.N * Complex.I))
  have hA := ((h.analyticOnNhd i _ (param_mem_ball S (by rwa [abs_of_pos hρ]) θ)).differentiableAt
    ).hasDerivAt.comp ρ hT
  refine (((hasDerivAt_pow S.N ρ).pow 2).add ((hA.norm_sq).const_mul l)).congr_deriv ?_
  have hρ0 : ρ ^ (S.N - 1) = ρ ^ S.N / ρ := by
    rw [eq_div_iff hρ.ne', ← pow_succ, Nat.sub_add_cancel S.N_pos]
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  set A := S.root i (S.param ρ θ) with hAdef
  set B := deriv (S.root i) (S.param ρ θ)
  set u := Complex.exp (θ / S.N * Complex.I)
  have hinner : inner ℝ A (B * u) = (conj A * (B * u)).re := by
    rw [Complex.inner, mul_comm]
  have hre : (conj A * (S.param ρ θ * B)).re = ρ * (conj A * (B * u)).re := by
    rw [show conj A * (S.param ρ θ * B) = (ρ : ℂ) * (conj A * (B * u)) by
      rw [param]; ring, Complex.re_ofReal_mul]
  simp only [Function.comp_apply, ← hAdef, hinner, hre, hρ0]
  field_simp
  ring

/-- The level functions have positive radial derivative. -/
theorem IsTameRadius.deriv_level_pos {ρ : ℝ} (hρ : 0 < ρ) (hρδ : ρ < δ) (i : Fin n) {l : ℝ}
    (hl : 0 ≤ l) (θ : ℝ) : 0 < deriv (S.level i l θ) ρ := by
  rw [(h.hasDerivAt_level hρ hρδ i l θ).deriv]
  have h1 := mul_nonneg hl (h.grows i _ (param_mem_ball S (by rwa [abs_of_pos hρ]) θ))
  have h2 : 0 < (S.N : ℝ) * (ρ ^ S.N) ^ 2 := by
    have := S.N_pos
    positivity
  positivity

/-- The level functions grow strictly in the radius. -/
theorem IsTameRadius.strictMonoOn_level (i : Fin n) {l : ℝ} (hl : 0 ≤ l) (θ : ℝ) :
    StrictMonoOn (S.level i l θ) (Set.Ioo 0 δ) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun ρ hρ => (h.hasDerivAt_level hρ.1 hρ.2 i l θ).continuousAt.continuousWithinAt)
    fun ρ hρ => by
      rw [interior_Ioo] at hρ
      exact h.deriv_level_pos hρ.1 hρ.2 i hl θ

/-- Every small level is reached at some radius. -/
theorem IsTameRadius.exists_level_eq {r : ℝ} (hr : 0 < r) (hrδ : r < δ) (i : Fin n) {l : ℝ}
    (hl : 0 ≤ l) (θ : ℝ) : ∃ ρ ∈ Set.Ioc 0 r, S.level i l θ ρ = (r ^ S.N) ^ 2 := by
  have hcont : ContinuousOn (S.level i l θ) (Set.Icc 0 r) := fun ρ hρ => by
    refine ContinuousAt.continuousWithinAt ?_
    exact ((h.contDiffAt_level (q := ((l, θ), ρ)) (by rw [abs_of_nonneg hρ.1]; linarith [hρ.2]) i
      contDiff_id).continuousAt).comp (f := fun ρ : ℝ => ((l, θ), ρ))
      (continuousAt_const.prodMk continuousAt_id)
  have htop : (r ^ S.N) ^ 2 ≤ S.level i l θ r :=
    le_add_of_nonneg_right (mul_nonneg hl (sq_nonneg _))
  obtain ⟨ρ, hρ, e⟩ := intermediate_value_Icc hr.le hcont
    ⟨(h.level_zero i l θ).le.trans (sq_nonneg _), htop⟩
  refine ⟨ρ, ⟨hρ.1.lt_of_ne fun h0 => ?_, hρ.2⟩, e⟩
  rw [← h0, h.level_zero] at e
  exact absurd e.symm (by positivity)

omit h

open Classical in
variable (S) in
/-- The radius of the root `i` on the level, over the angle `θ` of `x`; `r` where there is none. -/
def levelRadius (i : Fin n) (l r θ : ℝ) : ℝ :=
  if e : ∃ ρ ∈ Set.Ioc 0 r, S.level i l θ ρ = (r ^ S.N) ^ 2 then e.choose else r

variable {r l : ℝ} (hr : 0 < r) (hrδ : r < δ) (hl : 0 ≤ l)
include h hr hrδ hl

/-- The level radius lies below the radius and has the given level. -/
theorem IsTameRadius.levelRadius_spec (i : Fin n) (θ : ℝ) :
    S.levelRadius i l r θ ∈ Set.Ioc 0 r ∧
      S.level i l θ (S.levelRadius i l r θ) = (r ^ S.N) ^ 2 := by
  have e := h.exists_level_eq hr hrδ i hl θ
  rw [levelRadius, dif_pos e]
  exact e.choose_spec

/-- The level radius is positive. -/
theorem IsTameRadius.levelRadius_pos (i : Fin n) (θ : ℝ) : 0 < S.levelRadius i l r θ :=
  (h.levelRadius_spec hr hrδ hl i θ).1.1

/-- The level radius lies inside the tame radius. -/
theorem IsTameRadius.levelRadius_lt (i : Fin n) (θ : ℝ) : S.levelRadius i l r θ < δ :=
  (h.levelRadius_spec hr hrδ hl i θ).1.2.trans_lt hrδ

/-- The level radius is the only radius of its level. -/
theorem IsTameRadius.eq_levelRadius (i : Fin n) (θ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 δ)
    (e : S.level i l θ ρ = (r ^ S.N) ^ 2) : ρ = S.levelRadius i l r θ :=
  (h.strictMonoOn_level i hl θ).injOn hρ
    ⟨h.levelRadius_pos hr hrδ hl i θ, h.levelRadius_lt hr hrδ hl i θ⟩
    (e.trans (h.levelRadius_spec hr hrδ hl i θ).2.symm)

omit hl

/-- At time zero the level radius is the radius. -/
theorem IsTameRadius.levelRadius_zero (i : Fin n) (θ : ℝ) : S.levelRadius i 0 r θ = r :=
  (h.eq_levelRadius hr hrδ le_rfl i θ ⟨hr, hrδ⟩ (by simp [level])).symm

/-- The radius is smooth in the weight and the angle. -/
theorem IsTameRadius.contDiff_levelRadius (i : Fin n) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc0 : ∀ u, 0 ≤ c u) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => S.levelRadius i (c p.1) r p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  set ρ₀ := S.levelRadius i (c p.1) r p.2 with hρ₀
  have hpos : 0 < ρ₀ := h.levelRadius_pos hr hrδ (hc0 _) i _
  have hlt : ρ₀ < δ := h.levelRadius_lt hr hrδ (hc0 _) i _
  set F : (ℝ × ℝ) × ℝ → ℝ := fun q => S.level i (c q.1.1) q.1.2 q.2 with hF
  have hd : ContDiffAt ℝ ∞ F (p, ρ₀) :=
    h.contDiffAt_level (q := (p, ρ₀)) (by rwa [abs_of_pos hpos]) i hc
  have hdiff : fderiv ℝ F (p, ρ₀) ∘L .inr ℝ (ℝ × ℝ) ℝ =
      (deriv (S.level i (c p.1) p.2) ρ₀) • ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext_ring ?_
    have h1 : HasDerivAt (fun ρ : ℝ => ((p, ρ) : (ℝ × ℝ) × ℝ)) (0, 1) ρ₀ :=
      (hasDerivAt_const ρ₀ p).prodMk (hasDerivAt_id ρ₀)
    have h2 := ((hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt ρ₀ h1).deriv.symm
    simpa [Function.comp_def, hF] using h2
  have hinv : (fderiv ℝ F (p, ρ₀) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    rw [hdiff]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 _ (h.deriv_level_pos hpos hlt i (hc0 p.1) p.2).ne'), ?_⟩
    ext
    simp
  have hsol := hd.contDiffAt_implicitFunction (by simp) hinv
  refine hsol.congr_of_eventuallyEq ?_
  have hval : hd.implicitFunction (by simp) hinv p = ρ₀ :=
    hd.implicitFunction_apply_self (by simp) hinv
  have hmem : ∀ᶠ q in 𝓝 p, hd.implicitFunction (by simp) hinv q ∈ Set.Ioo 0 δ :=
    hsol.continuousAt.eventually_mem (by rw [hval]; exact Ioo_mem_nhds hpos hlt)
  filter_upwards [hd.eventually_apply_implicitFunction (by simp) hinv, hmem] with q hq hqm
  refine (h.eq_levelRadius hr hrδ (hc0 _) i _ hqm ?_).symm
  simp only [hF] at hq
  rw [hq, hρ₀]
  exact (h.levelRadius_spec hr hrδ (hc0 _) i _).2

omit h hr hrδ

variable (S) in
/-- The roots on the level, divided by `r ^ N`. -/
def levelLoop (l r : ℝ) : Fin n → ℝ → ℂ :=
  fun i θ => S.root i (S.param (S.levelRadius i l r θ) θ) / ((r ^ S.N : ℝ) : ℂ)

include h hr hrδ

/-- The level loop lies on the level set. -/
theorem IsTameRadius.level_eq (hl : 0 ≤ l) (i : Fin n) (θ : ℝ) :
    (S.levelRadius i l r θ ^ S.N / r ^ S.N) ^ 2 + l * ‖S.levelLoop l r i θ‖ ^ 2 = 1 := by
  have e := (h.levelRadius_spec hr hrδ hl i θ).2
  rw [level] at e
  rw [levelLoop, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
    div_pow, mul_div_assoc', ← add_div, e, div_self (by positivity)]

/-- After a full turn the level radius is that of the next root. -/
theorem IsTameRadius.levelRadius_add_two_pi (hl : 0 ≤ l) (i : Fin n) (θ : ℝ) :
    S.levelRadius i l r (θ + 2 * Real.pi) = S.levelRadius (S.perm i) l r θ := by
  have hm := h.levelRadius_spec hr hrδ hl i (θ + 2 * Real.pi)
  refine h.eq_levelRadius hr hrδ hl _ _ ⟨hm.1.1, hm.1.2.trans_lt hrδ⟩ ?_
  rw [← hm.2, level, level, param_add_two_pi, h.shift]
  exact param_mem_ball S (by rw [abs_of_pos hm.1.1]; exact hm.1.2.trans_lt hrδ) θ

/-- The level loop is a loop of the permutation of the roots. -/
theorem IsTameRadius.isPlaneLoop_levelLoop (hl : 0 ≤ l) :
    IsPlaneLoop S.perm (S.levelLoop l r) where
  contDiff i := by
    have hρ : ContDiff ℝ ∞ fun θ => S.levelRadius i l r θ :=
      ContDiff.comp (g := fun p : ℝ × ℝ => S.levelRadius i l r p.2)
        (f := fun θ => ((0 : ℝ), θ))
        (h.contDiff_levelRadius hr hrδ i (c := fun _ => l) contDiff_const fun _ => hl)
        (contDiff_const.prodMk contDiff_id)
    refine ContDiff.div_const (contDiff_iff_contDiffAt.2 fun θ => ?_) _
    have hlt : |S.levelRadius i l r θ| < δ := by
      rw [abs_of_pos (h.levelRadius_pos hr hrδ hl i θ)]
      exact h.levelRadius_lt hr hrδ hl i θ
    have hp : ContDiff ℝ ∞ fun θ => S.param (S.levelRadius i l r θ) θ :=
      S.contDiff_param.comp (hρ.prodMk contDiff_id)
    exact ContDiffAt.comp (f := fun θ => S.param (S.levelRadius i l r θ) θ) θ
      (h.contDiffAt_root hlt i θ) hp.contDiffAt
  injective θ i j e := by
    have h1 := h.level_eq hr hrδ hl i θ
    have h2 := h.level_eq hr hrδ hl j θ
    rw [e] at h1
    have hpi := h.levelRadius_pos hr hrδ hl i θ
    have hpj := h.levelRadius_pos hr hrδ hl j θ
    have hsq : (S.levelRadius i l r θ ^ S.N / r ^ S.N) ^ 2 =
        (S.levelRadius j l r θ ^ S.N / r ^ S.N) ^ 2 := by linarith
    have hρ : S.levelRadius i l r θ = S.levelRadius j l r θ :=
      (pow_left_inj₀ hpi.le hpj.le S.N_pos.ne').1 ((div_left_inj' (by positivity)).1
        ((pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq))
    simp only [levelLoop, hρ, div_left_inj' (show ((r ^ S.N : ℝ) : ℂ) ≠ 0 by
      exact_mod_cast (pow_pos hr S.N).ne')] at e
    refine h.injective _ (param_mem_ball S ?_ θ) ?_ i j e
    · rw [abs_of_pos hpj]
      exact h.levelRadius_lt hr hrδ hl j θ
    · rw [← norm_ne_zero_iff, norm_param, abs_of_pos hpj]
      exact hpj.ne'
  shift i θ := by
    simp only [levelLoop, h.levelRadius_add_two_pi hr hrδ hl, param_add_two_pi]
    rw [h.shift]
    have hm := h.levelRadius_spec hr hrδ hl (S.perm i) θ
    exact param_mem_ball S (by rw [abs_of_pos hm.1.1]; exact hm.1.2.trans_lt hrδ) θ

/-- The points on the sphere form a loop homotopic to the loop over the cylinder. -/
theorem IsTameRadius.planeHomotopic_levelLoop :
    ∃ Y : Fin n → ℝ → ℂ, PlaneHomotopic S.perm (S.loop r) Y ∧
      PlaneHomotopic S.perm Y (S.levelLoop 1 r) := by
  refine ⟨S.levelLoop 0 r, ?_, fun u => S.levelLoop (Real.smoothTransition u) r, fun i => ?_,
    fun u _ => h.isPlaneLoop_levelLoop hr hrδ (Real.smoothTransition.nonneg u),
    by simp, by simp [Real.smoothTransition.one_of_one_le le_rfl]⟩
  · have e : S.levelLoop 0 r = fun i θ => (((r ^ S.N)⁻¹ : ℝ) : ℂ) * S.loop r i θ := by
      funext i θ
      rw [levelLoop, h.levelRadius_zero hr hrδ, loop, div_eq_inv_mul, ← Complex.ofReal_inv]
    rw [e]
    exact .scale (S.isPlaneLoop_loop h.toIsRadius hr hrδ) (by positivity)
  · have hρ := h.contDiff_levelRadius hr hrδ i Real.smoothTransition.contDiff
      Real.smoothTransition.nonneg
    refine ContDiff.div_const (contDiff_iff_contDiffAt.2 fun p => ?_) _
    have hm := h.levelRadius_spec hr hrδ (Real.smoothTransition.nonneg p.1) i p.2
    exact (h.contDiffAt_root (by rw [abs_of_pos hm.1.1]; exact hm.1.2.trans_lt hrδ) i p.2).comp p
      (S.contDiff_param.comp (hρ.prodMk contDiff_snd)).contDiffAt

/-- A braid of the small loops is the braid of the points on the sphere. -/
theorem IsTameRadius.hasPlaneBraid_levelLoop {β : Braid.BraidGroup n}
    (hβ : HasPlaneBraid S.perm (S.loop r) β) :
    HasPlaneBraid S.perm (S.levelLoop 1 r) β :=
  let ⟨_, h₁, h₂⟩ := h.planeHomotopic_levelLoop hr hrδ
  (hβ.of_homotopic h₁).of_homotopic h₂

end RootSystem

end SkeinStructure.PlaneCurve
