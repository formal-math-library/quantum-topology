import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Side
import Canon.Other.Proofs.Lemmas.Manifold.StdTriangle
import Canon.Other.Proofs.Lemmas.Topology.Plane.LogBranch
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Norm

/-!
# The boundary order of a triangle mapped into the disc

A continuous map of the triangle into the closed disc that sends exactly the vertices to the circle,
is injective inside with the sides kept apart from the inside, and preserves orientation at one
interior point, sends the vertices to points in anticlockwise order, unless to a single point. The
boundary winds once about the image of the interior point, and each side winds as the arc of the
circle avoiding the opposite vertex does, since the point can be slid to that vertex.
-/

noncomputable section

open Complex Set Filter
open scoped Topology Real ComplexConjugate

namespace Canon

/-- The argument seen from `w` grows by `δ` along the path `p` on the unit interval. -/
def IsSweep (p : ℝ → ℂ) (w δ : ℂ) : Prop :=
  ∃ θ : ℝ → ℂ, ContinuousOn θ (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, exp (θ s) = p s - w) ∧
    θ 1 - θ 0 = δ

/-- The sweep is unique. -/
lemma IsSweep.unique {p : ℝ → ℂ} {w δ ε : ℂ} (h : IsSweep p w δ) (h' : IsSweep p w ε) : δ = ε := by
  obtain ⟨θ, hθ, eθ, rfl⟩ := h
  obtain ⟨η, hη, eη, rfl⟩ := h'
  obtain ⟨n, hn, en⟩ := exists_int_sub_eq hθ hη fun s hs => (eθ s hs).trans (eη s hs).symm
  have h01 := isPreconnected_Icc.constant hn (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 (zero_le_one' ℝ))
  rw [en 0 (left_mem_Icc.2 zero_le_one), en 1 (right_mem_Icc.2 zero_le_one), h01]
  ring

/-- A continuous path avoiding a point has a sweep about it. -/
lemma exists_isSweep {p : ℝ → ℂ} {w : ℂ} (hp : ContinuousOn p (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, p s ≠ w) : ∃ δ, IsSweep p w δ := by
  obtain ⟨θ, hθ, eθ⟩ := hasLogOn_of_convex (convex_Icc (0 : ℝ) 1) (hp.sub continuousOn_const)
    fun s hs => sub_ne_zero.2 (h s hs)
  exact ⟨_, θ, hθ, eθ, rfl⟩

/-- The sweep of a moving point about a moving path varies continuously. -/
lemma exists_continuous_sweep {F : ℝ × ℝ → ℂ} {w : ℝ → ℂ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1)) (hw : ContinuousOn w (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, F (t, s) ≠ w t) :
    ∃ D : ℝ → ℂ, ContinuousOn D (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IsSweep (fun s => F (t, s)) (w t) (D t) := by
  obtain ⟨θ, hθ, eθ⟩ := hasLogOn_of_convex ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1))
    (hF.sub (hw.comp continuousOn_fst fun p hp => hp.1))
    fun p hp => sub_ne_zero.2 (h p.1 hp.1 p.2 hp.2)
  refine ⟨fun t => θ (t, 1) - θ (t, 0), ?_, fun t ht => ⟨fun s => θ (t, s), ?_, ?_, rfl⟩⟩
  · exact (hθ.comp (by fun_prop) fun t ht => ⟨ht, right_mem_Icc.2 zero_le_one⟩).sub
      (hθ.comp (by fun_prop) fun t ht => ⟨ht, left_mem_Icc.2 zero_le_one⟩)
  · exact hθ.comp (by fun_prop) fun s hs => ⟨ht, hs⟩
  · exact fun s hs => eθ (t, s) ⟨ht, hs⟩

/-- A continuous function with values in the multiples of `2πi` is constant on the interval. -/
lemma eq_of_mem_multiples {D : ℝ → ℂ} (hD : ContinuousOn D (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, D t = n * (2 * π * I)) : D 0 = D 1 := by
  obtain ⟨n, hn, en⟩ := exists_int_sub_eq (θ := D) (η := fun _ => (0 : ℂ)) hD continuousOn_const
    fun t ht => by
      obtain ⟨m, hm⟩ := h t ht
      rw [hm, exp_zero]
      exact exp_int_mul_two_pi_mul_I m
  rw [en 0 (left_mem_Icc.2 zero_le_one), en 1 (right_mem_Icc.2 zero_le_one),
    isPreconnected_Icc.constant hn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 (zero_le_one' ℝ))]

/-- Seen from a point of the unit circle, a path in the closed disc sweeps the change of the
principal argument. -/
lemma isSweep_of_norm_eq_one {p : ℝ → ℂ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hp : ContinuousOn p (Icc 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ‖p s‖ ≤ 1) (hne : ∀ s ∈ Icc (0 : ℝ) 1, p s ≠ ζ) :
    IsSweep p ζ (log (1 - p 1 * conj ζ) - log (1 - p 0 * conj ζ)) := by
  have hζ' : ζ * conj ζ = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hζ]; simp
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - p s * conj ζ ∈ slitPlane := fun s hs => by
    have hn : ‖p s * conj ζ‖ ≤ 1 := by rw [norm_mul, norm_conj, hζ, mul_one]; exact hd s hs
    have hne' : p s * conj ζ ≠ 1 := fun e => hne s hs (by
      calc p s = p s * (ζ * conj ζ) := by rw [hζ', mul_one]
        _ = (p s * conj ζ) * ζ := by ring
        _ = ζ := by rw [e, one_mul])
    generalize p s * conj ζ = u at hn hne'
    rw [mem_slitPlane_iff, sub_re, sub_im, one_re, one_im, zero_sub, neg_ne_zero]
    rcases eq_or_ne u.im 0 with hi | hi
    · refine .inl (sub_pos.2 (lt_of_le_of_ne ((re_le_norm u).trans hn) fun hr => hne' ?_))
      exact Complex.ext (by simpa using hr) (by simpa using hi)
    · exact .inr hi
  refine ⟨fun s => log (1 - p s * conj ζ) + log (-ζ), ?_, fun s hs => ?_, by ring⟩
  · exact ((continuousOn_const.sub (hp.mul continuousOn_const)).clog hmem).add continuousOn_const
  · rw [exp_add, exp_log (slitPlane_ne_zero (hmem s hs)),
      exp_log (neg_ne_zero.2 (norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)))]
    linear_combination p s * hζ'

/-- Two paths in the disc with the same ends sweep the same about a point which can be slid off
both to a point of the circle that neither meets. -/
lemma isSweep_congr_of_slide {p q : ℝ → ℂ} {κ : ℝ → ℂ} (hp : ContinuousOn p (Icc 0 1))
    (hq : ContinuousOn q (Icc 0 1)) (h₀ : p 0 = q 0) (h₁ : p 1 = q 1)
    (hpd : ∀ s ∈ Icc (0 : ℝ) 1, ‖p s‖ ≤ 1) (hqd : ∀ s ∈ Icc (0 : ℝ) 1, ‖q s‖ ≤ 1)
    (hκ : ContinuousOn κ (Icc 0 1)) (hκ₁ : ‖κ 1‖ = 1)
    (hpκ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, p s ≠ κ t)
    (hqκ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, q s ≠ κ t)
    {δ ε : ℂ} (hδ : IsSweep p (κ 0) δ) (hε : IsSweep q (κ 0) ε) : δ = ε := by
  obtain ⟨P, hP, eP⟩ := exists_continuous_sweep (F := fun x => p x.2)
    (hp.comp continuousOn_snd fun _ hx => hx.2) hκ hpκ
  obtain ⟨Q, hQ, eQ⟩ := exists_continuous_sweep (F := fun x => q x.2)
    (hq.comp continuousOn_snd fun _ hx => hx.2) hκ hqκ
  have z₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, (P - Q) t = n * (2 * π * I) := by
    intro t ht
    obtain ⟨θ, -, eθ, hθ⟩ := eP t ht
    obtain ⟨η, -, eη, hη⟩ := eQ t ht
    have e : exp (P t) = exp (Q t) := by
      rw [← hθ, ← hη, exp_sub, exp_sub, eθ 1 z₁, eθ 0 z₀, eη 1 z₁, eη 0 z₀]
      simp only [h₀, h₁]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e
    exact ⟨n, by rw [Pi.sub_apply, hn]; ring⟩
  have key := eq_of_mem_multiples (hP.sub hQ) hint
  have e₁ := (eP 1 z₁).unique (isSweep_of_norm_eq_one hκ₁ hp hpd fun s hs => hpκ 1 z₁ s hs)
  have e₂ := (eQ 1 z₁).unique (isSweep_of_norm_eq_one hκ₁ hq hqd fun s hs => hqκ 1 z₁ s hs)
  rw [Pi.sub_apply, Pi.sub_apply, e₁, e₂, h₀, h₁, sub_self] at key
  rw [hδ.unique (eP 0 z₀), hε.unique (eQ 0 z₀)]
  exact sub_eq_zero.1 key

/-- The arc of the unit circle of opening `ψ` from the angle `φ` on. -/
def circleArc (φ ψ : ℝ) (s : ℝ) : ℂ := exp ((φ + s * ψ : ℝ) * I)

lemma continuous_circleArc (φ ψ : ℝ) : Continuous (circleArc φ ψ) := by
  unfold circleArc; fun_prop

lemma norm_circleArc (φ ψ s : ℝ) : ‖circleArc φ ψ s‖ = 1 := norm_exp_ofReal_mul_I _

/-- A closed chain of three arcs sweeps the sum of their openings about any point of the open
disc. -/
lemma sweep_circleArcs {φ ψ : Fin 3 → ℝ}
    (hc : ∀ k, circleArc (φ k) (ψ k) 1 = circleArc (φ (k + 1)) (ψ (k + 1)) 0)
    {w : ℂ} (hw : ‖w‖ < 1) {δ : Fin 3 → ℂ} (hδ : ∀ k, IsSweep (circleArc (φ k) (ψ k)) w (δ k)) :
    δ 0 + δ 1 + δ 2 = ((ψ 0 + ψ 1 + ψ 2 : ℝ) : ℂ) * I := by
  have hoff : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      circleArc (φ k) (ψ k) s ≠ (t : ℂ) * w := fun k t ht s _ e => by
    have := congrArg norm e
    rw [norm_circleArc, norm_mul, norm_real, Real.norm_of_nonneg ht.1] at this
    nlinarith [norm_nonneg w, ht.2]
  have hD : ∀ k, ∃ D : ℝ → ℂ, ContinuousOn D (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      IsSweep (fun s => circleArc (φ k) (ψ k) s) ((t : ℂ) * w) (D t) := fun k =>
    exists_continuous_sweep (F := fun x => circleArc (φ k) (ψ k) x.2)
      ((continuous_circleArc _ _).comp continuous_snd).continuousOn (by fun_prop) (hoff k)
  choose D hDc hDs using hD
  have z₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, (D 0 + D 1 + D 2) t = n * (2 * π * I) := by
    intro t ht
    have e : exp ((D 0 + D 1 + D 2) t) = 1 := by
      have h : ∀ k, exp (D k t) = (circleArc (φ (k + 1)) (ψ (k + 1)) 0 - t * w) /
          (circleArc (φ k) (ψ k) 0 - t * w) := fun k => by
        obtain ⟨θ, -, eθ, hθ⟩ := hDs k t ht
        rw [← hθ, exp_sub, eθ 1 z₁, eθ 0 z₀, ← hc k]
      simp only [Pi.add_apply, exp_add, h, show (0 : Fin 3) + 1 = 1 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
      have hne : ∀ k, circleArc (φ k) (ψ k) 0 - t * w ≠ 0 := fun k =>
        sub_ne_zero.2 (hoff k t ht 0 z₀)
      field_simp [hne 0, hne 1, hne 2]
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 e
    exact ⟨n, hn⟩
  have key := eq_of_mem_multiples (((hDc 0).add (hDc 1)).add (hDc 2)) hint
  have e₁ : ∀ k, D k 1 = δ k := fun k => by
    have := hDs k 1 z₁
    simp only [ofReal_one, one_mul] at this
    exact this.unique (hδ k)
  have e₀ : ∀ k, D k 0 = (ψ k : ℂ) * I := fun k => by
    refine (hDs k 0 z₀).unique ⟨fun s => ((φ k + s * ψ k : ℝ) : ℂ) * I, by fun_prop,
      fun s _ => by simp [circleArc], ?_⟩
    push_cast; ring
  simp only [Pi.add_apply, e₀, e₁] at key
  rw [← key]; push_cast; ring

/-- The arc between two points of the circle whose opening is less than a turn avoids a third
point whose angle is outside it. -/
lemma circleArc_ne {φ ψ γ s : ℝ} (hlo : -(2 * π) < s * ψ - γ)
    (hhi : s * ψ - γ < 2 * π) (hne : s * ψ ≠ γ) : circleArc φ ψ s ≠ exp ((φ + γ : ℝ) * I) := by
  intro e
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e
  have h : s * ψ - γ = n * (2 * π) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  rw [h] at hlo hhi
  have hn₁ : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hn₂ : -1 < (n : ℝ) := by nlinarith [Real.pi_pos]
  obtain rfl : n = 0 := by
    have a : n < 1 := by exact_mod_cast hn₁
    have b : -1 < n := by exact_mod_cast hn₂
    omega
  simp at h
  exact hne (sub_eq_zero.1 h)

/-- Points of the circle have an angle in a given interval of length `2π`. -/
lemma exists_angle_from {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) :
    ∃ α : ℝ, 0 ≤ α ∧ α < 2 * π ∧ exp ((arg A + α : ℝ) * I) = B := by
  have hAe : exp ((arg A : ℝ) * I) = A := by
    have := norm_mul_exp_arg_mul_I A; rwa [hA, ofReal_one, one_mul] at this
  have hBe : exp ((arg B : ℝ) * I) = B := by
    have := norm_mul_exp_arg_mul_I B; rwa [hB, ofReal_one, one_mul] at this
  rcases le_or_gt (arg A) (arg B) with h | h
  · refine ⟨arg B - arg A, by linarith, by linarith [neg_pi_lt_arg A, arg_le_pi B], ?_⟩
    simpa using hBe
  · refine ⟨arg B - arg A + 2 * π, by linarith [neg_pi_lt_arg B, arg_le_pi A], by linarith, ?_⟩
    push_cast
    rw [show ((arg A : ℂ) + ((arg B : ℂ) - arg A + 2 * π)) * I = arg B * I + 2 * π * I by ring,
      exp_add, hBe, exp_two_pi_mul_I, mul_one]

/-- The doubled signed area of three points of the circle in their angles. -/
lemma area_circle (φ α β : ℝ) :
    (conj (exp ((φ + α : ℝ) * I) - exp (φ * I)) * (exp ((φ + β : ℝ) * I) - exp (φ * I))).im =
      4 * Real.sin ((β - α) / 2) * Real.sin (α / 2) * Real.sin (β / 2) := by
  simp only [mul_im, map_sub, sub_re, sub_im, conj_re, conj_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im]
  have e₁ : ∀ x : ℝ, Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := fun x => by
    rw [← Real.sin_two_mul]; ring_nf
  have e₂ : ∀ x : ℝ, Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := fun x => by
    have := Real.cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [Real.cos_add, Real.sin_add, Real.cos_add, Real.sin_add, e₁ α, e₂ α, e₁ β, e₂ β,
    show (β - α) / 2 = β / 2 - α / 2 by ring, Real.sin_sub]
  have hφ := Real.sin_sq_add_cos_sq φ
  linear_combination (4 * Real.sin (α / 2) * Real.sin (β / 2) *
    (Real.sin (β / 2) * Real.cos (α / 2) - Real.cos (β / 2) * Real.sin (α / 2))) * hφ

/-- Three sides in the closed disc between three points of the circle that wind once about a
point, which can be slid to each point without meeting the side opposite, give the points in
anticlockwise order. -/
theorem area_pos_of_sweep {P : Fin 3 → ℂ} (hP : ∀ k, ‖P k‖ = 1)
    (hdist : Function.Injective P) {p : Fin 3 → ℝ → ℂ} (hp : ∀ k, ContinuousOn (p k) (Icc 0 1))
    (hp₀ : ∀ k, p k 0 = P k) (hp₁ : ∀ k, p k 1 = P (k + 1))
    (hpd : ∀ k, ∀ s ∈ Ioo (0 : ℝ) 1, ‖p k s‖ < 1) {w : ℂ} (hw : ‖w‖ < 1) {κ : Fin 3 → ℝ → ℂ}
    (hκ : ∀ k, ContinuousOn (κ k) (Icc 0 1)) (hκ₀ : ∀ k, κ k 0 = w)
    (hκ₁ : ∀ k, κ k 1 = P (k + 2)) (hκd : ∀ k, ∀ t ∈ Ico (0 : ℝ) 1, ‖κ k t‖ < 1)
    (hoff : ∀ k l, ∀ t ∈ Ico (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, p k s ≠ κ l t)
    {δ : Fin 3 → ℂ} (hδ : ∀ k, IsSweep (p k) w (δ k)) (hsum : δ 0 + δ 1 + δ 2 = 2 * π * I) :
    0 < (conj (P 1 - P 0) * (P 2 - P 0)).im := by
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = arg (P 0) := ⟨_, rfl⟩
  obtain ⟨α, hα₀, hα₁, hα⟩ := exists_angle_from (hP 0) (hP 1)
  obtain ⟨β, hβ₀, hβ₁, hβ⟩ := exists_angle_from (hP 0) (hP 2)
  rw [← hφ] at hα hβ
  have h0 : exp ((φ : ℝ) * I) = P 0 := by
    have := norm_mul_exp_arg_mul_I (P 0); rwa [hP 0, ofReal_one, one_mul, ← hφ] at this
  have pd : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖p k s‖ ≤ 1 := fun k s hs => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
    exacts [(hp₀ k).symm ▸ (hP k).le, (hp₁ k).symm ▸ (hP _).le, (hpd k s h).le]
  have hcase : ∀ k : Fin 3, P (k + 2) ≠ P k ∧ P (k + 2) ≠ P (k + 1) := fun k =>
    ⟨hdist.ne ((show ∀ j : Fin 3, j + 2 ≠ j by decide) k),
      hdist.ne ((show ∀ j : Fin 3, j + 2 ≠ j + 1 by decide) k)⟩
  -- openings of arcs avoiding the opposite vertices make one turn
  have key : ∀ ψ : Fin 3 → ℝ,
      (∀ k, circleArc (![φ, φ + α, φ + β] k) (ψ k) 1 = P (k + 1)) →
      (∀ k, ∀ s ∈ Icc (0 : ℝ) 1, circleArc (![φ, φ + α, φ + β] k) (ψ k) s ≠ P (k + 2)) →
      ψ 0 + ψ 1 + ψ 2 = 2 * π := by
    intro ψ h1 hav
    have hs₀ : ∀ k, circleArc (![φ, φ + α, φ + β] k) (ψ k) 0 = P k := by
      intro k
      fin_cases k <;> simp [circleArc, h0, ← hα, ← hβ]
    obtain ⟨ε, hε⟩ : ∃ ε : Fin 3 → ℂ,
        ∀ k, IsSweep (circleArc (![φ, φ + α, φ + β] k) (ψ k)) w (ε k) := by
      refine Classical.skolem.1 fun k => exists_isSweep (continuous_circleArc _ _).continuousOn ?_
      intro s _ e
      exact absurd (congrArg norm e) (by rw [norm_circleArc]; exact hw.ne')
    have hsum' := sweep_circleArcs (fun k => (h1 k).trans (hs₀ (k + 1)).symm) hw hε
    suffices heq : ∀ k, δ k = ε k by
      rw [← heq, ← heq, ← heq, hsum] at hsum'
      have := congrArg Complex.im hsum'
      simp at this
      linarith
    intro k
    have hc := hcase k
    refine isSweep_congr_of_slide (κ := κ k) (hp k) (continuous_circleArc _ _).continuousOn
      ((hp₀ k).trans (hs₀ k).symm) ((hp₁ k).trans (h1 k).symm) (pd k)
      (fun s _ => (norm_circleArc _ _ s).le) (hκ k) (by rw [hκ₁, hP]) ?_ ?_
      (by rw [hκ₀]; exact hδ k) (by rw [hκ₀]; exact hε k)
    · intro t ht s hs
      rcases ht.2.eq_or_lt with rfl | ht'
      · rw [hκ₁]
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
        · rw [hp₀]; exact hc.1.symm
        · rw [hp₁]; exact hc.2.symm
        · exact fun e => absurd (congrArg norm e) (by rw [hP]; exact (hpd k s h).ne)
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
        · exact fun e => absurd (congrArg norm e)
            (by rw [hp₀, hP]; exact (hκd k t ⟨ht.1, ht'⟩).ne')
        · exact fun e => absurd (congrArg norm e)
            (by rw [hp₁, hP]; exact (hκd k t ⟨ht.1, ht'⟩).ne')
        · exact hoff k k t ⟨ht.1, ht'⟩ s h
    · intro t ht s hs
      rcases ht.2.eq_or_lt with rfl | ht'
      · rw [hκ₁]
        exact hav k s hs
      · exact fun e => absurd (congrArg norm e)
          (by rw [norm_circleArc]; exact (hκd k t ⟨ht.1, ht'⟩).ne')
  have hpi := Real.pi_pos
  have e2π : ∀ x : ℝ, exp (((x + 2 * π : ℝ) : ℂ) * I) = exp ((x : ℂ) * I) := fun x => by
    push_cast; rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
  have hα₀' : 0 < α := hα₀.lt_of_ne fun e => hdist.ne (show (1 : Fin 3) ≠ 0 by decide)
    (by rw [← hα, ← h0, ← e, add_zero])
  have hβ₀' : 0 < β := hβ₀.lt_of_ne fun e => hdist.ne (show (2 : Fin 3) ≠ 0 by decide)
    (by rw [← hβ, ← h0, ← e, add_zero])
  have hab : α ≠ β := fun e => hdist.ne (show (1 : Fin 3) ≠ 2 by decide)
    (by rw [← hα, ← hβ, e])
  have hlt : α < β := by
    by_contra hn
    have hgt : β < α := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm hab)
    have := key ![α - 2 * π, β - α, -β]
      (fun k => by
        fin_cases k
        · simp only [circleArc, Matrix.cons_val_zero, one_mul, Fin.zero_eta]
          rw [show (0 : Fin 3) + 1 = 1 from rfl, ← hα, ← e2π (φ + (α - 2 * π))]; ring_nf
        · simp [circleArc, ← hβ]
        · simp [circleArc, ← h0])
      (fun k s hs => by
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, show (0 : Fin 3) + 2 = 2 from rfl,
          show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
        · rw [← hβ, show φ + β = φ + (β - 2 * π) + 2 * π by ring, e2π]
          exact circleArc_ne (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1, hs.2])
            (by nlinarith [hs.1, hs.2])
        · rw [← h0, ← e2π φ, show φ + 2 * π = φ + α + (2 * π - α) by ring]
          exact circleArc_ne (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1, hs.2])
            (by nlinarith [hs.1, hs.2])
        · rw [← hα, show φ + α = φ + β + (α - β) by ring]
          exact circleArc_ne (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1, hs.2])
            (by nlinarith [hs.1, hs.2]))
    simp at this
    linarith
  rw [← hα, ← hβ, ← h0, area_circle]
  have hs : ∀ x : ℝ, 0 < x → x < 2 * π → 0 < Real.sin (x / 2) := fun x a b =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  exact mul_pos (mul_pos (mul_pos four_pos (hs _ (by linarith) (by linarith)))
    (hs α hα₀' hα₁)) (hs β hβ₀' hβ₁)

/-- A segment from `u` to `v`, seen from the origin on its left, sweeps the angle of `v / u`. -/
lemma isSweep_segment {u v : ℂ} (h : 0 < (conj u * v).im) :
    IsSweep (fun s => (1 - s : ℝ) * u + (s : ℂ) * v) 0 (log (v / u)) ∧
      0 < (log (v / u)).im ∧ (log (v / u)).im < π := by
  have hu : u ≠ 0 := by rintro rfl; simp at h
  have hm : 0 < (v / u).im := by
    have hn : 0 < normSq u := normSq_pos.2 hu
    have hd : v / u = conj u * v / (normSq u : ℂ) := by
      rw [normSq_eq_conj_mul_self, mul_div_mul_left]
      simpa using hu
    rw [hd, div_ofReal_im]
    exact div_pos h hn
  refine ⟨?_, ?_⟩
  · have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s : ℝ) + (s : ℂ) * (v / u) ∈ slitPlane := fun s hs => by
      rcases hs.1.eq_or_lt with rfl | h0
      · simp [mem_slitPlane_iff]
      · refine mem_slitPlane_iff.2 (.inr ?_)
        simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_add, zero_mul, add_zero]
        exact (mul_pos h0 hm).ne'
    refine ⟨fun s => log ((1 - s : ℝ) + (s : ℂ) * (v / u)) + log u, ?_, fun s hs => ?_, ?_⟩
    · exact (ContinuousOn.clog (by fun_prop) hmem).add continuousOn_const
    · rw [exp_add, exp_log (slitPlane_ne_zero (hmem s hs)), exp_log hu, sub_zero, add_mul,
        mul_assoc, div_mul_cancel₀ _ hu]
    · simp
  · have hne : v / u ≠ 0 := fun e => by rw [e] at hm; simp at hm
    rw [log_im]
    refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hm.le) fun e => ?_,
      lt_of_le_of_ne (arg_le_pi _) fun e => ?_⟩
    · exact hm.ne' ((arg_eq_zero_iff.1 e.symm).2)
    · exact hm.ne' ((arg_eq_pi_iff.1 e).2)

/-- A map of the triangle into the closed disc that sends only the vertices to the circle, is
injective inside and keeps the sides off the inside, and preserves orientation at an interior
point, sends the vertices to points in anticlockwise order. -/
theorem area_pos_of_triangle_map {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : ContinuousOn g stdTriangle) (hv : ∀ k, ‖g (stdTriangleVertex k)‖ = 1)
    (hdist : Function.Injective fun k => g (stdTriangleVertex k))
    (hball : ∀ z ∈ stdTriangleInterior, ‖g z‖ < 1)
    (hside : ∀ k, ∀ z ∈ stdTriangleSide k, ‖g z‖ < 1)
    (hinj : InjOn g stdTriangleInterior)
    (hsep : ∀ z ∈ stdTriangleInterior, ∀ k, ∀ y ∈ stdTriangleSide k, g z ≠ g y)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ stdTriangleInterior)
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ} (hL : HasFDerivAt g L z₀)
    (hLpos : 0 < (conj (L (EuclideanSpace.single 0 1)) * L (EuclideanSpace.single 1 1)).im) :
    0 < (conj (g (stdTriangleVertex 1) - g (stdTriangleVertex 0)) *
      (g (stdTriangleVertex 2) - g (stdTriangleVertex 0))).im := by
  obtain ⟨a₀, a₁, a₂⟩ := id hz₀
  have hsidem : ∀ k, ∀ s ∈ Ioo (0 : ℝ) 1, sidePath k s ∈ stdTriangleSide k := fun k s hs =>
    sidePath_image k ▸ mem_image_of_mem _ hs
  -- segments from the point to the side lie inside before their end
  have hmid : ∀ r ∈ Ico (0 : ℝ) 1, ∀ z ∈ stdTriangle, z₀ + r • (z - z₀) ∈ stdTriangleInterior := by
    rintro r ⟨hr₀, hr₁⟩ z ⟨b₀, b₁, b₂⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp <;>
      nlinarith [mul_pos (sub_pos.2 hr₁) a₀, mul_pos (sub_pos.2 hr₁) a₁,
        mul_pos (sub_pos.2 hr₁) (sub_pos.2 a₂), mul_nonneg hr₀ b₀, mul_nonneg hr₀ b₁,
        mul_nonneg hr₀ (sub_nonneg.2 b₂)]
  have hend : ∀ k, g (sidePath k 0) = g (stdTriangleVertex k) ∧
      g (sidePath k 1) = g (stdTriangleVertex (k + 1)) := fun k => by simp [sidePath]
  let v : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) := fun k s => sidePath k s - z₀
  have hv0 : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, v k s ≠ 0 := fun k s hs e => by
    have e' : sidePath k s = z₀ := sub_eq_zero.1 e
    have e₀ := congrArg (fun z => z 0) e'
    have e₁ := congrArg (fun z => z 1) e'
    fin_cases k <;> simp [sidePath, stdTriangleVertex, Fin.add_def] at e₀ e₁ <;>
      nlinarith [hs.1, hs.2]
  let F : Fin 3 → ℝ × ℝ → ℂ := fun k x =>
    if x.1 = 0 then L (v k x.2) else (x.1⁻¹ : ℝ) • (g (z₀ + x.1 • v k x.2) - g z₀)
  have hFc : ∀ k, ContinuousOn (F k) (Icc 0 1 ×ˢ Icc 0 1) := by
    intro k
    have hvc : Continuous (v k) := (continuous_sidePath k).sub continuous_const
    have hin : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, z₀ + x.1 • v k x.2 ∈ stdTriangle := by
      rintro ⟨r, s⟩ ⟨hr, hs⟩
      obtain ⟨b₀, b₁, b₂⟩ := sidePath_mem_stdTriangle k hs
      refine ⟨?_, ?_, ?_⟩ <;> simp [v] <;>
        nlinarith [mul_nonneg (sub_nonneg.2 hr.2) a₀.le, mul_nonneg (sub_nonneg.2 hr.2) a₁.le,
          mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 a₂.le), mul_nonneg hr.1 b₀,
          mul_nonneg hr.1 b₁, mul_nonneg hr.1 (sub_nonneg.2 b₂)]
    rintro ⟨r, s⟩ hx
    rcases eq_or_ne r 0 with rfl | hr
    · -- the difference quotients tend to the derivative, uniformly on the side
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
        hvc.continuousOn
      have hlin : ContinuousWithinAt (fun x : ℝ × ℝ => L (v k x.2)) (Icc 0 1 ×ˢ Icc 0 1) (0, s) :=
        (L.continuous.comp (hvc.comp continuous_snd)).continuousWithinAt
      suffices herr : Tendsto (fun x => F k x - L (v k x.2))
          (𝓝[Icc 0 1 ×ˢ Icc 0 1] (0, s)) (𝓝 0) by
        have := herr.add hlin.tendsto
        simpa [ContinuousWithinAt, F] using this
      have h1 : (0 : ℝ) < |C| + 1 := by positivity
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
        (hL.isLittleO.bound (div_pos hε h1))
      have hnear : ∀ᶠ x : ℝ × ℝ in 𝓝[Icc 0 1 ×ˢ Icc 0 1] (0, s), |x.1| < δ / (|C| + 1) :=
        nhdsWithin_le_nhds ((continuous_fst.abs).continuousAt.eventually_lt continuousAt_const
          (by simpa using div_pos hδ h1))
      filter_upwards [hnear, self_mem_nhdsWithin] with ⟨r, u⟩ hr' hx'
      simp only [F, dist_zero_right]
      split_ifs with h
      · simpa using hε
      have hvb : ‖v k u‖ ≤ |C| := (hC u hx'.2).trans (le_abs_self C)
      have hsmall : dist (z₀ + r • v k u) z₀ < δ := by
        rw [dist_self_add_left, norm_smul, Real.norm_eq_abs]
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hvb (abs_nonneg r)) ?_
        rw [lt_div_iff₀ h1] at hr'
        nlinarith [abs_nonneg r]
      have hb := hδ' hsmall
      simp only [add_sub_cancel_left, map_smul] at hb
      have hsplit : r⁻¹ • (g (z₀ + r • v k u) - g z₀) - L (v k u) =
          r⁻¹ • (g (z₀ + r • v k u) - g z₀ - r • L (v k u)) := by
        rw [smul_sub (r⁻¹) (g (z₀ + r • v k u) - g z₀), inv_smul_smul₀ h]
      rw [hsplit, norm_smul, Real.norm_eq_abs, abs_inv]
      calc |r|⁻¹ * ‖g (z₀ + r • v k u) - g z₀ - r • L (v k u)‖
          ≤ |r|⁻¹ * (ε / (|C| + 1) * (|r| * |C|)) := by
            refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
            rw [norm_smul, Real.norm_eq_abs]
            gcongr
        _ = ε * (|C| / (|C| + 1)) := by field_simp [abs_ne_zero.2 h]
        _ < ε := mul_lt_of_lt_one_right hε ((div_lt_one h1).2 (by linarith))
    · have hev : F k =ᶠ[𝓝[Icc 0 1 ×ˢ Icc 0 1] (r, s)]
          fun x => (x.1⁻¹ : ℝ) • (g (z₀ + x.1 • v k x.2) - g z₀) := by
        filter_upwards [nhdsWithin_le_nhds ((isOpen_ne.preimage continuous_fst).mem_nhds hr)]
          with x hx
        simp only [F, if_neg (show x.1 ≠ 0 from hx)]
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (by simp only [F, if_neg hr])
      refine (continuousWithinAt_fst.inv₀ hr).smul (ContinuousWithinAt.sub ?_
        continuousWithinAt_const)
      exact (hg _ (hin _ hx)).comp (f := fun x : ℝ × ℝ => z₀ + x.1 • v k x.2)
        (by fun_prop) fun x hx => hin x hx
  have hdet : ∀ u w, (conj (L u) * L w).im = (u 0 * w 1 - u 1 * w 0) *
      (conj (L (EuclideanSpace.single 0 1)) * L (EuclideanSpace.single 1 1)).im := by
    intro u w
    have e : ∀ u : EuclideanSpace ℝ (Fin 2), L u =
        u 0 • L (EuclideanSpace.single 0 1) + u 1 • L (EuclideanSpace.single 1 1) := fun u => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext i; fin_cases i <;> simp
    rw [e u, e w]
    simp only [map_add, real_smul, map_mul, conj_ofReal, mul_im, add_re, add_im, mul_re,
      ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  have hL0 : ∀ u, L u = 0 → u = 0 := fun u hu => by
    have h1 := hdet u (EuclideanSpace.single 1 1)
    have h2 := hdet (EuclideanSpace.single 0 1) u
    rw [hu, map_zero, zero_mul, zero_im] at h1
    rw [hu, mul_zero, zero_im] at h2
    have g1 := (mul_eq_zero.1 h1.symm).resolve_right hLpos.ne'
    have g2 := (mul_eq_zero.1 h2.symm).resolve_right hLpos.ne'
    simp at g1 g2
    ext i; fin_cases i <;> simp [g1, g2]
  have hF0 : ∀ k, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, F k (r, s) ≠ (0 : ℂ) := by
    intro k r hr s hs
    simp only [F]
    split_ifs with h
    · exact fun e => hv0 k s hs (hL0 _ e)
    rw [smul_ne_zero_iff]
    refine ⟨inv_ne_zero h, sub_ne_zero.2 fun e => ?_⟩
    rcases hr.2.eq_or_lt with rfl | hr'
    · rw [one_smul, add_sub_cancel] at e
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
      · exact (hball _ hz₀).ne (by rw [← e, (hend k).1, hv])
      · exact (hball _ hz₀).ne (by rw [← e, (hend k).2, hv])
      · exact hsep _ hz₀ k _ (hsidem k s hs') e.symm
    · have := hinj (hmid r ⟨hr.1, hr'⟩ _ (sidePath_mem_stdTriangle k hs)) hz₀ e
      rw [add_eq_left, smul_eq_zero] at this
      exact this.elim h (hv0 k s hs)
  choose D hDc hDs using fun k => exists_continuous_sweep (F := F k) (w := fun _ => (0 : ℂ))
    (hFc k) continuousOn_const (hF0 k)
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hint : ∀ r ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, (D 0 + D 1 + D 2) r = n * (2 * π * I) := by
    intro r hr
    have h : ∀ k, exp (D k r) = F k (r, 1) / F k (r, 0) := fun k => by
      obtain ⟨θ, -, eθ, hθ⟩ := hDs k r hr
      rw [← hθ, exp_sub, eθ 1 z1, eθ 0 z0, sub_zero, sub_zero]
    have hglue : ∀ k, F k (r, 1) = F (k + 1) (r, 0) := fun k => by
      have : v k 1 = v (k + 1) 0 := by simp [v, sidePath]
      simp only [F, this]
    have e : exp ((D 0 + D 1 + D 2) r) = 1 := by
      simp only [Pi.add_apply, exp_add, h, hglue, show (0 : Fin 3) + 1 = 1 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
      field_simp [hF0 0 r hr 0 z0, hF0 1 r hr 0 z0, hF0 2 r hr 0 z0]
    exact exp_eq_one_iff.1 e
  have key := eq_of_mem_multiples (((hDc 0).add (hDc 1)).add (hDc 2)) hint
  have hsum0 : (D 0 + D 1 + D 2) 0 = 2 * π * I := by
    have hpos : ∀ k, 0 < (conj (L (v k 0)) * L (v k 1)).im := fun k => by
      rw [hdet]
      refine mul_pos ?_ hLpos
      fin_cases k <;> simp [v, sidePath, stdTriangleVertex, Fin.add_def] <;> nlinarith
    have hk : ∀ k, D k 0 = log (L (v k 1) / L (v k 0)) := fun k => by
      refine (hDs k 0 z0).unique ?_
      have e : (fun s => F k (0, s)) =
          fun s => ((1 - s : ℝ) : ℂ) * L (v k 0) + (s : ℂ) * L (v k 1) := by
        funext s
        simp only [F, if_pos, ← real_smul, ← map_smul, ← map_add]
        congr 1
        simp only [v, sidePath]
        module
      rw [e]
      exact (isSweep_segment (hpos k)).1
    obtain ⟨n, hn⟩ := hint 0 z0
    have him := congrArg Complex.im hn
    simp only [Pi.add_apply, hk, add_im] at him
    have b₀ := (isSweep_segment (hpos 0)).2
    have b₁ := (isSweep_segment (hpos 1)).2
    have b₂ := (isSweep_segment (hpos 2)).2
    simp at him
    have hn₀ : 0 < (n : ℝ) := by nlinarith [Real.pi_pos, b₀.1, b₁.1, b₂.1]
    have hn₂ : (n : ℝ) < 2 := by nlinarith [Real.pi_pos, b₀.2, b₁.2, b₂.2]
    have h1 : n = 1 := by
      have a : 0 < n := by exact_mod_cast hn₀
      have b : n < 2 := by exact_mod_cast hn₂
      omega
    rw [hn, h1]; simp
  have hκmem : ∀ k : Fin 3, ∀ t ∈ Ico (0 : ℝ) 1,
      z₀ + t • (stdTriangleVertex (k + 2) - z₀) ∈ stdTriangleInterior := fun k t ht => by
    refine hmid t ht _ ?_
    fin_cases k <;> simp [stdTriangleVertex, stdTriangle, Fin.add_def]
  refine area_pos_of_sweep (P := fun k => g (stdTriangleVertex k)) hv hdist
    (p := fun k s => g (sidePath k s)) (fun k => hg.comp (continuous_sidePath k).continuousOn
      fun s hs => sidePath_mem_stdTriangle k hs) (fun k => (hend k).1) (fun k => (hend k).2)
    (fun k s hs => hside k _ (hsidem k s hs)) (w := g z₀) (hball _ hz₀)
    (κ := fun k t => g (z₀ + t • (stdTriangleVertex (k + 2) - z₀))) (fun k => ?_)
    (fun k => by simp) (fun k => by simp) (fun k t ht => hball _ (hκmem k t ht))
    (fun k l t ht s hs => (hsep _ (hκmem l t ht) k _ (hsidem k s hs)).symm)
    (δ := fun k => D k 1) (fun k => ?_) ?_
  · refine hg.comp (by fun_prop) fun t ht => ?_
    rcases ht.2.eq_or_lt with rfl | ht'
    · rw [one_smul, add_sub_cancel]
      fin_cases k <;> simp [stdTriangleVertex, stdTriangle, Fin.add_def]
    · obtain ⟨b₀, b₁, b₂⟩ := hκmem k t ⟨ht.1, ht'⟩
      exact ⟨b₀.le, b₁.le, b₂.le⟩
  · obtain ⟨θ, hθ, eθ, e⟩ := hDs k 1 z1
    refine ⟨θ, hθ, fun s hs => ?_, e⟩
    rw [eθ s hs]
    simp [F, v]
  · rw [← hsum0, key]; rfl

end Canon

end
