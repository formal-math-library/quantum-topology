import Canon.TangleGeneral.Generation.Proofs.StepLocal.BentPoints
import Canon.TangleGeneral.Smoothing.Proofs.GoodPoint

/-!
# Curves are bent at births

At a point with framed height at which the first two derivatives of the height along the curve
vanish, the third one and the covector have the same sign on every velocity.  There the slope and
its derivative vanish and the second derivative of the slope is the third one of the height over
the horizontal length.  So the curve is bent for the horizontal velocity, in the sense of the
covector.

## Main results

* `TangleGeneral.Generation.exists_birthParameter`: a parameter at a birth.
* `TangleGeneral.Generation.isBentAt_of_birth`: curves are bent at births.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

/-- Where the first two derivatives of the height vanish the slope and its derivative vanish and
the second derivative is the third one of the height over the horizontal length. -/
theorem pathSlope_data_of_birth {G : ℝ → Fin (k + 1) → ℝ} (hG : ContDiffAt ℝ ∞ G 0)
    (hh : horizontalCoords (deriv G 0) ≠ 0) (h1 : heightDeriv G 1 = 0) (h2 : heightDeriv G 2 = 0) :
    deriv (pathSlope G) 0 = 0 ∧ deriv (deriv (pathSlope G)) 0 = heightDeriv G 3 *
      (√(horizontalCoords (deriv G 0) ⬝ᵥ horizontalCoords (deriv G 0)))⁻¹ := by
  let f : ℝ → ℝ := deriv fun t ↦ G t (Fin.last k)
  let r : ℝ → ℝ := fun t ↦ (√(horizontalCoords (deriv G t) ⬝ᵥ horizontalCoords (deriv G t)))⁻¹
  have hd : ContDiffAt ℝ ∞ (deriv G) 0 := hG.derivWithin (m := ∞) le_rfl
  have hf : ContDiffAt ℝ ∞ f 0 :=
    (contDiffAt_pi.1 hG (Fin.last k)).derivWithin (m := ∞) le_rfl
  have hr : ContDiffAt ℝ ∞ r 0 := by
    have hsq : ContDiff ℝ ∞ fun u : Fin (k + 1) → ℝ ↦ horizontalCoords u ⬝ᵥ horizontalCoords u := by
      unfold horizontalCoords dotProduct
      fun_prop
    exact ((hsq.contDiffAt.comp 0 hd).sqrt (horizontalCoords_sq_pos hh).ne').inv
      (Real.sqrt_pos.2 (horizontalCoords_sq_pos hh)).ne'
  have hs : pathSlope G =ᶠ[𝓝 0] fun t ↦ f t * r t := by
    filter_upwards [(hG.of_le (m := 1) (mod_cast le_top)).eventually (by simp)] with t ht
    rw [pathSlope, vectorSlope, div_eq_mul_inv]
    congr 1
    exact ((hasDerivAt_pi.1 (ht.differentiableAt (by simp)).hasDerivAt) (Fin.last k)).deriv.symm
  have e₀ : f 0 = 0 := by rwa [heightDeriv, iteratedDeriv_one] at h1
  have e₁ : deriv f 0 = 0 := by rwa [heightDeriv, iteratedDeriv_succ, iteratedDeriv_one] at h2
  have e₂ : deriv (deriv f) 0 = heightDeriv G 3 := by
    rw [heightDeriv, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have hd₁ : deriv (pathSlope G) =ᶠ[𝓝 0] fun t ↦ deriv f t * r t + f t * deriv r t := by
    filter_upwards [hs.eventuallyEq_nhds,
      (hf.of_le (m := 1) (mod_cast le_top)).eventually (by simp),
      (hr.of_le (m := 1) (mod_cast le_top)).eventually (by simp)] with t ht htf htr
    rw [ht.deriv_eq,
      deriv_fun_mul (htf.differentiableAt (by simp)) (htr.differentiableAt (by simp))]
  refine ⟨by simp [hd₁.self_of_nhds, e₀, e₁], ?_⟩
  have hf' := ((hf.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)).hasDerivAt
  have hr' := ((hr.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)).hasDerivAt
  rw [hd₁.deriv_eq, ((hf'.fun_mul (hr.differentiableAt (by simp)).hasDerivAt).fun_add
    ((hf.differentiableAt (by simp)).hasDerivAt.fun_mul hr')).deriv, e₀, e₁, e₂]
  ring

variable {P : Type} [TopologicalSpace P] {S : Set ((Fin (k + 1) → ℝ) × P)}

/-- Near a point at which some parameter of a curve has vanishing first and second derivative of
the height one parameter has these derivatives zero and the others factor through it. -/
theorem exists_birthParameter (hS : IsFibrewiseSubmanifold 1 S) {p : (Fin (k + 1) → ℝ) × P}
    (hp : p ∈ S) {c₀ : ℝ → Fin (k + 1) → ℝ} (hc₀ : ContDiffAt ℝ ∞ c₀ 0) (hc₀0 : c₀ 0 = p.1)
    (hc₀d : deriv c₀ 0 ≠ 0) (hc₀A : ∀ᶠ t in 𝓝 0, (c₀ t, p.2) ∈ S)
    (h1 : heightDeriv c₀ 1 = 0) (h2 : heightDeriv c₀ 2 = 0) :
    ∃ G : ℝ → Fin (k + 1) → ℝ,
      ContDiffAt ℝ ∞ G 0 ∧ G 0 = p.1 ∧ deriv G 0 ≠ 0 ∧ (∀ᶠ t in 𝓝 0, G t ∈ fibreSet S p.2) ∧
      heightDeriv G 1 = 0 ∧ heightDeriv G 2 = 0 ∧
      ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = p.1 → deriv c 0 ≠ 0 →
        (∀ᶠ t in 𝓝 0, c t ∈ fibreSet S p.2) → ∃ α : ℝ → ℝ, ContDiffAt ℝ ∞ α 0 ∧ α 0 = 0 ∧
          deriv α 0 ≠ 0 ∧ c =ᶠ[𝓝 0] G ∘ α := by
  obtain ⟨O, W, g, τ, hO, -, hpW, hg, -, hgS, hback, hfac⟩ := exists_lineChart hS hp
  obtain ⟨haO, hga⟩ := hback p hpW hp
  set a := τ p.1
  let G : ℝ → Fin (k + 1) → ℝ := fun t ↦ g (a + t, p.2)
  have hG : ContDiffAt ℝ ∞ G 0 :=
    ContDiffAt.comp (g := fun u ↦ g (u, p.2)) (0 : ℝ) (by rw [add_zero]; exact hg.1 _ haO)
      (contDiffAt_const.add contDiffAt_id)
  have hG0 : G 0 = p.1 := by simpa [G] using hga
  have hGd : deriv G 0 ≠ 0 := by
    rw [deriv_comp_const_add (fun u ↦ g (u, p.2)), add_zero,
      (hg.hasFDerivAt haO).hasDerivAt.deriv]
    exact (hgS _ haO).2
  have hline : Continuous fun t : ℝ ↦ ((a + t, p.2) : ℝ × P) := by fun_prop
  have hGA : ∀ᶠ t in 𝓝 0, G t ∈ fibreSet S p.2 :=
    (hline.continuousAt.eventually (hO.mem_nhds (by simpa using haO))).mono fun t ht ↦ (hgS _ ht).1
  have hfac' : ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = p.1 → deriv c 0 ≠ 0 →
      (∀ᶠ t in 𝓝 0, c t ∈ fibreSet S p.2) → ∃ α : ℝ → ℝ, ContDiffAt ℝ ∞ α 0 ∧ α 0 = 0 ∧
        deriv α 0 ≠ 0 ∧ c =ᶠ[𝓝 0] G ∘ α := fun c hc h0 hd hA ↦ by
    obtain ⟨hα, hα1, he⟩ := hfac p hpW hp c hc h0 hd hA
    refine ⟨fun t ↦ τ (c t) - a, hα.sub contDiffAt_const, by simp [h0, a], ?_, ?_⟩
    · rwa [deriv_sub_const]
    · exact he.mono fun t ht ↦ ht.trans (congrArg (fun b ↦ g (b, p.2)) (add_sub_cancel a _).symm)
  obtain ⟨α, hα, hα0, hα1, he⟩ := hfac' c₀ hc₀ hc₀0 hc₀d hc₀A
  have hH : ContDiffAt ℝ ∞ (fun t ↦ G t (Fin.last k)) (α 0) := by
    rw [hα0]
    exact contDiffAt_pi.1 hG _
  have hHe : (fun t ↦ c₀ t (Fin.last k)) =ᶠ[𝓝 0] (fun t ↦ G t (Fin.last k)) ∘ α :=
    he.mono fun t ht ↦ congrFun ht (Fin.last k)
  have hG1 : heightDeriv G 1 = 0 := by
    rw [heightDeriv, hHe.iteratedDeriv_eq 1, iteratedDeriv_one, deriv_comp 0
      (hH.differentiableAt (by simp)) (hα.differentiableAt (by simp)), hα0] at h1
    rw [heightDeriv, iteratedDeriv_one]
    exact (mul_eq_zero.1 h1).resolve_right hα1
  refine ⟨G, hG, hG0, hGd, hGA, hG1, ?_, hfac'⟩
  rw [heightDeriv, hHe.iteratedDeriv_eq 2, iteratedDeriv_comp_two (hH.of_le (by norm_cast))
    (hα.of_le (by norm_cast)), hα0] at h2
  rw [heightDeriv, iteratedDeriv_one] at hG1
  rw [hG1, zero_mul, add_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero 2 hα1)

/-- **Curves are bent at births.** A curve of a family with framed height at a point at which a
parameter has vanishing first and second derivative of the height is bent there. -/
theorem isBentAt_of_birth (hS : IsFibrewiseSubmanifold 1 S) {p : (Fin (k + 1) → ℝ) × P}
    (hp : p ∈ S) {w : Fin (k + 1) → ℝ} (hf : IsFramedAt (fibreSet S p.2) p.1 w)
    {c₀ : ℝ → Fin (k + 1) → ℝ} (hc₀ : ContDiffAt ℝ ∞ c₀ 0) (hc₀0 : c₀ 0 = p.1)
    (hc₀d : deriv c₀ 0 ≠ 0) (hc₀A : ∀ᶠ t in 𝓝 0, (c₀ t, p.2) ∈ S)
    (h1 : heightDeriv c₀ 1 = 0) (h2 : heightDeriv c₀ 2 = 0) :
    ∃ ξ, IsBentAt (fibreSet S p.2) p.1 w ξ := by
  obtain ⟨G, hG, hG0, hGd, hGA, hG1, hG2, hfac'⟩ :=
    exists_birthParameter hS hp hc₀ hc₀0 hc₀d hc₀A h1 h2
  have h3 : 0 < heightDeriv G 3 * (w ⬝ᵥ deriv G 0) := by
    rcases hf G hG hG0 hGd hGA with h | h | h | h
    · exact absurd hG1 h
    · exact absurd hG2 (ne_of_gt h)
    · exact absurd hG2 (ne_of_lt h.1)
    · exact h
  have hh : horizontalCoords (deriv G 0) ≠ 0 := fun h0 ↦ hGd <| funext fun i ↦ by
    induction i using Fin.lastCases with
    | last =>
      rw [heightDeriv, iteratedDeriv_one] at hG1
      rw [← (hasDerivAt_pi.1 (hG.differentiableAt (by simp)).hasDerivAt (Fin.last k)).deriv, hG1]
      rfl
    | cast j => exact congrFun h0 j
  obtain ⟨hs₁, hs₂⟩ := pathSlope_data_of_birth hG hh hG1 hG2
  refine ⟨(w ⬝ᵥ deriv G 0) • horizontalCoords (deriv G 0), fun c hc h0 hd hA ↦ ?_⟩
  obtain ⟨β, hβ, hβ0, hβ1, heβ⟩ := hfac' c hc h0 hd hA
  obtain ⟨e₁, -, -, e₄⟩ := pathSlope_data_of_comp hG hh hβ hβ0 hβ1 heβ
  have hw : w ⬝ᵥ deriv G 0 ≠ 0 := right_ne_zero_of_mul h3.ne'
  have hq := horizontalCoords_sq_pos hh
  have hhor : horizontalCoords (deriv c 0) = deriv β 0 • horizontalCoords (deriv G 0) := by
    rw [e₁]
    rfl
  refine ⟨?_, fun _ ↦ ?_⟩
  · rw [hhor, e₁, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, show deriv β 0 * (w ⬝ᵥ deriv G 0) * ((w ⬝ᵥ deriv G 0) * (deriv β 0 *
        (horizontalCoords (deriv G 0) ⬝ᵥ horizontalCoords (deriv G 0)))) =
        deriv β 0 ^ 2 * (w ⬝ᵥ deriv G 0) ^ 2 *
          (horizontalCoords (deriv G 0) ⬝ᵥ horizontalCoords (deriv G 0)) by ring]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hβ1) (sq_pos_of_ne_zero hw)) hq
  · rw [e₄ hs₁, hs₂, e₁, dotProduct_smul, smul_eq_mul]
    set r := (√(horizontalCoords (deriv G 0) ⬝ᵥ horizontalCoords (deriv G 0)))⁻¹
    rw [show deriv β 0 * (w ⬝ᵥ deriv G 0) * (|deriv β 0| * deriv β 0 * (heightDeriv G 3 * r)) =
      |deriv β 0| * deriv β 0 ^ 2 * r * (heightDeriv G 3 * (w ⬝ᵥ deriv G 0)) by ring]
    exact mul_pos (mul_pos (mul_pos (abs_pos.2 hβ1) (sq_pos_of_ne_zero hβ1))
      (inv_pos.2 (Real.sqrt_pos.2 hq))) h3

end TangleGeneral.Generation
