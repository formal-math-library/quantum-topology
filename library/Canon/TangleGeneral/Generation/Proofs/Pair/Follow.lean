import Canon.TangleGeneral.Generation.Proofs.Pair.Member
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Following a pair curve

A curve with unit horizontal speed in a pair member, along which the marks are positive on the
velocity, is the pair curve after a translation of time.  Where the second derivative of its
height vanishes the translated time is `0`.

## Main results

* `TangleGeneral.Generation.IsPairCurveIn.exists_eq_comp_add`: such curves follow the pair curve.
* `TangleGeneral.Generation.IsPairCurveIn.add_eq_zero`: where the time is `0`.
-/

open Filter Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation.IsPairCurveIn

variable {k : ℕ} {K : Fin (k + 1) → ℕ} {a b : ∀ i, Fin (K i + 1) → ℝ} {c : ∀ i, Fin (K i)}
  {D : Set ℝ} {γ : ℝ → Fin (k + 1) → ℝ} (h : IsPairCurveIn a b c D γ)
include h

/-- The velocity in coordinates. -/
theorem hasDerivAt {v : ℝ} (hv : v ∈ D) : HasDerivAt γ (deriv γ v) v :=
  ((h.smooth.differentiableOn (by simp) v hv).differentiableAt (h.isOpen.mem_nhds hv)).hasDerivAt

/-- The horizontal velocity in coordinates. -/
theorem deriv_coord {v : ℝ} (hv : v ∈ D) (i : Fin (k + 1)) :
    deriv (fun u ↦ γ u i) v = deriv γ v i :=
  (hasDerivAt_pi.1 (h.hasDerivAt hv) i).deriv

/-- Along the curve its forward covector increases. -/
theorem strictMonoOn_forward {ξ : Fin k → ℝ}
    (hξ : ∀ v ∈ D, 0 < ξ ⬝ᵥ fun i ↦ deriv (fun u ↦ γ u i.castSucc) v) :
    StrictMonoOn (fun v ↦ ξ ⬝ᵥ fun i ↦ γ v i.castSucc) D := by
  have hd : ∀ v ∈ D, HasDerivAt (fun v ↦ ξ ⬝ᵥ fun i ↦ γ v i.castSucc)
      (ξ ⬝ᵥ fun i : Fin k ↦ deriv γ v i.castSucc) v := fun v hv ↦
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.1 (h.hasDerivAt hv) i.castSucc).const_mul (ξ i)
  refine strictMonoOn_of_deriv_pos h.ordConnected.convex
    (fun v hv ↦ (hd v hv).continuousAt.continuousWithinAt) fun v hv ↦ ?_
  rw [(hd v (interior_subset hv)).deriv]
  simpa only [h.deriv_coord (interior_subset hv)] using hξ v (interior_subset hv)

/-- The curve is embedded. -/
theorem injOn : InjOn γ D := by
  obtain ⟨ξ, hξ⟩ := h.forward
  exact fun u hu v hv e ↦ (h.strictMonoOn_forward hξ).injOn hu hv
    (congrArg (fun p : Fin (k + 1) → ℝ ↦ ξ ⬝ᵥ fun i ↦ p i.castSucc) e)

/-- **Curves in the member with unit speed and positive marks follow it.** -/
theorem exists_eq_comp_add {w : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ}
    (hw : ∀ v ∈ D, 0 < w (γ v) ⬝ᵥ deriv γ v) {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {Φ : ℝ → Fin (k + 1) → ℝ} (hΦ : ∀ v ∈ I, DifferentiableAt ℝ Φ v)
    (hspeed : ∀ v ∈ I, ∑ i : Fin k, deriv Φ v i.castSucc ^ 2 = 1)
    (hmem : ∀ v ∈ I, Φ v ∈ γ '' D) (hmark : ∀ v ∈ I, 0 < w (Φ v) ⬝ᵥ deriv Φ v) :
    ∃ u, ∀ v ∈ I, v + u ∈ D ∧ γ (v + u) = Φ v := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨0, fun _ h' ↦ h'.elim⟩
  obtain ⟨ξ, hξ⟩ := h.forward
  set g : ℝ → ℝ := fun v ↦ ξ ⬝ᵥ fun i ↦ γ v i.castSucc with hgdef
  have hgc : ContDiffOn ℝ ∞ g D :=
    ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul
      ((contDiff_apply ℝ ℝ i.castSucc).comp_contDiffOn h.smooth)
  have hgd : ∀ v ∈ D, HasDerivAt g (ξ ⬝ᵥ fun i : Fin k ↦ deriv γ v i.castSucc) v := fun v hv ↦
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.1 (h.hasDerivAt hv) i.castSucc).const_mul (ξ i)
  have hpos : ∀ v ∈ D, 0 < ξ ⬝ᵥ fun i : Fin k ↦ deriv γ v i.castSucc := fun v hv ↦ by
    simpa only [h.deriv_coord hv] using hξ v hv
  have hmono : StrictMonoOn g D := h.strictMonoOn_forward hξ
  have hopen : ∀ v ∈ D, g '' D ∈ 𝓝 (g v) := fun v hv ↦ by
    have hs := (hgc.contDiffAt (h.isOpen.mem_nhds hv)).hasStrictDerivAt' (hgd v hv) (by simp)
    rw [← HasStrictDerivAt.map_nhds_eq hs (hpos v hv).ne']
    exact image_mem_map (h.isOpen.mem_nhds hv)
  set G := Function.invFunOn g D
  have hG : ∀ v ∈ D, G (g v) = v := fun v hv ↦
    hmono.injOn (Function.invFunOn_mem ⟨v, hv, rfl⟩) hv (Function.invFunOn_eq ⟨v, hv, rfl⟩)
  have hGd : ∀ v ∈ D, HasDerivAt G (ξ ⬝ᵥ fun i : Fin k ↦ deriv γ v i.castSucc)⁻¹ (g v) :=
    fun v hv ↦ by
      have hGmono : StrictMonoOn G (g '' D) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        rw [hG x hx, hG y hy]
        exact (hmono.lt_iff_lt hx hy).1 hxy
      have himg : G '' (g '' D) = D := Set.ext fun x ↦
        ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [hG y hy],
          fun hx ↦ ⟨g x, mem_image_of_mem g hx, hG x hx⟩⟩
      have hc : ContinuousAt G (g v) := hGmono.continuousAt_of_image_mem_nhds (hopen v hv)
        (by rw [himg, hG v hv]; exact h.isOpen.mem_nhds hv)
      exact HasDerivAt.of_local_left_inverse hc (by rw [hG v hv]; exact hgd v hv) (hpos v hv).ne'
        ((eventually_mem_set.2 (hopen v hv)).mono fun y hy ↦ Function.invFunOn_eq hy)
  set φ : ℝ → ℝ := fun v ↦ G (ξ ⬝ᵥ fun i ↦ Φ v i.castSucc)
  have hφ : ∀ v ∈ I, φ v ∈ D ∧ γ (φ v) = Φ v := fun v hv ↦ by
    obtain ⟨t, ht, e⟩ := hmem v hv
    have : φ v = t := by simp only [φ, ← e]; exact hG t ht
    exact ⟨this ▸ ht, this ▸ e⟩
  have hφd : ∀ v ∈ I, HasDerivAt φ 1 v := fun v hv ↦ by
    obtain ⟨hv', e⟩ := hφ v hv
    have hx : HasDerivAt (fun t ↦ ξ ⬝ᵥ fun i ↦ Φ t i.castSucc)
        (ξ ⬝ᵥ fun i : Fin k ↦ deriv Φ v i.castSucc) v :=
      HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_pi.1 (hΦ v hv).hasDerivAt i.castSucc).const_mul (ξ i)
    have hd : HasDerivAt φ ((ξ ⬝ᵥ fun i : Fin k ↦ deriv γ (φ v) i.castSucc)⁻¹ *
        ξ ⬝ᵥ fun i : Fin k ↦ deriv Φ v i.castSucc) v := by
      refine HasDerivAt.comp (h₂ := G) v ?_ hx
      simpa only [hgdef, e] using hGd (φ v) hv'
    set r := (ξ ⬝ᵥ fun i : Fin k ↦ deriv γ (φ v) i.castSucc)⁻¹ *
      ξ ⬝ᵥ fun i : Fin k ↦ deriv Φ v i.castSucc
    have hvel : deriv Φ v = r • deriv γ (φ v) :=
      (((h.hasDerivAt hv').scomp v hd).congr_of_eventuallyEq
        (eventually_of_mem (hI.mem_nhds hv) fun t ht ↦ (hφ t ht).2.symm)).deriv
    have hr : r ^ 2 = 1 := by
      have h₁ := hspeed v hv
      have h₂ := h.speed _ hv'
      simp only [h.deriv_coord hv'] at h₂
      simp only [hvel, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, h₂, mul_one] at h₁
      exact h₁
    have hr0 : 0 < r := by
      have h₁ := hmark v hv
      rw [hvel, ← e, dotProduct_smul, smul_eq_mul] at h₁
      exact pos_of_mul_pos_left h₁ (hw _ hv').le
    rwa [(pow_eq_one_iff_of_nonneg hr0.le two_ne_zero).1 hr] at hd
  refine ⟨φ v₀ - v₀, fun v hv ↦ ?_⟩
  have := hI.eqOn_of_deriv_eq hIc.isPreconnected
    (fun t ht ↦ (hφd t ht).differentiableAt.differentiableWithinAt)
    (g := fun t ↦ t + (φ v₀ - v₀)) (differentiableOn_id.add_const _)
    (fun t ht ↦ by rw [(hφd t ht).deriv, deriv_add_const, deriv_id'']) hv₀ (by ring) hv
  rw [show v + (φ v₀ - v₀) = φ v from this.symm]
  exact hφ v hv

/-- **The time `0` is where the second derivative of the height vanishes.** -/
theorem add_eq_zero {I : Set ℝ} (hI : IsOpen I) {Φ : ℝ → Fin (k + 1) → ℝ} {u ν : ℝ} (hν : ν ∈ I)
    (hu : ∀ v ∈ I, v + u ∈ D ∧ γ (v + u) = Φ v)
    (h₂ : deriv (deriv fun v ↦ Φ v (Fin.last k)) ν = 0) : ν + u = 0 := by
  have e : deriv (deriv fun v ↦ Φ v (Fin.last k)) ν =
      deriv (deriv fun v ↦ γ v (Fin.last k)) (ν + u) := by
    have h₁ : (fun v ↦ Φ v (Fin.last k)) =ᶠ[𝓝 ν] fun v ↦ γ (v + u) (Fin.last k) :=
      eventually_of_mem (hI.mem_nhds hν) fun v hv ↦ (congrFun (hu v hv).2 _).symm
    rw [h₁.deriv.deriv_eq, show deriv (fun v ↦ γ (v + u) (Fin.last k)) =
      fun v ↦ deriv (fun t ↦ γ t (Fin.last k)) (v + u) from
        funext fun v ↦ deriv_comp_add_const (f := fun t ↦ γ t (Fin.last k)) u v]
    exact deriv_comp_add_const (f := deriv fun t ↦ γ t (Fin.last k)) u ν
  have hD := (hu ν hν).1
  rcases lt_trichotomy (ν + u) 0 with hlt | heq | hgt
  · exact absurd (e.symm.trans h₂) (h.profile.second_neg _ hD hlt).ne
  · exact heq
  · exact absurd (e.symm.trans h₂) (h.profile.second_pos _ hD hgt).ne'

end TangleGeneral.Generation.IsPairCurveIn
