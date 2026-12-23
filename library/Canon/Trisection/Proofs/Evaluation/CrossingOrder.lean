/-
The order of the crossings along a strand near the end of the squeeze.
-/
import Canon.Trisection.Proofs.Evaluation.PairCrossings

/-!
# The order along a strand

The crossings on one strand near one point of an arc follow the order of their values across the
arc, up to the sign of the slope.

## Main results

* `HandleCalculus.eventually_lt_of_scaled`: the order from the values.
* `HandleCalculus.IsArcPoints.eventually_lt_below`, `…eventually_lt_above`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace HandleCalculus

/-- Near a simple zero the preimages of small multiples of values follow the values. -/
theorem eventually_lt_of_scaled {v : ℝ → ℝ} {d t₀ : ℝ} (hv : HasStrictDerivAt v d t₀) (hd : d ≠ 0)
    {t₁ t₂ c₁ c₂ : ℝ → ℝ} {l₁ l₂ : ℝ} (h₁ : Tendsto t₁ (𝓝 0) (𝓝 t₀))
    (h₂ : Tendsto t₂ (𝓝 0) (𝓝 t₀)) (e₁ : ∀ᶠ e in 𝓝 0, v (t₁ e) = e * c₁ e)
    (e₂ : ∀ᶠ e in 𝓝 0, v (t₂ e) = e * c₂ e) (hc₁ : Tendsto c₁ (𝓝 0) (𝓝 l₁))
    (hc₂ : Tendsto c₂ (𝓝 0) (𝓝 l₂)) (hl : d * l₁ < d * l₂) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), t₁ e < t₂ e := by
  have hpair : Tendsto (fun e => (t₂ e, t₁ e)) (𝓝 0) (𝓝 (t₀, t₀)) := h₂.prodMk_nhds h₁
  have hlt : ∀ᶠ e in 𝓝 0, d * c₁ e < d * c₂ e :=
    (hc₁.const_mul d).eventually_lt (hc₂.const_mul d) hl
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds e₁,
    eventually_nhdsWithin_of_eventually_nhds e₂, eventually_nhdsWithin_of_eventually_nhds hlt,
    eventually_nhdsWithin_of_eventually_nhds
      (hpair.eventually (eventually_lt_of_hasStrictDerivAt hv hd))]
    with e (he : 0 < e) w₁ w₂ hc hm
  rcases lt_trichotomy (t₁ e) (t₂ e) with h | h | h
  · exact h
  · rw [h, w₂] at w₁
    exact absurd hc (by rw [mul_left_cancel₀ he.ne' w₁]; exact lt_irrefl _)
  · have := hm h
    rw [w₁, w₂] at this
    nlinarith

namespace IsArcPoints

variable {n : ℕ} {P : PlumbingCharts n} {M : Canon.Link} {A B : Type*}
  {pa : A → Fin M.numComponents × ℝ} {ha : A → Fin n}
  {pb : B → Fin M.numComponents × ℝ} {hb : B → Fin n}
  (h : IsArcPoints P M pa ha pb hb)
include h

/-- Crossings of a strand near a point below follow their values of the second coordinate. -/
theorem eventually_lt_below (a : A) {t₁ t₂ c₁ c₂ : ℝ → ℝ} {l₁ l₂ : ℝ}
    (h₁ : Tendsto t₁ (𝓝 0) (𝓝 (pa a).2)) (h₂ : Tendsto t₂ (𝓝 0) (𝓝 (pa a).2))
    (e₁ : ∀ᶠ e in 𝓝 0, (belowCoord P M pa ha a (t₁ e)).2 = e * c₁ e)
    (e₂ : ∀ᶠ e in 𝓝 0, (belowCoord P M pa ha a (t₂ e)).2 = e * c₂ e)
    (hc₁ : Tendsto c₁ (𝓝 0) (𝓝 l₁)) (hc₂ : Tendsto c₂ (𝓝 0) (𝓝 l₂))
    (hl : belowSlope P M pa ha a * l₁ < belowSlope P M pa ha a * l₂) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), t₁ e < t₂ e := by
  have hc : ContDiffAt ℝ ∞ (belowCoord P M pa ha a) (pa a).2 :=
    IsPlumbed.contDiffAt_coord (h.below_spec a).1
  refine eventually_lt_of_scaled (v := fun t => (belowCoord P M pa ha a t).2)
    (hc.snd.hasStrictDerivAt' ?_ (by simp)) (h.transverse_below a) h₁ h₂ e₁ e₂ hc₁ hc₂ hl
  show HasDerivAt _ (deriv (belowCoord P M pa ha a) _).2 _
  simpa using (hc.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.snd.hasDerivAt

/-- Crossings of a strand near a point above follow their values of the first coordinate. -/
theorem eventually_lt_above (b : B) {t₁ t₂ c₁ c₂ : ℝ → ℝ} {l₁ l₂ : ℝ}
    (h₁ : Tendsto t₁ (𝓝 0) (𝓝 (pb b).2)) (h₂ : Tendsto t₂ (𝓝 0) (𝓝 (pb b).2))
    (e₁ : ∀ᶠ e in 𝓝 0, (aboveCoord P M pb hb b (t₁ e)).1 = e * c₁ e)
    (e₂ : ∀ᶠ e in 𝓝 0, (aboveCoord P M pb hb b (t₂ e)).1 = e * c₂ e)
    (hc₁ : Tendsto c₁ (𝓝 0) (𝓝 l₁)) (hc₂ : Tendsto c₂ (𝓝 0) (𝓝 l₂))
    (hl : aboveSlope P M pb hb b * l₁ < aboveSlope P M pb hb b * l₂) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), t₁ e < t₂ e := by
  have hc : ContDiffAt ℝ ∞ (aboveCoord P M pb hb b) (pb b).2 :=
    IsPlumbed.contDiffAt_coord (h.above_spec b).1
  refine eventually_lt_of_scaled (v := fun t => (aboveCoord P M pb hb b t).1)
    (hc.fst.hasStrictDerivAt' ?_ (by simp)) (h.transverse_above b) h₁ h₂ e₁ e₂ hc₁ hc₂ hl
  show HasDerivAt _ (deriv (aboveCoord P M pb hb b) _).1 _
  simpa using (hc.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.fst.hasDerivAt

end IsArcPoints

end HandleCalculus
