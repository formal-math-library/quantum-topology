import Canon.Skein.Bracelet.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue

open Set Topology

namespace BraceletNested

/-- A continuous `h : ℝ → ℝ` with `h 0 = h 1` is not injective on `[0, 1)`: the value halfway
between `h 0` and `h (1/2)` is taken once on each side of `1/2`.
See more: ours (plane topology for Thurston, Positive basis for surface skein algebras, Def. 3.5).
Catalogue: qt-def-complexity-of-a-diagram-irreducible-diagram. -/
theorem not_injOn_Ico_of_eq {h : ℝ → ℝ} (hc : Continuous h) (h01 : h 0 = h 1) :
    ¬ InjOn h (Ico 0 1) := by
  wlog hlt : h 2⁻¹ < h 0 generalizing h
  · intro hinj
    have hne : h 2⁻¹ ≠ h 0 := fun e ↦ by
      have := hinj ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩ e
      norm_num at this
    have hlt' : (-h) 2⁻¹ < (-h) 0 := by
      simp only [Pi.neg_apply, neg_lt_neg_iff]
      exact lt_of_le_of_ne (not_lt.1 hlt) hne.symm
    refine this hc.neg (by simp [h01]) hlt' ?_
    intro x hx y hy hxy
    exact hinj hx hy (neg_inj.1 hxy)
  intro hinj
  set v := (h 0 + h 2⁻¹) / 2 with hv
  have hv1 : h 2⁻¹ < v := by rw [hv]; linarith
  have hv2 : v < h 0 := by rw [hv]; linarith
  obtain ⟨s₁, hs₁, hs₁v⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    hc.continuousOn ⟨hv1.le, hv2.le⟩
  obtain ⟨s₂, hs₂, hs₂v⟩ := intermediate_value_Icc (by norm_num : (2⁻¹ : ℝ) ≤ 1)
    hc.continuousOn ⟨hv1.le, h01 ▸ hv2.le⟩
  have h1 : s₁ ≠ 2⁻¹ := by rintro rfl; exact hv1.ne hs₁v
  have h2 : s₂ ≠ 2⁻¹ := by rintro rfl; exact hv1.ne hs₂v
  have h3 : s₂ ≠ 1 := by rintro rfl; rw [← h01] at hs₂v; exact hv2.ne' hs₂v
  have hlt1 : s₁ < 2⁻¹ := lt_of_le_of_ne hs₁.2 h1
  have hlt2 : 2⁻¹ < s₂ := lt_of_le_of_ne hs₂.1 h2.symm
  have hlt3 : s₂ < 1 := lt_of_le_of_ne hs₂.2 h3
  have := hinj ⟨hs₁.1, by linarith⟩ ⟨by linarith, hlt3⟩ (hs₁v.trans hs₂v.symm)
  linarith

/-- A continuous map `F : [0,1] × [0,1] → ℂ` with no zero, constant at time `0` and closing up at
each time (`F (t, 0) = F (t, 1)`), has at time `1` a continuous real angle `h` that closes up:
`h 0 = h 1` and `arg (F (1, s)) = h s` modulo `2π`. The homotopy lifting property of
`ℝ → ℝ / 2πℤ`.
See more: ours (plane topology for Thurston, Positive basis for surface skein algebras, Def. 3.5).
Catalogue: qt-def-complexity-of-a-diagram-irreducible-diagram. -/
theorem exists_angle_lift (F : unitInterval × unitInterval → ℂ) (hF : Continuous F)
    (hne : ∀ p, F p ≠ 0) (hconst : ∀ s, F (0, s) = F (0, 0)) (hper : ∀ t, F (t, 0) = F (t, 1)) :
    ∃ h : unitInterval → ℝ, Continuous h ∧ h 0 = h 1 ∧
      ∀ s, ((h s : ℝ) : Real.Angle) = (Complex.arg (F (1, s)) : Real.Angle) := by
  have cov := AddCircle.isCoveringMap_coe (𝕜 := ℝ) (2 * Real.pi)
  let Θ : C(unitInterval × unitInterval, AddCircle (2 * Real.pi)) :=
    ⟨fun p ↦ ((Complex.arg (F p) : ℝ) : AddCircle (2 * Real.pi)), by
      refine continuous_iff_continuousAt.2 fun p ↦ ?_
      exact (Complex.continuousAt_arg_coe_angle (hne p)).comp hF.continuousAt⟩
  let f : C(unitInterval, ℝ) := ContinuousMap.const unitInterval (Complex.arg (F (0, 0)))
  have H_0 : ∀ a, Θ (0, a) = ((f a : ℝ) : AddCircle (2 * Real.pi)) := by
    intro a
    show ((Complex.arg (F (0, a)) : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [hconst a]
    rfl
  let L := cov.liftHomotopy Θ f H_0
  have hL : ((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ L = Θ := cov.liftHomotopy_lifts Θ f H_0
  have hL0 : ∀ a, L (0, a) = f a := cov.liftHomotopy_zero Θ f H_0
  refine ⟨fun s ↦ L (1, s), L.continuous.comp (continuous_const.prodMk continuous_id), ?_, ?_⟩
  · have heq : (fun t ↦ L (t, 0)) = fun t ↦ L (t, 1) := by
      refine cov.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
        (L.continuous.comp (continuous_id.prodMk continuous_const)) ?_ 0 ?_
      · funext t
        have a0 := congrFun hL (t, 0)
        have a1 := congrFun hL (t, 1)
        simp only [Function.comp_apply] at a0 a1 ⊢
        rw [a0, a1]
        show ((Complex.arg (F (t, 0)) : ℝ) : AddCircle (2 * Real.pi)) =
          ((Complex.arg (F (t, 1)) : ℝ) : AddCircle (2 * Real.pi))
        rw [hper t]
      · show L (0, 0) = L (0, 1)
        rw [hL0, hL0]
        rfl
    exact congrFun heq 1
  · intro s
    have a := congrFun hL (1, s)
    exact a
end BraceletNested
