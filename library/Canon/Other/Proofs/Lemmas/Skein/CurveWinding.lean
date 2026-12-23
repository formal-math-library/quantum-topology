import Canon.Other.Proofs.Skein.Curves
import Canon.Other.Proofs.Lemmas.Skein.CircleLift

/-!
# Winding of simple closed curves under a map to the circle

For a map `π : F → Circle`, a simple closed curve on which `π` is injective neither bounds a disc
nor is isotopic to, nor bounds an annulus with, a curve on which `π` has a continuous logarithm.
-/

open scoped Manifold ContDiff
open Set

namespace Canon.SimpleClosedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {γ δ : SimpleClosedCurve I F} {π : F → Circle}

/-- The parameter of a simple closed curve is continuous. -/
theorem continuous (γ : SimpleClosedCurve I F) : Continuous γ.toFun :=
  γ.contMDiff_toFun.continuous

/-- The standard parameter `t ↦ exp (2π t i)` of the unit circle has period one. -/
theorem periodic_circleExp_two_pi :
    Function.Periodic (fun t : ℝ => Circle.exp (2 * Real.pi * t)) 1 := fun t =>
  Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩

/-- Parameters with the same image under `t ↦ exp (2π t i)` differ by an integer. -/
theorem circleExp_two_pi_injective_mod {s t : ℝ}
    (h : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t)) : ∃ n : ℤ, t = s + n := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact ⟨-m, by push_cast; nlinarith [Real.pi_pos]⟩

/-- The unit circle of `ℂ`, as points of the closed unit disc. -/
theorem mem_closedBall_circleExp (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    r • (Circle.exp t : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  simp [abs_of_nonneg hr.1, hr.2]

/-- A curve on which `π` is injective bounds no disc, `π` being continuous. -/
theorem not_boundsDisc_of_injOn (hπ : Continuous π) (h : InjOn π γ.range) : ¬γ.BoundsDisc := by
  rintro ⟨f, hf, hfr⟩
  let G : ℝ × ℝ → Circle := fun p => π (f ⟨(projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) •
    (Circle.exp (2 * Real.pi * p.2) : ℂ), mem_closedBall_circleExp _ (Subtype.prop _) _⟩)
  have hG : Continuous G := hπ.comp <| hf.continuous.comp <| Continuous.subtype_mk (by fun_prop) _
  have hper : ∀ s, Function.Periodic (fun t => G (s, t)) 1 := fun s t => by
    simp only [G, periodic_circleExp_two_pi t]
  have h0 : ∀ t, G (0, t) = G (0, 0) := fun t => by simp [G]
  obtain ⟨θ, hθ⟩ := exists_periodic_lift_of_homotopy hG hper (b := 0)
    ⟨fun _ => Complex.arg (G (0, 0)), continuous_const, fun _ => rfl,
      fun t => by rw [Circle.exp_arg, h0 t]⟩ 1
  refine not_periodic_lift_of_injective_mod ?_ ⟨θ, hθ⟩
  intro s t hst
  have hmem : ∀ u : ℝ, f ⟨(1 : ℝ) • (Circle.exp (2 * Real.pi * u) : ℂ),
      mem_closedBall_circleExp _ (by simp) _⟩ ∈ γ.range := fun u =>
        hfr ▸ ⟨_, by simp [-Circle.coe_exp, Circle.norm_coe], rfl⟩
  have := hf.injective (h (hmem s) (hmem t) (by simpa [G] using hst))
  refine circleExp_two_pi_injective_mod (Circle.coe_inj.1 ?_)
  simpa using congrArg Subtype.val this

/-- A curve on which `π` is injective bounds no annulus with a curve on which `π` has a continuous
logarithm. -/
theorem not_coboundAnnulus_of_injOn (hπ : Continuous π) (h : InjOn π γ.range) {ℓ : F → ℝ}
    (hℓ : ContinuousOn ℓ δ.range) (hℓπ : ∀ x ∈ δ.range, Circle.exp (ℓ x) = π x) :
    ¬γ.CoboundAnnulus δ := by
  rintro ⟨f, hf, h0, h1⟩
  let G : ℝ × ℝ → Circle := fun p =>
    π (f (Circle.exp (2 * Real.pi * p.2), projIcc (0 : ℝ) 1 zero_le_one p.1))
  have hG : Continuous G := hπ.comp <| hf.continuous.comp <|
    Continuous.prodMk (by fun_prop) (continuous_projIcc.comp continuous_fst)
  have hper : ∀ s, Function.Periodic (fun t => G (s, t)) 1 := fun s t => by
    simp only [G, periodic_circleExp_two_pi t]
  have hδ : ∀ t : ℝ, f (Circle.exp (2 * Real.pi * t), 1) ∈ δ.range := fun t =>
    h1 ▸ ⟨(_, 1), rfl, rfl⟩
  have hγ : ∀ t : ℝ, f (Circle.exp (2 * Real.pi * t), 0) ∈ γ.range := fun t =>
    h0 ▸ ⟨(_, 0), rfl, rfl⟩
  have e1 : projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := projIcc_right zero_le_one
  have e0 : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := projIcc_left zero_le_one
  obtain ⟨θ, hθc, hθp, hθl⟩ := exists_periodic_lift_of_homotopy hG hper (b := 1)
    ⟨fun t => ℓ (f (Circle.exp (2 * Real.pi * t), 1)),
      hℓ.comp_continuous (hf.continuous.comp (by fun_prop)) hδ,
      fun t => by simp only [periodic_circleExp_two_pi t],
      fun t => by simp only [G]; rw [hℓπ _ (hδ t), e1]⟩ 0
  refine not_periodic_lift_of_injective_mod ?_ ⟨θ, hθc, hθp, hθl⟩
  intro s t hst
  simp only [G, e0] at hst
  exact circleExp_two_pi_injective_mod
    (congrArg Prod.fst (hf.injective (h (hγ s) (hγ t) hst)))

/-- A curve on which `π` is injective is not isotopic to one on which `π` has a continuous
logarithm. -/
theorem not_isIsotopic_of_injOn (hπ : Continuous π) (h : InjOn π γ.range) {ℓ : F → ℝ}
    (hℓ : ContinuousOn ℓ δ.range) (hℓπ : ∀ x ∈ δ.range, Circle.exp (ℓ x) = π x) :
    ¬γ.IsIsotopic δ := by
  rintro ⟨Φ, hΦ, h0, h1⟩
  have hmem : ∀ t, (Φ 1).toFun t ∈ δ.range := fun t => h1 ▸ ⟨t, rfl⟩
  obtain ⟨θ, hθc, hθp, hθl⟩ := exists_periodic_lift_of_homotopy
    (G := fun p => π ((Φ p.1).toFun p.2)) (hπ.comp hΦ.continuous)
    (fun s => (Φ s).periodic.comp π) (b := 1)
    ⟨fun t => ℓ ((Φ 1).toFun t), hℓ.comp_continuous (Φ 1).continuous hmem,
      fun t => congrArg ℓ ((Φ 1).periodic t), fun t => hℓπ _ (hmem t)⟩ 0
  refine not_periodic_lift_of_injective_mod ?_ ⟨θ, hθc, hθp, hθl⟩
  intro s t hst
  simp only [h0] at hst
  exact γ.injective_mod s t (h ⟨s, rfl⟩ ⟨t, rfl⟩ hst)

end Canon.SimpleClosedCurve
