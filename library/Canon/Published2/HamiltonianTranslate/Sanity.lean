/-
Tests for small Hamiltonian translates of circles.
-/
import Canon.Lemmas.Links2.WindingTriple.Torus
import Canon.Published2.HamiltonianTranslate
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for small Hamiltonian translates

* The graph of a function of the angle in an annular neighbourhood is a Hamiltonian translate when
  the integral of the function is zero, that is, when it bounds as much area on the one side of the
  circle as on the other.
* A circle and its Hamiltonian translate have two points in common.  So on the torus parallel
  circles are no Hamiltonian translates of each other, although they are isotopic.
* The translate stays off the set that it has to avoid.
-/

namespace Published2.HamiltonianTranslateSanity

open Set DehnTwist
open scoped Manifold ContDiff Real

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- Example. In a band the graph of a function `1/2 + g` of the angle is a Hamiltonian translate of
the core if the integral of `g` over a full turn is zero. -/
theorem isHamiltonianTranslate_graph (B : AnnularBand 𝓘(ℝ, ℂ) S) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : Function.Periodic g (2 * π)) (h0 : ∫ θ in (0 : ℝ)..2 * π, g θ = 0)
    (h : ∀ θ, 1 / 2 + g θ ∈ Icc (0 : ℝ) 1) {c' : Circle → S}
    (hc : ∀ θ : ℝ, c' (Circle.exp θ) = B (Circle.exp θ, ⟨1 / 2 + g θ, h θ⟩)) :
    IsHamiltonianTranslate (range B)ᶜ B.core c' := by
  have hi (a b : ℝ) : IntervalIntegrable g MeasureTheory.volume a b :=
    hg.continuous.intervalIntegrable a b
  have hper : Function.Periodic (fun θ => ∫ x in (0 : ℝ)..θ, g x) (2 * π) := fun θ => by
    dsimp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 θ) (hi θ _),
      hp.intervalIntegral_add_eq θ 0, zero_add, h0, add_zero]
  have hd : deriv (fun θ => ∫ x in (0 : ℝ)..θ, g x) = g := funext fun θ =>
    hg.continuous.deriv_integral g 0 θ
  have hs : ContDiff ℝ ∞ fun θ => ∫ x in (0 : ℝ)..θ, g x :=
    contDiff_infty_iff_deriv.2 ⟨fun θ => (intervalIntegral.integral_hasDerivAt_right (hi 0 θ)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt).differentiableAt,
        by rwa [hd]⟩
  have he : Manifold.circleDescent (fun θ => ∫ x in (0 : ℝ)..θ, g x) ∘ Circle.exp =
      fun θ => ∫ x in (0 : ℝ)..θ, g x := funext fun θ => Manifold.circleDescent_exp hper θ
  refine ⟨B, Manifold.circleDescent fun θ => ∫ x in (0 : ℝ)..θ, g x,
    fun θ => by rw [he, hd]; exact h θ, disjoint_compl_right, rfl,
    Manifold.contMDiff_circleDescent hs.contMDiff hper, ?_⟩
  rw [← Circle.exp_surjective.range_comp]
  exact congrArg range (funext fun θ => (hc θ).trans (by simp only [he, hd]))

/-- Property. A circle and its Hamiltonian translate have at least two points in common. -/
theorem nontrivial_inter {avoid : Set S} {c c' : Circle → S}
    (h : IsHamiltonianTranslate avoid c c') : (range c ∩ range c').Nontrivial := by
  obtain ⟨B, g, hf, -, hc, hs, hr⟩ := h
  set f := g ∘ Circle.exp
  have hp : Function.Periodic f (2 * π) := fun θ => congrArg g (by simp [Circle.exp_add])
  have hs : Continuous f := hs.continuous.comp (by fun_prop)
  have hm {θ : ℝ} (h : deriv f θ = 0) :
      B (Circle.exp θ, ⟨1 / 2, by norm_num, by norm_num⟩) ∈ range c ∩ range c' := by
    refine ⟨hc ▸ mem_range_self (Circle.exp θ), hr ▸ ⟨θ, ?_⟩⟩
    have h : deriv (g ∘ Circle.exp) θ = 0 := h
    simp only [h, add_zero]
  have hn {θ φ : ℝ} (hθ : deriv f θ = 0) (hφ : deriv f φ = 0) (h : Circle.exp θ ≠ Circle.exp φ) :
      (range c ∩ range c').Nontrivial :=
    ⟨_, hm hθ, _, hm hφ, fun e => h (congrArg Prod.fst (B.isEmbedding.injective e))⟩
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 Real.two_pi_pos.le)
    hs.continuousOn
  obtain ⟨y, -, hy⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 Real.two_pi_pos.le)
    hs.continuousOn
  have hx' (θ : ℝ) : f θ ≤ f x := by
    obtain ⟨φ, hφ, h⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos θ
    exact h ▸ hx (Ico_subset_Icc_self hφ)
  have hy' (θ : ℝ) : f y ≤ f θ := by
    obtain ⟨φ, hφ, h⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos θ
    exact h ▸ hy (Ico_subset_Icc_self hφ)
  by_cases h : Circle.exp x = Circle.exp y
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    have h1 : f x = f y := by
      rw [hk]
      exact_mod_cast hp.int_mul k y
    have h2 : f = fun _ => f y := funext fun θ => le_antisymm ((hx' θ).trans h1.le) (hy' θ)
    have h3 (θ : ℝ) : deriv f θ = 0 := by
      rw [h2, deriv_const]
    refine hn (h3 0) (h3 π) fun h4 => ?_
    have h5 := congrArg (fun z : Circle => (z : ℂ).re) h4
    norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at h5
  · exact hn (IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hx'))
      (IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall hy')) h

/-- Property. A Hamiltonian translate stays off the set that it has to avoid. -/
theorem disjoint_range {avoid : Set S} {c c' : Circle → S} (h : IsHamiltonianTranslate avoid c c') :
    Disjoint (range c') avoid := by
  obtain ⟨B, f, hf, hB, -, -, hr⟩ := h
  refine hB.mono_left ?_
  rw [hr]
  rintro _ ⟨θ, rfl⟩
  exact mem_range_self _

attribute [local instance] HeegaardFloer.SmoothEmbedding.isManifold_real in
/-- Non-example. On the torus the parallel circles `x = a` and `x = b` are no Hamiltonian translates
of each other. -/
theorem not_isHamiltonianTranslate_parallel {a b : Circle} (hab : a ≠ b)
    (avoid : Set HeegaardFloer.AngleTorus) :
    ¬ IsHamiltonianTranslate avoid (FloerAnalysis.TorusCircles.longitudeCurve a 0)
      (FloerAnalysis.TorusCircles.longitudeCurve b 0) := fun h => by
  obtain ⟨x, hx, -⟩ := nontrivial_inter h
  simp only [mem_inter_iff, FloerAnalysis.TorusCircles.mem_range_longitudeCurve] at hx
  exact hab (hx.1.symm.trans hx.2)

end Published2.HamiltonianTranslateSanity
