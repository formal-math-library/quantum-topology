import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting loops of the circle to the real line

A loop `ℝ → Circle` of period one that is injective modulo the period has no periodic lift through
`Circle.exp`, while having a periodic lift is invariant under homotopy of periodic loops.
-/

open Real Set

namespace Canon

/-- Every continuous map from a simply connected, locally path-connected space to the circle has a
continuous lift to the real line. -/
theorem exists_continuous_circleExp_lift {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {g : A → Circle} (hg : Continuous g) :
    ∃ θ : A → ℝ, Continuous θ ∧ ∀ a, Circle.exp (θ a) = g a := by
  obtain ⟨a₀⟩ : Nonempty A := PathConnectedSpace.nonempty
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨g, hg⟩ a₀
    (Complex.arg (g a₀)) (Circle.exp_arg _)
  exact ⟨F, F.continuous, congrFun hF⟩

/-- A continuous real function on a connected space all of whose values are integral multiples of
`2π` is constant. -/
theorem eq_of_forall_mem_two_pi_multiples {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) (h : ∀ x, ∃ n : ℤ, f x = n * (2 * π)) (x y : X) :
    f x = f y := by
  wlog hxy : f x ≤ f y generalizing x y
  · exact (this y x (le_of_not_ge hxy)).symm
  obtain ⟨m, hm⟩ := h x
  obtain ⟨n, hn⟩ := h y
  by_contra hne
  have hmn : m < n := by
    have : (m : ℝ) * (2 * π) < n * (2 * π) := hm ▸ hn ▸ lt_of_le_of_ne hxy hne
    exact_mod_cast lt_of_mul_lt_mul_right this two_pi_pos.le
  have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  obtain ⟨z, hz⟩ := intermediate_value_univ x y hf
    (show f x + π ∈ Icc (f x) (f y) from ⟨by linarith [pi_pos], by rw [hm, hn]; nlinarith [pi_pos]⟩)
  obtain ⟨k, hk⟩ := h z
  have h2 : ((2 * (k - m) - 1 : ℤ) : ℝ) * π = 0 := by push_cast; linear_combination hz - hk + hm
  rcases mul_eq_zero.1 h2 with h0 | h0
  · have : (2 * (k - m) - 1 : ℤ) = 0 := by exact_mod_cast h0
    omega
  · exact pi_ne_zero h0

/-- A loop of period one, injective modulo the period, has no periodic continuous lift. -/
theorem not_periodic_lift_of_injective_mod {g : ℝ → Circle}
    (hinj : ∀ s t, g s = g t → ∃ n : ℤ, t = s + n) :
    ¬∃ θ : ℝ → ℝ, Continuous θ ∧ Function.Periodic θ 1 ∧ ∀ t, Circle.exp (θ t) = g t := by
  rintro ⟨θ, hc, hp, hl⟩
  have hd : Continuous fun t => θ t - θ (t + 1 / 2) := by fun_prop
  have h1 : θ (1 / 2 + 1 / 2) = θ 0 := by
    rw [add_halves]; simpa using hp 0
  obtain ⟨c, hc0⟩ : ∃ c, θ c - θ (c + 1 / 2) = 0 := by
    rcases le_total (θ 0) (θ (1 / 2)) with h | h
    · exact intermediate_value_univ 0 (1 / 2) hd
        ⟨by simp only [zero_add]; linarith, by rw [h1]; linarith⟩
    · exact intermediate_value_univ (1 / 2) 0 hd
        ⟨by rw [h1]; linarith, by simp only [zero_add]; linarith⟩
  obtain ⟨n, hn⟩ := hinj c (c + 1 / 2) (by rw [← hl, ← hl, sub_eq_zero.1 hc0])
  have : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
  have : (2 * n : ℤ) = 1 := by exact_mod_cast this
  omega

/-- If one stage of a continuous family of loops of period one has a periodic lift, then so has
every stage. -/
theorem exists_periodic_lift_of_homotopy {G : ℝ × ℝ → Circle} (hG : Continuous G)
    (hper : ∀ s, Function.Periodic (fun t => G (s, t)) 1) {b : ℝ}
    (hb : ∃ θ : ℝ → ℝ, Continuous θ ∧ Function.Periodic θ 1 ∧ ∀ t, Circle.exp (θ t) = G (b, t))
    (a : ℝ) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ Function.Periodic θ 1 ∧ ∀ t, Circle.exp (θ t) = G (a, t) := by
  obtain ⟨θ, hθ, hl⟩ := exists_continuous_circleExp_lift hG
  obtain ⟨η, hη, hηp, hηl⟩ := hb
  refine ⟨fun t => θ (a, t), by fun_prop, fun t => ?_, fun t => hl _⟩
  have hd : ∀ p : ℝ × ℝ, ∃ n : ℤ, θ (p.1, p.2 + 1) - θ p = n * (2 * π) := by
    intro p
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
      (show Circle.exp (θ (p.1, p.2 + 1)) = Circle.exp (θ p) by
        rw [hl, hl]; exact hper p.1 p.2)
    exact ⟨n, by linarith⟩
  have hb' : ∀ u : ℝ, ∃ n : ℤ, θ (b, u) - η u = n * (2 * π) := by
    intro u
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
      (show Circle.exp (θ (b, u)) = Circle.exp (η u) by rw [hl, hηl])
    exact ⟨n, by linarith⟩
  have h1 := eq_of_forall_mem_two_pi_multiples (by fun_prop) hd (a, t) (b, t)
  have h2 := eq_of_forall_mem_two_pi_multiples (by fun_prop) hb' (t + 1) t
  have h3 := hηp t
  dsimp only at h1 h2 ⊢
  linarith

end Canon
