import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Isotopy

/-!
# Free involutions of the circle

An orientation-preserving free involution of the circle is conjugate to the half turn: the mean
of the angle and the angle of the image is an angle in which it is the half turn.

## Main results

* `exists_circle_diffeomorph_of_lift`: an increasing map of the line commuting with a turn gives
  an orientation-preserving diffeomorphism of the circle;
* `exists_conj_halfTurn`: free involutions are conjugate to the half turn.
-/

open Set Function Filter
open scoped Manifold ContDiff Real

noncomputable section

namespace Canon.TQFT

/-- An increasing smooth map of the line commuting with the translation by `2π` gives an
orientation-preserving diffeomorphism of the circle. -/
theorem exists_circle_diffeomorph_of_lift {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hpos : ∀ t, 0 < deriv G t) (hper : ∀ t, G (t + 2 * π) = G t + 2 * π) :
    ∃ Γ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      IsOrientationPreserving circleOrientation circleOrientation Γ ∧
        ∀ t, Γ (Circle.exp t) = Circle.exp (G t) := by
  have hn : ∀ (m : ℤ) t, G (t + m * (2 * π)) = G t + m * (2 * π) := fun m t ↦ by
    have h : Periodic (fun u ↦ G u - u) (2 * π) := fun u ↦ by
      show G (u + 2 * π) - (u + 2 * π) = G u - u
      rw [hper]
      ring
    have h' : G (t + m * (2 * π)) - (t + m * (2 * π)) = G t - t := h.int_mul m t
    linarith
  set f : Circle → Circle := fun z ↦ Circle.exp (G (Complex.arg z))
  have hf : ∀ t, f (Circle.exp t) = Circle.exp (G t) := fun t ↦ by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    show Circle.exp (G (Complex.arg (Circle.exp t))) = _
    rw [hm, hn]
    exact Circle.exp_eq_exp.2 ⟨m, rfl⟩
  have hexp : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t := fun t ↦
    contMDiff_circleExp.mdifferentiableAt (n := 1) one_ne_zero
  have hor : IsOrientationPreserving ManifoldOrientation.real circleOrientation
      (Circle.exp ∘ G) :=
    isOrientationPreserving_circleExp.comp (fun t ↦ preservesOrientationAt_line_of_deriv_pos
      (hpos t)) hexp (hG.contMDiff.mdifferentiable (by simp))
  have hgl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (Circle.exp ∘ G) :=
    isLocalDiffeomorph_of_bijective_mfderiv (contMDiff_circleExp.comp hG.contMDiff)
      fun t ↦ (hor t).bijective
  have hfl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ f := fun z ↦ by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine (isLocalDiffeomorph_circleExp t).of_comp_right ?_
    rw [show f ∘ Circle.exp = Circle.exp ∘ G from funext hf]
    exact hgl t
  have hfo : IsOrientationPreserving circleOrientation circleOrientation f := fun z ↦ by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine PreservesOrientationAt.of_comp_right (isOrientationPreserving_circleExp t) ?_
      ((hfl _).mdifferentiableAt (by simp)) (hexp t)
    rw [show f ∘ Circle.exp = Circle.exp ∘ G from funext hf]
    exact hor t
  have hmono : StrictMono G := strictMono_of_deriv_pos hpos
  have hbij : Bijective f := by
    refine ⟨fun z w h ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Circle.exp_surjective z
      obtain ⟨b, rfl⟩ := Circle.exp_surjective w
      rw [hf, hf] at h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      exact Circle.exp_eq_exp.2 ⟨m, hmono.injective (hm.trans (hn m b).symm)⟩
    · obtain ⟨c, rfl⟩ := Circle.exp_surjective w
      have h2π : (0 : ℝ) < 2 * π := by positivity
      set m := ⌊(c - G 0) / (2 * π)⌋
      have hm₁ := Int.floor_le ((c - G 0) / (2 * π))
      have hm₂ := Int.lt_floor_add_one ((c - G 0) / (2 * π))
      rw [le_div_iff₀ h2π] at hm₁
      rw [div_lt_iff₀ h2π] at hm₂
      obtain ⟨u, -, hu⟩ := intermediate_value_Icc (f := G)
        (show (0 : ℝ) + m * (2 * π) ≤ 0 + m * (2 * π) + 2 * π by linarith)
        hG.continuous.continuousOn
        (show c ∈ Icc (G (0 + m * (2 * π))) (G (0 + m * (2 * π) + 2 * π)) by
          rw [hper, hn]; exact ⟨by linarith, by linarith⟩)
      exact ⟨Circle.exp u, (hf u).trans (by rw [hu])⟩
  exact ⟨hfl.diffeomorphOfBijective hbij, hfo, hf⟩

/-- A free orientation-preserving involution of the circle is conjugate to the half turn. -/
theorem exists_conj_halfTurn {ν : Circle → Circle} (hν : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ ν)
    (hor : IsOrientationPreserving circleOrientation circleOrientation ν)
    (hinv : ∀ z, ν (ν z) = z) (hfree : ∀ z, ν z ≠ z) :
    ∃ h : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      IsOrientationPreserving circleOrientation circleOrientation h ∧
        ∀ z, h (ν z) = Circle.exp π * h z := by
  obtain ⟨F₀, hF₀, hF₀pos, hF₀l, hF₀p⟩ :=
    exists_lift_circle hν (LeftInverse.injective hinv) hor
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hne : ∀ (t : ℝ) (m : ℤ), F₀ t - t ≠ m * (2 * π) := fun t m h ↦
    hfree (Circle.exp t) <| (hF₀l t).symm.trans (Circle.exp_eq_exp.2 ⟨m, by linarith⟩)
  set k : ℤ := ⌊F₀ 0 / (2 * π)⌋
  set F : ℝ → ℝ := fun t ↦ F₀ t - k * (2 * π)
  have hFl : ∀ t, Circle.exp (F t) = ν (Circle.exp t) := fun t ↦
    (Circle.exp_eq_exp.2 ⟨-k, by simp [F]; ring⟩).trans (hF₀l t)
  have hk₁ : (k : ℝ) * (2 * π) ≤ F₀ 0 := by
    have := Int.floor_le (F₀ 0 / (2 * π))
    rwa [le_div_iff₀ h2π] at this
  have hk₂ : F₀ 0 < (k + 1) * (2 * π) := by
    have := Int.lt_floor_add_one (F₀ 0 / (2 * π))
    rwa [div_lt_iff₀ h2π] at this
  have hgap : ∀ t, F t - t ∈ Ioo 0 (2 * π) := by
    intro t
    by_contra hout
    have hcont : ContinuousOn (fun s ↦ F₀ s - s) univ :=
      (hF₀.continuous.sub continuous_id).continuousOn
    have hmem : ∃ m : ℤ, (m : ℝ) * (2 * π) ∈ uIcc (F₀ 0 - 0) (F₀ t - t) := by
      rcases not_and_or.1 hout with h | h
      · refine ⟨k, mem_uIcc_of_ge ?_ ?_⟩ <;> simp only [F, not_lt] at h <;> linarith
      · refine ⟨k + 1, mem_uIcc_of_le ?_ ?_⟩ <;> simp only [F, not_lt] at h <;> push_cast <;>
          linarith
    obtain ⟨m, hm⟩ := hmem
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (hcont.mono (subset_univ _)) hm
    exact hne s m hs
  have hFd : ∀ t, HasDerivAt F (deriv F₀ t) t := fun t ↦
    ((hF₀.differentiable (by simp) t).hasDerivAt).sub_const _
  set G : ℝ → ℝ := fun t ↦ (t + F t) / 2
  obtain ⟨h, hho, hh⟩ := exists_circle_diffeomorph_of_lift (G := G)
    ((contDiff_id.add (hF₀.sub contDiff_const)).div_const 2)
    (fun t ↦ by
      have hd : HasDerivAt G ((1 + deriv F₀ t) / 2) t :=
        ((hasDerivAt_id t).add (hFd t)).div_const 2
      rw [hd.deriv]
      linarith [hF₀pos t])
    (fun t ↦ by simp only [G, F, hF₀p]; ring)
  refine ⟨h, hho, fun z ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [← hFl, hh, hh, ← Circle.exp_add]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (F (F t)) = Circle.exp t by
    rw [hFl, hFl, hinv])
  have h₁ := hgap t
  have h₂ := hgap (F t)
  have hm₁ : (0 : ℝ) < m := by nlinarith [h₁.1, h₂.1, Real.pi_pos]
  have hm₂ : (m : ℝ) < 2 := by nlinarith [h₁.2, h₂.2, Real.pi_pos]
  have hm₃ : m = 1 := by
    have h₃ : (0 : ℤ) < m := by exact_mod_cast hm₁
    have h₄ : m < 2 := by exact_mod_cast hm₂
    omega
  refine congrArg Circle.exp ?_
  simp only [G]
  rw [hm, hm₃]
  push_cast
  ring

end Canon.TQFT
