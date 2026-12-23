import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Tilt
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightProfile

/-!
# Straight lines of profiles keep stars

Let two profiles with the same inflection be straight folds between the same first times, with
their critical points between these times and their critical values in a common gap of the
intervals of the last time, and with slopes at the inflection of the same sign.  Then so is each
profile on the straight line between them: where it does not rise its values lie in the gap.  So
the whole fold over the box stays a star fold.

## Main results

* `TangleGeneral.Higher.IsInflectedProfile.mem_of_deriv_nonpos`: the values where it descends.
* `TangleGeneral.Higher.isStraightFold_blend`, `isStarFold_blend`: **straight lines keep stars.**
-/

open Set Canon.Bordism CobordismLow
open CobordismLow.Sites (IsStraightFold IsStarFold spanFold)

noncomputable section

namespace TangleGeneral.Higher

/-- **Where a profile does not rise its values lie between its critical values.** -/
theorem IsInflectedProfile.mem_of_deriv_nonpos {μ : ℝ → ℝ} {x₀ : ℝ}
    (h : IsInflectedProfile μ x₀) {lo hi : ℝ} (hv : ∀ Y, deriv μ Y = 0 → μ Y ∈ Ioo lo hi) {X : ℝ}
    (hX : deriv μ X ≤ 0) : μ X ∈ Ioo lo hi := by
  have hc : deriv μ x₀ ≤ 0 := (h.deriv_le X).trans hX
  obtain ⟨⟨a, ha, hda⟩, b, hb, hdb⟩ := h.exists_critical hc
  have hcont : Continuous μ := h.contDiff.continuous
  have hdiff : Differentiable ℝ μ := h.contDiff.differentiable (by simp)
  rcases le_total x₀ X with hle | hle
  · refine ⟨(hv b hdb).1.trans_le (h.le_of_critical hb hdb hle), ?_⟩
    refine (antitoneOn_of_deriv_nonpos (convex_Icc x₀ X) hcont.continuousOn hdiff.differentiableOn
      (fun Z hZ ↦ ?_) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle).trans_lt
        ((h.ge_of_critical ha hda le_rfl).trans_lt (hv a hda).2)
    rw [interior_Icc] at hZ
    exact (h.strictMonoOn_deriv.monotoneOn hZ.1.le hle hZ.2.le).trans hX
  · refine ⟨?_, (h.ge_of_critical ha hda hle).trans_lt (hv a hda).2⟩
    refine ((hv b hdb).1.trans_le (h.le_of_critical hb hdb le_rfl)).trans_le
      (antitoneOn_of_deriv_nonpos (convex_Icc X x₀) hcont.continuousOn hdiff.differentiableOn
        (fun Z hZ ↦ ?_) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle)
    rw [interior_Icc] at hZ
    obtain ⟨hm, he⟩ := h.mirror
    have := hm.strictMonoOn_deriv.monotoneOn (mem_Ici.2 (neg_le_neg hZ.2.le))
      (mem_Ici.2 (neg_le_neg hle)) (neg_le_neg hZ.1.le)
    rw [he, he, neg_neg, neg_neg] at this
    exact this.trans hX

variable {P : Type} [TopologicalSpace P] {k : Fin 2 → ℕ} {D : MovingGrid P k}
  {μ ν : ℝ × P → ℝ} {p q : C(P, ℝ)} {ρ x₀ g₁ g₂ : P → ℝ}

/-- **Straight lines keep straight folds.** -/
theorem isStraightFold_blend (h : IsStraightFold D μ p q) (h' : IsStraightFold D ν p q)
    (hρ : ∀ s, ρ s ∈ Icc (0 : ℝ) 1)
    (hs : IsSmoothAlongFibres (fun z : ℝ × P ↦ (1 - ρ z.2) * μ z + ρ z.2 * ν z) univ)
    (hi : ∀ s, IsInflectedProfile (fun x ↦ μ (x, s)) (x₀ s))
    (hi' : ∀ s, IsInflectedProfile (fun x ↦ ν (x, s)) (x₀ s))
    (hsign : ∀ s, deriv (fun x ↦ μ (x, s)) (x₀ s) ≤ 0 ↔ deriv (fun x ↦ ν (x, s)) (x₀ s) ≤ 0)
    (hgap : ∀ s j, D.hi 1 j s ≤ g₁ s ∨ g₂ s ≤ D.lo 1 j s)
    (hwin : ∀ s, D.lo 1 0 s ≤ g₁ s ∧ g₂ s ≤ D.hi 1 (Fin.last _) s)
    (hv : ∀ s X, deriv (fun x ↦ μ (x, s)) X = 0 → μ (X, s) ∈ Ioo (g₁ s) (g₂ s))
    (hv' : ∀ s X, deriv (fun x ↦ ν (x, s)) X = 0 → ν (X, s) ∈ Ioo (g₁ s) (g₂ s)) :
    IsStraightFold D (fun z ↦ (1 - ρ z.2) * μ z + ρ z.2 * ν z) p q := by
  have hb : ∀ s, IsInflectedProfile (fun x ↦ (1 - ρ s) * μ (x, s) + ρ s * ν (x, s)) (x₀ s) :=
    fun s ↦ (hi s).blend (hi' s) (hρ s)
  have hd : ∀ s X, deriv (fun x ↦ (1 - ρ s) * μ (x, s) + ρ s * ν (x, s)) X =
      (1 - ρ s) * deriv (fun x ↦ μ (x, s)) X + ρ s * deriv (fun x ↦ ν (x, s)) X := fun s X ↦
    congrFun ((hi s).deriv_blend (hi' s) (ρ s)) X
  have hcomb : ∀ s {u v : ℝ}, 0 < u → 0 < v → 0 < (1 - ρ s) * u + ρ s * v := fun s {u v} hu hv ↦
    (convex_Ioi (0 : ℝ)) hu hv (sub_nonneg.2 (hρ s).2) (hρ s).1 (sub_add_cancel 1 _)
  -- where the line does not rise its values lie in the gap
  have hmem : ∀ s X, deriv (fun x ↦ (1 - ρ s) * μ (x, s) + ρ s * ν (x, s)) X ≤ 0 →
      (1 - ρ s) * μ (X, s) + ρ s * ν (X, s) ∈ Ioo (g₁ s) (g₂ s) := fun s X hX ↦ by
    refine (hb s).mem_of_deriv_nonpos (fun Y hY ↦ ?_) hX
    by_cases hc : deriv (fun x ↦ μ (x, s)) (x₀ s) ≤ 0
    · exact (hi s).blend_critical_mem (hi' s) hc ((hsign s).1 hc) (hv s) (hv' s) (hρ s) hY
    · rw [hd] at hY
      exact absurd hY (hcomb s ((not_le.1 hc).trans_le ((hi s).deriv_le Y))
        ((not_le.1 (mt (hsign s).2 hc)).trans_le ((hi' s).deriv_le Y))).ne'
  refine ⟨hs, fun s X ↦ (hb s).third X, h.inside, h.first, fun s X hX hX' ↦ ?_,
    fun s X hX hX' ↦ ?_, fun s X _ j hj ↦ ?_, fun s X _ hX ↦ ?_⟩
  · have hle : (1 - ρ s) * μ (X, s) + ρ s * ν (X, s) ∈ Iic (D.lo 1 0 s) :=
      (convex_Iic _) (mem_Iic.2 (h.left s X hX hX').1) (mem_Iic.2 (h'.left s X hX hX').1)
        (sub_nonneg.2 (hρ s).2) (hρ s).1 (sub_add_cancel 1 _)
    refine ⟨hle, ?_⟩
    rw [hd]
    exact hcomb s (h.left s X hX hX').2 (h'.left s X hX hX').2
  · have hle : (1 - ρ s) * μ (X, s) + ρ s * ν (X, s) ∈ Ici (D.hi 1 (Fin.last _) s) :=
      (convex_Ici _) (mem_Ici.2 (h.right s X hX hX').1) (mem_Ici.2 (h'.right s X hX hX').1)
        (sub_nonneg.2 (hρ s).2) (hρ s).1 (sub_add_cancel 1 _)
    refine ⟨hle, ?_⟩
    rw [hd]
    exact hcomb s (h.right s X hX hX').2 (h'.right s X hX hX').2
  · by_contra hle
    obtain ⟨h₁, h₂⟩ := hmem s X (not_lt.1 hle)
    obtain ⟨hj₁, hj₂⟩ := hj
    rcases hgap s j with e | e <;> linarith
  · exact Ioo_subset_Ioo (hwin s).1 (hwin s).2 (hmem s X hX.le)

/-- **Straight lines keep stars.** -/
theorem isStarFold_blend (h : IsStraightFold D μ p q) (h' : IsStraightFold D ν p q)
    (hρ : ∀ s, ρ s ∈ Icc (0 : ℝ) 1)
    (hs : IsSmoothAlongFibres (fun z : ℝ × P ↦ (1 - ρ z.2) * μ z + ρ z.2 * ν z) univ)
    (hi : ∀ s, IsInflectedProfile (fun x ↦ μ (x, s)) (x₀ s))
    (hi' : ∀ s, IsInflectedProfile (fun x ↦ ν (x, s)) (x₀ s))
    (hsign : ∀ s, deriv (fun x ↦ μ (x, s)) (x₀ s) ≤ 0 ↔ deriv (fun x ↦ ν (x, s)) (x₀ s) ≤ 0)
    (hgap : ∀ s j, D.hi 1 j s ≤ g₁ s ∨ g₂ s ≤ D.lo 1 j s)
    (hwin : ∀ s, D.lo 1 0 s ≤ g₁ s ∧ g₂ s ≤ D.hi 1 (Fin.last _) s)
    (hv : ∀ s X, deriv (fun x ↦ μ (x, s)) X = 0 → μ (X, s) ∈ Ioo (g₁ s) (g₂ s))
    (hv' : ∀ s X, deriv (fun x ↦ ν (x, s)) X = 0 → ν (X, s) ∈ Ioo (g₁ s) (g₂ s)) :
    IsStarFold D (fun z ↦ (1 - ρ z.2) * μ z + ρ z.2 * ν z)
      (spanFold D fun z ↦ (1 - ρ z.2) * μ z + ρ z.2 * ν z) :=
  (isStraightFold_blend h h' hρ hs hi hi' hsign hgap hwin hv hv').isStarFold

end TangleGeneral.Higher
