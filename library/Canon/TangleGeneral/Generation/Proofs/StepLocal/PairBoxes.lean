import Canon.TangleGeneral.Generation.Proofs.Pair.Narrower
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairBent

/-!
# Pair members in selected intervals

In selected intervals about its least slope a pair member is one again; in other selected
intervals it has no horizontal point.

## Main results

* `TangleGeneral.Generation.IsPairCurveIn.isInflectionAt_zero`: the least slope is an inflection.
* `TangleGeneral.Generation.IsPairMember.select`: selected intervals: the least slope decides.
-/

open Set Filter
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral

namespace Generation

variable {k : ℕ} {K K' : Fin (k + 1) → ℕ} {a b : ∀ i, Fin (K i + 1) → ℝ} {c : ∀ i, Fin (K i)}
  {D : Set ℝ} {γ : ℝ → Fin (k + 1) → ℝ}

/-- The least slope of a pair curve is an inflection. -/
theorem IsPairCurveIn.isInflectionAt_zero (h : IsPairCurveIn a b c D γ) :
    IsInflectionAt (γ '' D) (γ 0) := by
  intro p hp hp0 hpd hpD
  obtain ⟨d, -, -, -, e, -⟩ := h.slope_data hp hpd hpD h.zero_mem hp0
  have hmin : IsLocalMin (deriv fun u ↦ γ u (Fin.last k)) 0 := by
    filter_upwards [h.isOpen.mem_nhds h.zero_mem] with v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · exact le_rfl
    · exact (h.profile.deriv_zero_lt h.isOpen h.ordConnected h.zero_mem hv hv0).le
  rw [e, hmin.deriv_eq_zero, mul_zero]

variable (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (hlt : ∀ i j, a i j < b i j)
  (ha : ∀ i, Monotone (a i)) (hb : ∀ i, Monotone (b i))
include hlt ha hb

/-- **A pair member in selected intervals** is one again, with an inflection between the middles
of the outer ones, or has neither such an inflection nor a horizontal point. -/
theorem IsPairMember.select {S : Set (Fin (k + 1) → ℝ)}
    {w : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ} (h : IsPairMember a b S w) :
    (∃ y ∈ S, IsInflectionAt S y ∧ ∀ i, y i ∈ Ioo ((a i (g i 0) + b i (g i 0)) / 2)
        ((a i (g i (Fin.last _)) + b i (g i (Fin.last _))) / 2)) ∧
      IsPairMember (fun i j ↦ a i (g i j)) (fun i j ↦ b i (g i j))
        (S ∩ {y | ∀ i, y i ∈ Ioo (a i (g i 0)) (b i (g i (Fin.last _)))}) w ∨
      (∀ y ∈ S, IsInflectionAt S y → ¬ ∀ i, y i ∈ Ioo ((a i (g i 0) + b i (g i 0)) / 2)
        ((a i (g i (Fin.last _)) + b i (g i (Fin.last _))) / 2)) ∧
      ∀ y ∈ S, (∀ i, y i ∈ Ioo (a i (g i 0)) (b i (g i (Fin.last _)))) →
        ∀ p : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ p 0 → p 0 = y → deriv p 0 ≠ 0 →
          (∀ᶠ t in 𝓝 0, p t ∈ S) → deriv (fun t ↦ p t (Fin.last k)) 0 ≠ 0 := by
  obtain ⟨c, D, γ, hγ, rfl, hw⟩ := h
  have hgap : ∀ i, γ 0 i ∈ Ioo (b i (c i).castSucc) (a i (c i).succ) := fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact ⟨hγ.profile.above 0 hγ.zero_mem le_rfl, hγ.profile.below 0 hγ.zero_mem le_rfl⟩
    | cast i => exact hγ.cell 0 hγ.zero_mem i
  by_cases hin : ∀ i, g i 0 ≤ (c i).castSucc ∧ (c i).castSucc < g i (Fin.last _)
  · choose d hd hd' using fun i ↦ exists_castSucc_succ
      (P := fun j ↦ g i j ≤ (c i).castSucc) (hin i).1 (hin i).2.not_ge
    refine Or.inl ?_
    have hlow : ∀ i, b i (g i (d i).castSucc) ≤ b i (c i).castSucc := fun i ↦ hb i (hd i)
    have hup : ∀ i, a i (c i).succ ≤ a i (g i (d i).succ) := fun i ↦
      ha i (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 (hd' i)))
    have hl : ∀ i, a i (g i 0) < b i (g i (d i).castSucc) := fun i ↦
      (hlt i _).trans_le (hb i ((g i).monotone (Fin.zero_le _)))
    have hr : ∀ i, a i (g i (d i).succ) < b i (g i (Fin.last _)) := fun i ↦
      (hlt i _).trans_le (hb i ((g i).monotone (Fin.le_last _)))
    refine ⟨⟨γ 0, mem_image_of_mem γ hγ.zero_mem, hγ.isInflectionAt_zero, fun i ↦ ?_⟩, ?_⟩
    · have h₁ := hlt i (g i 0)
      have h₂ := hlt i (g i (Fin.last _))
      have h₃ : b i (g i 0) ≤ b i (c i).castSucc := hb i (hin i).1
      have h₄ : a i (c i).succ ≤ a i (g i (Fin.last _)) :=
        ha i (Fin.castSucc_lt_iff_succ_le.1 (hin i).2)
      exact ⟨by linarith [(hgap i).1], by linarith [(hgap i).2]⟩
    exact hγ.isPairMember_inter_box (lo := fun i j ↦ a i (g i j)) (hi := fun i j ↦ b i (g i j))
      hlow hup hl hr (ha _ (Fin.zero_le _)) (hb _ (Fin.le_last _)) hw
  · refine Or.inr ⟨?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩ hinf hmid
      obtain rfl := hγ.eq_zero_of_isInflectionAt hv hinf
      obtain ⟨i, hi'⟩ := not_forall.1 hin
      have h₁ := hlt i (g i 0)
      have h₂ := hlt i (g i (Fin.last _))
      rcases not_and_or.1 hi' with h | h
      · have h₃ : a i (c i).succ ≤ a i (g i 0) :=
          ha i (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h))
        linarith [(hmid i).1, (hgap i).2]
      · have h₃ : b i (g i (Fin.last _)) ≤ b i (c i).castSucc := hb i (not_lt.1 h)
        linarith [(hmid i).2, (hgap i).1]
    rintro y ⟨v, hv, rfl⟩ hy p hp hp0 hpd hpS
    obtain ⟨i, hi'⟩ := not_forall.1 hin
    have hout : (a i (c i).succ ≤ γ v i ∨ γ v i ≤ b i (c i).castSucc) := by
      rcases not_and_or.1 hi' with h | h
      · exact Or.inl ((ha i (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h))).trans (hy i).1.le)
      · exact Or.inr ((hy i).2.le.trans (hb i (not_lt.1 h)))
    induction i using Fin.lastCases with
    | cast i =>
      rcases hout with h | h
      · exact absurd (hγ.cell v hv i).2 h.not_gt
      · exact absurd (hγ.cell v hv i).1 h.not_gt
    | last =>
      obtain ⟨α, hα, hα0, hαd, he⟩ := hγ.exists_comp hp hpd hpS hv hp0
      have hd : 0 < deriv (fun u ↦ γ u (Fin.last k)) v := by
        rcases hout with h | h
        · exact hγ.profile.deriv_pos_of_ge hγ.isOpen hγ.ordConnected hγ.zero_mem hv h
        · exact hγ.profile.deriv_pos_of_le hγ.isOpen hγ.ordConnected hγ.zero_mem hv h
      have hγd : HasDerivAt (fun u ↦ γ u (Fin.last k))
          (deriv (fun u ↦ γ u (Fin.last k)) v) (α 0) := by
        rw [hα0]
        exact hasDerivAt_deriv_of_mem hγ.isOpen hγ.profile.smooth hv
      have := ((hγd.comp (0 : ℝ) (hα.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq
        (he.fun_comp fun y ↦ y (Fin.last k))).deriv
      refine this.trans_ne ?_
      exact mul_ne_zero hd.ne' hαd

end Generation

end TangleGeneral
