/-
A flow has no free ends outside its leaves.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Flows
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Graphs
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Order.IntermediateValue

/-!
# The valence of a flow

At a point that is no prescribed leaf a graph with a flow has at least two directions: inside an
arc the parameter would have to turn round on a single half line, and at an end a second arc would
share infinitely many points with the first.

* `HandleCalculus.Shadow.IsFlow.two_le_card`: the statement.
-/

noncomputable section

open Set Filter Topology

namespace HandleCalculus.Shadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Γ R : Set E} {p : E → ℝ}
  {𝒜 : Finset (Set E × (E → ℝ))} {x : E} {D : Finset E}

/-- Outside the leaves a flow has two or more directions at each point. -/
theorem IsFlow.two_le_card (h : IsFlow Γ R p 𝒜) (hx : x ∈ Γ) (hxR : x ∉ R)
    (hD : IsStarAt Γ x D) : 2 ≤ D.card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, hxa⟩ := h.exists_mem hx
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hD.2
  obtain ⟨δ, hδ⟩ : D.Nonempty := by
    obtain ⟨δ, hδ, -⟩ := (hball (Metric.mem_ball_self hρ)).1 hx
    exact ⟨δ, hδ⟩
  have hDδ : ∀ d ∈ D, d = δ := fun d hd => Finset.card_le_one.1 (by omega) d hd δ hδ
  have hδ0 : δ ≠ 0 := fun e => hD.1.1 (e ▸ hδ)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hδ0
  -- the height along the half line
  have hray : ∀ y ∈ Γ, y ∈ Metric.ball x ρ → 0 ≤ ℓ (y - x) ∧ y = x + ℓ (y - x) • δ :=
    fun y hy hyb => by
      obtain ⟨d, hd, t, ht, rfl⟩ := (hball hyb).1 hy
      rw [hDδ d hd, add_sub_cancel_left, map_smul, hℓ, smul_eq_mul, mul_one]
      exact ⟨ht, rfl⟩
  -- an arc at the point, read on the half line
  have key : ∀ b ∈ 𝒜, x ∈ b.1 → ∀ u ∈ Icc (0 : ℝ) 1, u ≠ b.2 x → ∃ c : ℝ, 0 < c ∧
      ∀ r ∈ Ioc 0 c, x + r • δ ∈ b.1 ∧ b.2 (x + r • δ) ∈ uIcc (b.2 x) u := by
    intro b hb hxb u hu hne
    set γ := Function.invFunOn b.2 b.1
    have hleft : LeftInvOn γ b.2 b.1 := (h.injective b hb).leftInvOn_invFunOn
    have hγc : ContinuousOn γ (Icc 0 1) := h.image_eq b hb ▸
      Jordan.continuousOn_invFunOn (h.compact b hb) (h.continuous b hb) (h.injective b hb)
    have hγmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ b.1 ∧ b.2 (γ s) = s := fun s hs => by
      rw [← h.image_eq b hb] at hs
      exact ⟨Function.invFunOn_mem hs, Function.invFunOn_eq hs⟩
    have hτ : b.2 x ∈ Icc (0 : ℝ) 1 := h.image_eq b hb ▸ mem_image_of_mem _ hxb
    have hx0 : γ (b.2 x) = x := hleft hxb
    obtain ⟨η, hη, hηball⟩ := Metric.continuousWithinAt_iff.1 (hγc _ hτ) ρ hρ
    -- a parameter near `b.2 x` towards `u`
    obtain ⟨θ, hθ, hθ'⟩ : ∃ θ : ℝ, θ ∈ Ioc (0 : ℝ) 1 ∧ θ * |u - b.2 x| < η := by
      have hpos : 0 < |u - b.2 x| := abs_pos.2 (sub_ne_zero.2 hne)
      refine ⟨min 1 (η / (2 * |u - b.2 x|)), ⟨lt_min one_pos (by positivity), min_le_left _ _⟩,
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le) ?_⟩
      rw [div_mul_eq_mul_div, mul_comm (2 : ℝ), ← div_div, mul_div_assoc, div_self hpos.ne']
      linarith
    set v := b.2 x + θ * (u - b.2 x)
    have hv : v ∈ uIcc (b.2 x) u := by
      refine (convex_uIcc (b.2 x) u).add_smul_sub_mem left_mem_uIcc right_mem_uIcc
        ⟨hθ.1.le, hθ.2⟩
    have hsub : uIcc (b.2 x) v ⊆ Icc (0 : ℝ) 1 :=
      (uIcc_subset_uIcc left_mem_uIcc hv).trans (uIcc_subset_Icc hτ hu)
    have hnear : ∀ s ∈ uIcc (b.2 x) v, γ s ∈ Metric.ball x ρ := fun s hs => by
      rw [Metric.mem_ball, ← hx0]
      refine hηball (hsub hs) (lt_of_le_of_lt ?_ hθ')
      rw [Real.dist_eq]
      refine (abs_sub_left_of_mem_uIcc hs).trans (le_of_eq ?_)
      rw [show v - b.2 x = θ * (u - b.2 x) by simp [v], abs_mul, abs_of_pos hθ.1]
    have hfc : ContinuousOn (fun s => ℓ (γ s - x)) (uIcc (b.2 x) v) :=
      ℓ.continuous.comp_continuousOn ((hγc.mono hsub).sub continuousOn_const)
    have hv0 : 0 < ℓ (γ v - x) := by
      obtain ⟨h0, he⟩ := hray _ (h.subset hb (hγmem v (hsub right_mem_uIcc)).1)
        (hnear v right_mem_uIcc)
      refine h0.lt_of_ne fun e => ?_
      rw [← e, zero_smul, add_zero] at he
      have := (hγmem v (hsub right_mem_uIcc)).2
      rw [he] at this
      exact mul_ne_zero hθ.1.ne' (sub_ne_zero.2 hne) (by simp only [v] at this; linarith)
    refine ⟨_, hv0, fun r hr => ?_⟩
    obtain ⟨s, hs, hsr⟩ := intermediate_value_uIcc hfc (show r ∈ uIcc _ _ from by
      rw [hx0, sub_self, map_zero]
      exact Icc_subset_uIcc (Ioc_subset_Icc_self hr))
    simp only at hsr
    obtain ⟨-, he⟩ := hray _ (h.subset hb (hγmem s (hsub hs)).1) (hnear s hs)
    rw [hsr] at he
    rw [← he, (hγmem s (hsub hs)).2]
    exact ⟨(hγmem s (hsub hs)).1, uIcc_subset_uIcc left_mem_uIcc hv hs⟩
  have hτ : a.2 x ∈ Icc (0 : ℝ) 1 := h.image_eq a ha ▸ mem_image_of_mem _ hxa
  by_cases hend : a.2 x = 0 ∨ a.2 x = 1
  · -- two arcs along one half line
    obtain ⟨b, hb, hba, hxb⟩ := h.inner a ha x hxa hxR hend
    obtain ⟨b', hb', hne'⟩ : ∃ u ∈ Icc (0 : ℝ) 1, u ≠ b.2 x := by
      by_cases h0 : b.2 x = 0
      · exact ⟨1, by simp, by simp [h0]⟩
      · exact ⟨0, by simp, Ne.symm h0⟩
    obtain ⟨a', ha', hna⟩ : ∃ u ∈ Icc (0 : ℝ) 1, u ≠ a.2 x := by
      rcases hend with e | e
      · exact ⟨1, by simp, by simp [e]⟩
      · exact ⟨0, by simp, by simp [e]⟩
    obtain ⟨c, hc, hca⟩ := key a ha hxa a' ha' hna
    obtain ⟨c', hc', hcb⟩ := key b hb hxb b' hb' hne'
    set m := min c c'
    have hm : 0 < m := lt_min hc hc'
    have hcommon : ∀ r ∈ Ioc 0 m, a.2 (x + r • δ) = 0 ∨ a.2 (x + r • δ) = 1 := fun r hr =>
      h.meet a ha b hb (Ne.symm hba) _ (hca r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).1
        (hcb r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩).1
    have hdiff : ∀ r r' : ℝ, r ∈ Ioc 0 m → r' ∈ Ioc 0 m → r ≠ r' →
        a.2 (x + r • δ) ≠ a.2 (x + r' • δ) := fun r r' hr hr' hrr e =>
      hrr (smul_left_injective ℝ hδ0 (add_left_cancel (h.injective a ha
        (hca r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).1
        (hca r' ⟨hr'.1, hr'.2.trans (min_le_left _ _)⟩).1 e)))
    have h1 : m ∈ Ioc 0 m := ⟨hm, le_rfl⟩
    have h2 : m / 2 ∈ Ioc 0 m := ⟨by linarith, by linarith⟩
    have h3 : m / 3 ∈ Ioc 0 m := ⟨by linarith, by linarith⟩
    have d12 := hdiff _ _ h1 h2 (by linarith)
    have d13 := hdiff _ _ h1 h3 (by linarith)
    have d23 := hdiff _ _ h2 h3 (by linarith)
    rcases hcommon _ h1 with e1 | e1 <;> rcases hcommon _ h2 with e2 | e2 <;>
      rcases hcommon _ h3 with e3 | e3 <;> first
        | exact d12 (e1.trans e2.symm) | exact d13 (e1.trans e3.symm)
        | exact d23 (e2.trans e3.symm)
  · -- one arc turning round
    push Not at hend
    obtain ⟨c, hc, hca⟩ := key a ha hxa 0 (by simp) (Ne.symm hend.1)
    obtain ⟨c', hc', hcb⟩ := key a ha hxa 1 (by simp) (Ne.symm hend.2)
    obtain ⟨-, h1⟩ := hca (min c c') ⟨lt_min hc hc', min_le_left _ _⟩
    obtain ⟨hm, h2⟩ := hcb (min c c') ⟨lt_min hc hc', min_le_right _ _⟩
    rw [uIcc_of_ge hτ.1] at h1
    rw [uIcc_of_le hτ.2] at h2
    have e : a.2 (x + min c c' • δ) = a.2 x := le_antisymm h1.2 h2.1
    have := h.injective a ha hm hxa e
    rw [add_eq_left, smul_eq_zero] at this
    exact hδ0 (this.resolve_left (lt_min hc hc').ne')

end HandleCalculus.Shadow
