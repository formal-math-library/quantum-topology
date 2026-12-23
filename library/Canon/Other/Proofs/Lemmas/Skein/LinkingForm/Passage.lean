import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Circuit
import Canon.Other.Proofs.Lemmas.Topology.BandWinding

/-!
# The winding picked up along an arc of a simple loop

If a nowhere vanishing function has a logarithm on a simple loop off an arc, its winding along
the loop is how much a logarithm on the arc grows more than that logarithm, up to a sign that
depends only on the loop and the arc.
-/

noncomputable section

open Set Filter
open scoped Topology Real

namespace Canon

variable {E : Type*} [TopologicalSpace E] [T2Space E]

/-- The winding along a simple loop of a function with a logarithm off an arc of the loop: a sign
that says in which direction the loop runs through the arc, times the excess along the arc. -/
theorem IsSimpleLoop.exists_passage {γ : ℝ → E} (hγ : IsSimpleLoop γ) (α : C(ℝ, E))
    (hα : InjOn α (Icc 0 1)) (hsub : α '' Icc 0 1 ⊆ range γ) :
    ∃ ε : ℤˣ, ∀ {h Λ : E → ℂ} {μ : ℝ → ℂ} {k j : ℤ},
      ContinuousOn Λ (range γ \ α '' Ioo 0 1) →
      (∀ x ∈ range γ \ α '' Ioo 0 1, Complex.exp (Λ x) = h x) →
      ContinuousOn μ (Icc 0 1) → (∀ u ∈ Icc (0 : ℝ) 1, Complex.exp (μ u) = h (α u)) →
      μ 1 - μ 0 - (Λ (α 1) - Λ (α 0)) = j * (2 * π * Complex.I) →
      HasLogShift (fun t => h (γ t)) k → k = ε * j := by
  have hc : Skein.IsCircuit (⟨γ, hγ.continuous⟩ : C(ℝ, E)) := ⟨hγ.periodic, hγ.eq_imp⟩
  obtain ⟨a, ha⟩ := hsub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨θ, hθ0, hθ, himg, hne, hlo, hhi⟩ := hc.exists_lift_arc α hα hsub ha
  simp only [ContinuousMap.coe_mk] at hθ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hends : ∀ w ∈ Icc (0 : ℝ) 1, θ w = a ∨ θ w = θ 1 → w = 0 ∨ w = 1 := by
    intro w hw h
    refine h.imp (fun e => hα hw h0 ?_) fun e => hα hw h1 ?_
    · rw [← hθ w hw, e, ← hθ 0 h0, hθ0]
    · rw [← hθ w hw, e, hθ 1 h1]
  -- times between the arc and its next copy lead off the arc
  have hoff : ∀ t, max a (θ 1) ≤ t → t ≤ min a (θ 1) + 1 → γ t ∉ α '' Ioo 0 1 := by
    rintro t ht ht' ⟨w, hw, e⟩
    have hw' := Ioo_subset_Icc_self hw
    obtain ⟨m, hm⟩ := hγ.eq_imp (θ w) t (by rw [hθ w hw', e])
    have hin : θ w ∈ uIcc a (θ 1) := himg ▸ mem_image_of_mem θ hw'
    have hstrict : θ w ≠ a ∧ θ w ≠ θ 1 := by
      constructor <;> intro e' <;> rcases hends w hw' (by simp [e']) with r | r <;>
        simp [r] at hw
    obtain ⟨hin₁, hin₂⟩ := (show min a (θ 1) < θ w ∧ θ w < max a (θ 1) by
      rcases le_total a (θ 1) with hle | hle <;> simp only [hle, min_eq_left, min_eq_right,
          max_eq_left, max_eq_right, uIcc_of_le, uIcc_of_ge, mem_Icc] at hin ⊢ <;>
        exact ⟨lt_of_le_of_ne hin.1 (by tauto), lt_of_le_of_ne hin.2 (by tauto)⟩)
    have h1 : (0 : ℝ) < m := by linarith
    have h2 : (m : ℝ) < 1 := by linarith
    have h1' : 0 < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    omega
  refine ⟨if a < θ 1 then 1 else -1, fun {h Λ μ k j} hΛ heΛ hμ heμ hexc hk => ?_⟩
  obtain ⟨η, hη, heη, hper⟩ := hk
  simp only at heη
  have harc := eqOn_const_of_exp_eq (c := 1) (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    ((hη.comp θ.continuous).continuousOn.sub hμ) (fun u hu => by
      rw [Pi.sub_apply, Function.comp_apply, Complex.exp_sub, heη, heμ u hu, hθ u hu, div_self]
      exact heμ u hu ▸ Complex.exp_ne_zero _) 0 h0 1 h1
  simp only [Pi.sub_apply, Function.comp_apply, hθ0] at harc
  have hout := eqOn_const_of_exp_eq (c := 1)
    (isPreconnected_Icc (a := max a (θ 1)) (b := min a (θ 1) + 1))
    (hη.continuousOn.sub (hΛ.comp hγ.continuous.continuousOn fun t ht =>
      ⟨mem_range_self t, hoff t ht.1 ht.2⟩))
    (fun t ht => by
      rw [Pi.sub_apply, Function.comp_apply, Complex.exp_sub, heη,
        heΛ _ ⟨mem_range_self t, hoff t ht.1 ht.2⟩, div_self]
      exact heη t ▸ Complex.exp_ne_zero _)
  have hle : max a (θ 1) ≤ min a (θ 1) + 1 := by
    rcases le_total a (θ 1) with h | h <;> simp only [h, min_eq_left, min_eq_right, max_eq_left,
      max_eq_right] <;> linarith
  have hjump := hout _ ⟨le_rfl, hle⟩ _ ⟨hle, le_rfl⟩
  simp only [Pi.sub_apply, Function.comp_apply] at hjump
  have hγa : γ a = α 0 := ha
  refine Int.cast_injective (α := ℂ)
    (mul_right_cancel₀ (b := 2 * π * Complex.I) (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) ?_)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [max_eq_left hlt.le, min_eq_right hlt.le, hγ.periodic, hθ 1 h1, hγa, hper] at hjump
    rw [if_neg (not_lt.2 hlt.le), Units.val_neg, Units.val_one]
    push_cast
    linear_combination -hjump + harc - hexc
  · rw [max_eq_right hlt.le, min_eq_left hlt.le, hγ.periodic, hθ 1 h1, hγa, hper] at hjump
    rw [if_pos hlt, Units.val_one]
    push_cast
    linear_combination -hjump - harc + hexc

end Canon

end
