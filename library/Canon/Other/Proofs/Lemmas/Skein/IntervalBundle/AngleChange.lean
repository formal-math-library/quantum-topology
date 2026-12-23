import Canon.Other.Proofs.Lemmas.Skein.CircleLift
import Mathlib.Topology.Order.ProjIcc

/-!
# The number of turns of a path in the circle

For a path in the circle on a closed interval a lift to the line increases by a number that does
not depend on the lift. Divided by `2π` it is the number of turns of the path. It is additive
under concatenation and under products, changes sign with the direction, and is the same for two
paths joined by a homotopy that keeps the quotient of the values at the ends.
-/

noncomputable section

open Set Function Real
open scoped Topology

namespace Canon.Skein

variable {g g' : ℝ → Circle} {θ : ℝ → ℝ} {a b c : ℝ}

open Classical in
/-- The number of turns of `g` from `a` to `b`: the increase of a lift, divided by `2π`. -/
def angleChange (g : ℝ → Circle) (a b : ℝ) : ℝ :=
  if h : ∃ θ : ℝ → ℝ, ContinuousOn θ (uIcc a b) ∧ ∀ t ∈ uIcc a b, Circle.exp (θ t) = g t then
    (h.choose b - h.choose a) / (2 * π) else 0

/-- Any lift computes the number of turns. -/
lemma angleChange_eq (hθ : ContinuousOn θ (uIcc a b))
    (hl : ∀ t ∈ uIcc a b, Circle.exp (θ t) = g t) :
    angleChange g a b = (θ b - θ a) / (2 * π) := by
  have h : ∃ η : ℝ → ℝ, ContinuousOn η (uIcc a b) ∧
      ∀ t ∈ uIcc a b, Circle.exp (η t) = g t := ⟨θ, hθ, hl⟩
  rw [angleChange, dif_pos h]
  obtain ⟨hη, hηl⟩ := h.choose_spec
  have : PreconnectedSpace (uIcc a b) :=
    Subtype.preconnectedSpace isPreconnected_uIcc
  have key := eq_of_forall_mem_two_pi_multiples (X := uIcc a b)
    (f := fun t => h.choose t - θ t) (hη.domRestrict.sub hθ.domRestrict) (fun t => by
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hηl t t.2).trans (hl t t.2).symm)
      exact ⟨n, by linarith⟩) ⟨b, right_mem_uIcc⟩ ⟨a, left_mem_uIcc⟩
  simp only at key
  congr 1
  linarith

/-- A continuous path in the circle has a lift on its interval. -/
lemma exists_circleLift (hg : ContinuousOn g (uIcc a b)) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ t ∈ uIcc a b, Circle.exp (θ t) = g t := by
  have hle : min a b ≤ max a b := min_le_max
  obtain ⟨θ, hθ, hl⟩ := exists_continuous_circleExp_lift (A := ℝ)
    (g := fun t => g (projIcc (min a b) (max a b) hle t))
    (hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t =>
      (projIcc (min a b) (max a b) hle t).2)
  refine ⟨θ, hθ, fun t ht => ?_⟩
  rw [hl t, projIcc_of_mem hle ht]

/-- The path from `a` to itself does not turn. -/
@[simp] lemma angleChange_self : angleChange g a a = 0 := by
  rw [angleChange]
  split_ifs <;> simp

/-- Reversed ends change the sign. -/
lemma angleChange_symm (hg : ContinuousOn g (uIcc a b)) :
    angleChange g b a = -angleChange g a b := by
  obtain ⟨θ, hθ, hl⟩ := exists_circleLift hg
  rw [angleChange_eq hθ.continuousOn hl,
    angleChange_eq hθ.continuousOn fun t ht => hl t (uIcc_comm a b ▸ ht)]
  ring

/-- The number of turns is additive in the interval. -/
lemma angleChange_add (hab : a ≤ b) (hbc : b ≤ c) (hg : ContinuousOn g (Icc a c)) :
    angleChange g a b + angleChange g b c = angleChange g a c := by
  rw [← uIcc_of_le (hab.trans hbc)] at hg
  obtain ⟨θ, hθ, hl⟩ := exists_circleLift hg
  have hsub : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ c → uIcc x y ⊆ uIcc a c := fun hx hxy hy => by
    rw [uIcc_of_le hxy, uIcc_of_le (hab.trans hbc)]
    exact Icc_subset_Icc hx hy
  rw [angleChange_eq hθ.continuousOn hl,
    angleChange_eq hθ.continuousOn fun t ht => hl t (hsub le_rfl hab hbc ht),
    angleChange_eq hθ.continuousOn fun t ht => hl t (hsub hab hbc le_rfl ht)]
  ring

/-- Only the values on the interval matter. -/
lemma angleChange_congr (h : EqOn g g' (uIcc a b)) : angleChange g a b = angleChange g' a b := by
  by_cases hg : ∃ θ : ℝ → ℝ, ContinuousOn θ (uIcc a b) ∧ ∀ t ∈ uIcc a b, Circle.exp (θ t) = g t
  · obtain ⟨θ, hθ, hl⟩ := hg
    rw [angleChange_eq hθ hl, angleChange_eq hθ fun t ht => (hl t ht).trans (h ht)]
  · have hg' : ¬∃ θ : ℝ → ℝ, ContinuousOn θ (uIcc a b) ∧
        ∀ t ∈ uIcc a b, Circle.exp (θ t) = g' t := fun ⟨θ, hθ, hl⟩ =>
      hg ⟨θ, hθ, fun t ht => (hl t ht).trans (h ht).symm⟩
    rw [angleChange, angleChange, dif_neg hg, dif_neg hg']

/-- A constant path does not turn. -/
lemma angleChange_of_const {z : Circle} (h : ∀ t ∈ uIcc a b, g t = z) :
    angleChange g a b = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, Circle.exp x = z := ⟨_, Circle.exp_arg z⟩
  rw [angleChange_eq (θ := fun _ => x) continuousOn_const fun t ht => hx.trans (h t ht).symm,
    sub_self, zero_div]

/-- The number of turns of a product is the sum. -/
lemma angleChange_mul (hg : ContinuousOn g (uIcc a b)) (hg' : ContinuousOn g' (uIcc a b)) :
    angleChange (fun t => g t * g' t) a b = angleChange g a b + angleChange g' a b := by
  obtain ⟨θ, hθ, hl⟩ := exists_circleLift hg
  obtain ⟨η, hη, hl'⟩ := exists_circleLift hg'
  rw [angleChange_eq hθ.continuousOn hl, angleChange_eq hη.continuousOn hl',
    angleChange_eq (θ := fun t => θ t + η t) (hθ.add hη).continuousOn fun t ht => by
      rw [Circle.exp_add, hl t ht, hl' t ht]]
  ring

/-- Conjugation changes the sign. -/
lemma angleChange_inv (hg : ContinuousOn g (uIcc a b)) :
    angleChange (fun t => (g t)⁻¹) a b = -angleChange g a b := by
  obtain ⟨θ, hθ, hl⟩ := exists_circleLift hg
  rw [angleChange_eq hθ.continuousOn hl,
    angleChange_eq (θ := fun t => -θ t) hθ.neg.continuousOn fun t ht => by
      rw [Circle.exp_neg, hl t ht]]
  ring

/-- A change of the parameter moves the ends only. -/
lemma angleChange_comp {h : ℝ → ℝ} (hh : ContinuousOn h (uIcc a b))
    (hmaps : MapsTo h (uIcc a b) (uIcc (h a) (h b)))
    (hg : ContinuousOn g (uIcc (h a) (h b))) :
    angleChange (g ∘ h) a b = angleChange g (h a) (h b) := by
  obtain ⟨θ, hθ, hl⟩ := exists_circleLift hg
  rw [angleChange_eq hθ.continuousOn hl]
  exact angleChange_eq (g := g ∘ h) (θ := θ ∘ h) (hθ.comp_continuousOn hh)
    fun t ht => hl _ (hmaps ht)

/-- Shifting the parameter moves the ends only. -/
lemma angleChange_comp_add (hg : Continuous g) (d : ℝ) :
    angleChange (fun t => g (t + d)) a b = angleChange g (a + d) (b + d) := by
  refine angleChange_comp (h := fun t => t + d) (by fun_prop) (fun t ht => ?_) hg.continuousOn
  simpa [mem_uIcc] using ht

/-- A path with equal values at the ends makes a whole number of turns. -/
lemma exists_int_angleChange_eq (hg : ContinuousOn g (uIcc a b)) (h : g a = g b) :
    ∃ n : ℤ, angleChange g a b = n := by
  obtain ⟨θ, hθ, hl⟩ := exists_circleLift hg
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
    ((hl b right_mem_uIcc).trans (h.symm.trans (hl a left_mem_uIcc).symm))
  refine ⟨n, ?_⟩
  rw [angleChange_eq hθ.continuousOn hl, hn]
  field_simp
  ring

/-- A periodic path makes as many turns on every interval of one period. -/
lemma angleChange_periodic (hg : Continuous g) (hp : Periodic g 1) (d : ℝ) :
    angleChange g d (d + 1) = angleChange g 0 1 := by
  obtain ⟨θ, hθ, hl⟩ := exists_continuous_circleExp_lift hg
  have h : ∀ t, ∃ n : ℤ, θ (t + 1) - θ t = n * (2 * π) := fun t => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hl (t + 1)).trans ((hp t).trans (hl t).symm))
    exact ⟨n, by linarith⟩
  rw [angleChange_eq hθ.continuousOn fun t _ => hl t,
    angleChange_eq hθ.continuousOn fun t _ => hl t]
  have := eq_of_forall_mem_two_pi_multiples (f := fun t => θ (t + 1) - θ t) (by fun_prop) h d 0
  simp only [zero_add] at this
  rw [this]

/-- A homotopy that keeps the quotient of the values at the two ends keeps the number of
turns. -/
theorem angleChange_of_homotopy {G : ℝ × ℝ → Circle}
    (hG : ContinuousOn G (Icc 0 1 ×ˢ uIcc a b))
    (hends : ∀ s ∈ Icc (0 : ℝ) 1, G (s, b) / G (s, a) = G (0, b) / G (0, a)) :
    angleChange (fun t => G (0, t)) a b = angleChange (fun t => G (1, t)) a b := by
  have hle : min a b ≤ max a b := min_le_max
  obtain ⟨θ, hθ, hl⟩ := exists_continuous_circleExp_lift (A := ℝ × ℝ)
    (g := fun p => G (projIcc 0 1 zero_le_one p.1, projIcc (min a b) (max a b) hle p.2))
    (hG.comp_continuous (by fun_prop) fun p =>
      ⟨(projIcc 0 1 zero_le_one p.1).2, (projIcc (min a b) (max a b) hle p.2).2⟩)
  have hl' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ uIcc a b, Circle.exp (θ (s, t)) = G (s, t) :=
    fun s hs t ht => by rw [hl, projIcc_of_mem _ hs, projIcc_of_mem hle ht]
  have hc : ∀ s : ℝ, Continuous fun t => θ (s, t) := fun s => by fun_prop
  rw [angleChange_eq (hc 0).continuousOn (hl' 0 (left_mem_Icc.2 zero_le_one)),
    angleChange_eq (hc 1).continuousOn (hl' 1 (right_mem_Icc.2 zero_le_one))]
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have key := eq_of_forall_mem_two_pi_multiples (X := Icc (0 : ℝ) 1)
    (f := fun s => θ (s, b) - θ (s, a) - (θ (0, b) - θ (0, a))) (by fun_prop) (fun s => by
      have e : Circle.exp (θ ((s : ℝ), b) - θ ((s : ℝ), a)) =
          Circle.exp (θ (0, b) - θ (0, a)) := by
        rw [Circle.exp_sub, Circle.exp_sub, hl' s s.2 b right_mem_uIcc,
          hl' s s.2 a left_mem_uIcc, hl' 0 (left_mem_Icc.2 zero_le_one) b right_mem_uIcc,
          hl' 0 (left_mem_Icc.2 zero_le_one) a left_mem_uIcc]
        exact hends s s.2
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 e
      exact ⟨n, by linarith⟩) ⟨1, right_mem_Icc.2 zero_le_one⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩
  simp only [sub_self, sub_eq_zero] at key
  rw [key]

end Canon.Skein

end
