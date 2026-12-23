import Canon.Published2.IsingBraiding.Sanity
import Canon.Published2.IsingBraiding.Solutions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the parameters of the braiding of the Ising anyons

The solutions are the eight combinations of Kitaev's table (93), and every solution of the equations
has the form given by one of them.
-/

namespace Published2.IsingSolutionsTests

open Anyon Anyon.Ising IsingBraiding IsingBraidingSanity Complex
open scoped Real

variable {θ α κ : ℂ}

theorem sqrt_two_mul_exp (hα : α = 1 ∨ α = -1) :
    (√2 : ℝ) * cexp (I * α * π / 4) = 1 + I * α := by
  have h1 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) / 2) = 1 := by
    linear_combination sqrt_two_mul_self / 2
  have h2 : cexp ((π / 4 : ℝ) * I) = (√2 : ℝ) / 2 + (√2 : ℝ) / 2 * I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    rfl
  have h3 : cexp ((-(π / 4) : ℝ) * I) = (√2 : ℝ) / 2 - (√2 : ℝ) / 2 * I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    push_cast
    ring
  obtain rfl | rfl := hα
  · rw [show I * 1 * π / 4 = (π / 4 : ℝ) * I by push_cast; ring, h2]
    linear_combination (1 + I) * h1
  · rw [show I * -1 * π / 4 = (-(π / 4) : ℝ) * I by push_cast; ring, h3]
    linear_combination (1 - I) * h1

/-- The parameters `α` and `κ` are signs, and `θ` is a square root of `κ exp (i α π / 4)`. -/
theorem mem_solutions_iff : (θ, α, κ) ∈ solutions ↔
    (α = 1 ∨ α = -1) ∧ (κ = 1 ∨ κ = -1) ∧ θ ^ 2 = κ * cexp (I * α * π / 4) := by
  have h2 := sqrt_two_mul_self
  constructor
  · intro h
    have hα : α ^ 2 = 1 := by
      have := h.1.neg_right_sq
      simp only [kitaevR] at this
      linear_combination this + α ^ 2 * I_sq
    have hs : (-(I * α)) ^ 2 = -1 := by linear_combination α ^ 2 * I_sq - hα
    have e1 := h.1.one_add_eq_vacuum
    have e2 := h.2.one_add_eq_vacuum
    simp only [kitaevR] at e1 e2
    have hθ : θ ≠ 0 := fun h0 => by
      have h3 : -(I * α) = -1 := by simpa [h0, add_eq_zero_iff_eq_neg'] using e1
      norm_num [h3] at hs
    have hκ0 : κ ≠ 0 := fun h0 => by
      have h3 : -(I * α) = -1 := by simpa [h0, add_eq_zero_iff_eq_neg'] using e1
      norm_num [h3] at hs
    rw [inv_eq_of_mul_eq_one_right (show -(I * α) * (I * α) = 1 by linear_combination -hs)] at e2
    field_simp at e1 e2
    have hκ : κ ^ 2 = 1 := mul_left_cancel₀ hκ0 (by
      linear_combination -(√2 : ℝ) / 2 * e1 - κ ^ 3 / 2 * h2 - (1 - I * α) / 2 * e2 -
        κ * α ^ 2 / 2 * I_sq + κ / 2 * hα)
    refine ⟨sq_eq_one_iff.1 hα, sq_eq_one_iff.1 hκ, mul_left_cancel₀ sqrt_two_ne_zero ?_⟩
    linear_combination -e2 - κ * sqrt_two_mul_exp (sq_eq_one_iff.1 hα)
  · rintro ⟨hα, hκ, hθ⟩
    refine solvesHexagons_kitaevR (sq_eq_one_iff.2 hκ) (sq_eq_one_iff.2 hα) ?_
    rw [hθ, ← sqrt_two_mul_exp hα]
    ring

/-- For a sign `κ`, the solutions are the parameters for which the hexagon equations hold. -/
theorem mem_solutions_iff_hexagon (hκ : κ ^ 2 = 1) :
    (θ, α, κ) ∈ solutions ↔ Hexagon fusion (kitaevF κ) (kitaevR θ α κ) := by
  rw [hexagon_iff hκ, and_iff_right fun a => ⟨by cases a <;> rfl, by cases a <;> rfl⟩]
  rfl

/-- The solutions are those of Kitaev's table (93). -/
theorem solutions_eq : solutions =
    {(cexp (I * π * (-7) / 8), 1, 1), (cexp (I * π * (-5) / 8), -1, -1),
      (cexp (I * π * (-3) / 8), 1, -1), (cexp (I * π * (-1) / 8), -1, 1),
      (cexp (I * π * 1 / 8), 1, 1), (cexp (I * π * 3 / 8), -1, -1),
      (cexp (I * π * 5 / 8), 1, -1), (cexp (I * π * 7 / 8), -1, 1)} := by
  set w := cexp (I * π * 1 / 8) with hw
  have h {x : ℂ} (k : ℕ) (hx : x = I * π * k / 8) : cexp x = w ^ k := by
    rw [hx, hw, ← exp_nat_mul]
    congr 1
    ring
  have h' {x : ℂ} (k : ℕ) (hx : x = I * π * (k - 8) / 8) : cexp x = -w ^ k := by
    rw [hx, ← h k rfl, ← exp_sub_pi_mul_I]
    congr 1
    ring
  have h8 : w ^ 8 = -1 := by
    rw [← h 8 rfl, ← exp_pi_mul_I]
    congr 1
    push_cast
    ring
  rw [h (x := I * π * 3 / 8) 3 (by norm_num), h (x := I * π * 5 / 8) 5 (by norm_num),
    h (x := I * π * 7 / 8) 7 (by norm_num), h' (x := I * π * (-7) / 8) 1 (by norm_num),
    h' (x := I * π * (-5) / 8) 3 (by norm_num), h' (x := I * π * (-3) / 8) 5 (by norm_num),
    h' (x := I * π * (-1) / 8) 7 (by norm_num)]
  have e1 : cexp (I * 1 * π / 4) = w ^ 2 := h 2 (by push_cast; ring)
  have e2 : cexp (I * -1 * π / 4) = -w ^ 6 := h' 6 (by push_cast; ring)
  have key (k : ℕ) {θ x : ℂ} (hx : x = (w ^ k) ^ 2) : θ ^ 2 = x ↔ θ = -w ^ k ∨ θ = w ^ k := by
    rw [hx, sq_eq_sq_iff_eq_or_eq_neg, or_comm]
  ext ⟨θ, α, κ⟩
  rw [mem_solutions_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | rfl, rfl | rfl, h⟩
    · rw [e1, key 1 (by ring)] at h
      obtain rfl | rfl := h <;> simp
    · rw [e1, key 5 (by linear_combination -w ^ 2 * h8)] at h
      obtain rfl | rfl := h <;> simp
    · rw [e2, key 7 (by linear_combination -w ^ 6 * h8)] at h
      obtain rfl | rfl := h <;> simp
    · rw [e2, key 3 (by ring)] at h
      obtain rfl | rfl := h <;> simp
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      refine ⟨by simp, by simp, ?_⟩ <;> simp only [e1, e2]
    · ring
    · ring
    · linear_combination w ^ 2 * h8
    · linear_combination w ^ 6 * h8
    · ring
    · ring
    · linear_combination w ^ 2 * h8
    · linear_combination w ^ 6 * h8

/-- A solution is determined by its phase, which is any eighth root of `-1`. -/
theorem bijOn_phase : Set.BijOn Prod.fst solutions {θ | θ ^ 8 = -1} := by
  have key {α : ℂ} (hα : α = 1 ∨ α = -1) : cexp (I * α * π / 4) ^ 2 = I * α := by
    linear_combination -cexp (I * α * π / 4) ^ 2 / 2 * sqrt_two_mul_self +
      ((√2 : ℝ) * cexp (I * α * π / 4) + 1 + I * α) / 2 * sqrt_two_mul_exp hα +
      α ^ 2 / 2 * I_sq - sq_eq_one_iff.2 hα / 2
  have h4 {θ α κ : ℂ} (h : (θ, α, κ) ∈ solutions) : θ ^ 4 = I * α := by
    obtain ⟨hα, hκ, hθ⟩ := mem_solutions_iff.1 h
    linear_combination (θ ^ 2 + κ * cexp (I * α * π / 4)) * hθ + κ ^ 2 * key hα +
      I * α * sq_eq_one_iff.2 hκ
  refine ⟨fun ⟨θ, α, κ⟩ h => ?_, fun ⟨θ, α, κ⟩ h ⟨θ', α', κ'⟩ h' hθ => ?_, fun θ hθ => ?_⟩
  · have h1 := sq_eq_one_iff.2 (mem_solutions_iff.1 h).1
    show θ ^ 8 = -1
    linear_combination (θ ^ 4 + I * α) * h4 h + α ^ 2 * I_sq - h1
  · obtain rfl : θ = θ' := hθ
    obtain rfl : α = α' := mul_left_cancel₀ I_ne_zero ((h4 h).symm.trans (h4 h'))
    rw [mem_solutions_iff] at h h'
    rw [mul_right_cancel₀ (exp_ne_zero _) (h.2.2.symm.trans h'.2.2)]
  · have h0 : θ ^ 8 = -1 := hθ
    have h1 : -(I * θ ^ 4) = 1 ∨ -(I * θ ^ 4) = -1 :=
      sq_eq_one_iff.1 (by linear_combination θ ^ 8 * I_sq - h0)
    have h2 : θ ≠ 0 := fun h => by simp [h] at h0
    refine ⟨(θ, -(I * θ ^ 4), θ ^ 2 / cexp (I * -(I * θ ^ 4) * π / 4)), ?_, rfl⟩
    rw [mem_solutions_iff]
    refine ⟨h1, sq_eq_one_iff.1 ?_, (div_mul_cancel₀ _ (exp_ne_zero _)).symm⟩
    rw [div_pow, key h1, div_eq_one_iff_eq]
    · linear_combination θ ^ 4 * I_sq
    · simp [h2]

/-- There are eight solutions. -/
theorem ncard_solutions : solutions.ncard = 8 := by
  have h : {θ : ℂ | θ ^ 8 = -1} = primitiveRoots 16 ℂ := by
    ext θ
    rw [Finset.mem_coe, mem_primitiveRoots (by norm_num)]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h0 : θ ^ 8 = -1 := h
      refine IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow (p := 2) (n := 3) ?_ ?_)
      · norm_num [h0]
      · linear_combination (θ ^ 8 - 1) * h0
    · exact (sq_eq_one_iff.1 (by rw [← pow_mul, h.pow_eq_one])).resolve_left fun h1 =>
        absurd (h.dvd_of_pow_eq_one 8 h1) (by norm_num)
  rw [← bijOn_phase.injOn.ncard_image, bijOn_phase.image_eq, h, Set.ncard_coe_finset,
    Complex.card_primitiveRoots]
  decide

/-- On the five symbols without the vacuum, exchanges that solve the equations are the braiding
rules of a solution. -/
theorem exists_mem_solutions {R : Ising → Ising → Ising → ℂ} (hκ : κ ^ 2 = 1)
    (hR : SolvesHexagons κ R) : ∃ θ α, (θ, α, κ) ∈ solutions ∧
      ∀ a b c, fusion a b c → a ≠ one → b ≠ one → R a b c = kitaevR θ α κ a b c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (solvesHexagons_iff hκ).1 hR
  have h6 : R σ σ one ^ 4 = R σ ε σ := by
    linear_combination -R σ σ one ^ 4 / 2 * sqrt_two_mul_self +
      ((√2 : ℝ) * R σ σ one ^ 2 + κ * (1 + R σ ε σ)) / 2 * h4 + (1 + R σ ε σ) ^ 2 / 2 * hκ + h3 / 2
  have h7 : R σ σ one ≠ 0 := fun h => by norm_num [← h6, h] at h3
  have h8 : κ ≠ 0 := fun h => by norm_num [h] at hκ
  have key : ∀ a b c, fusion a b c → a ≠ one → b ≠ one →
      R a b c = kitaevR (κ / R σ σ one) (I * R σ ε σ) κ a b c := by
    have h9 : R σ ε σ = -(I * (I * R σ ε σ)) := by linear_combination R σ ε σ * I_sq
    intro a b c h ha hb
    cases a <;> cases b <;> cases c <;>
      first | exact absurd rfl ha | exact absurd rfl hb | (exfalso; revert h; decide) | skip
    · exact h1
    · exact h2.trans h9
    · exact h9
    · simp only [kitaevR]
      field_simp
    · rw [h5]
      simp only [kitaevR]
      field_simp
      linear_combination -R σ ε σ * h6 - h3 - (κ ^ 2 + 1) * hκ
  refine ⟨_, _, (solvesHexagons_iff hκ).2 ?_, key⟩
  rw [← key ε ε one (by decide) (by decide) (by decide),
    ← key ε σ σ (by decide) (by decide) (by decide),
    ← key σ ε σ (by decide) (by decide) (by decide),
    ← key σ σ one (by decide) (by decide) (by decide),
    ← key σ σ ε (by decide) (by decide) (by decide)]
  exact ⟨h1, h2, h3, h4, h5⟩

end Published2.IsingSolutionsTests
