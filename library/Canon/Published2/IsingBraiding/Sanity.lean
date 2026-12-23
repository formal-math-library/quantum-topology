/-
Tests for `Canon.Published2.IsingBraiding`.
-/
import Canon.Published2.IsingBraiding
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the equations for the braiding of the Ising anyons

* The system is what the official hexagon equations say for the associativity relations of the
  Ising anyons, once the exchanges with the vacuum are trivial, which they force.
* Its solutions in closed form, and the braiding rules of Kitaev among them.
* The second hexagon identity is no consequence of the first one, and the trivial exchange solves
  neither.
-/

namespace Published2.IsingBraidingSanity

open Anyon Anyon.Ising IsingBraiding

variable {κ : ℂ} {R : Ising → Ising → Ising → ℂ}

/-- The square of the number `√2` in `ℂ`. -/
theorem sqrt_two_mul_self : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The number `√2` is not zero in `ℂ`. -/
theorem sqrt_two_ne_zero : ((√2 : ℝ) : ℂ) ≠ 0 := fun h => by
  have := sqrt_two_mul_self
  rw [h] at this
  norm_num at this

/-- A sum over the three sectors. -/
theorem sum_ising (f : Ising → ℂ) : ∑ r, f r = f one + f ε + f σ := by
  have : (Finset.univ : Finset Ising) = {one, ε, σ} := by decide
  rw [this]
  simp [Finset.sum_insert, add_assoc]

/-- The first hexagon identity for the associativity relations of the Ising anyons. -/
def FirstHexagon (κ : ℂ) (R : Ising → Ising → Ising → ℂ) : Prop :=
  ∀ x y z u p q : Ising, fusion x y p → fusion p z u → fusion z x q → fusion y q u →
    R x z q * kitaevF κ y x z u p q * R x y p =
      ∑ r : Ising, if fusion y z r ∧ fusion x r u then
        kitaevF κ y z x u r q * R x r u * kitaevF κ x y z u p r else 0

/-- If the exchanges with the vacuum are trivial, the first hexagon identity is the first
system. -/
theorem firstHexagon_iff (hκ : κ ^ 2 = 1) (hR : ∀ a, R one a a = 1 ∧ R a one a = 1) :
    FirstHexagon κ R ↔ SolvesFirstHexagon κ R := by
  have h₂ := sqrt_two_ne_zero
  have h₃ := sqrt_two_mul_self
  have ht : κ / (√2 : ℝ) * (κ / (√2 : ℝ)) = 1 / 2 := by
    rw [div_mul_div_comm, h₃, ← sq, hκ]
  have hk : κ * (√2 : ℝ) = 2 * (κ / (√2 : ℝ)) := by
    field_simp
    linear_combination κ * h₃
  have a₁ := (hR one).1
  have a₂ := (hR ε).1
  have a₃ := (hR σ).1
  have a₄ := (hR ε).2
  have a₅ := (hR σ).2
  constructor
  · intro h
    have e₁ := h σ σ σ σ one one
    have e₂ := h σ σ σ σ one ε
    have e₃ := h σ σ σ σ ε ε
    have e₄ := h ε ε ε ε one one
    have e₅ := h σ ε σ one σ ε
    have e₆ := h σ ε σ ε σ one
    have e₇ := h ε σ ε σ σ one
    have e₈ := h ε σ σ one σ σ
    have e₉ := h ε σ σ ε σ σ
    have e₁₀ := h σ ε ε σ σ σ
    simp only [sum_ising] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀
    simp [kitaevF, fusion, a₄, a₅] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀
    have n₁ : R ε σ σ ≠ 0 := fun h0 => by simp [h0] at e₉
    exact {
      one_add_eq_vacuum := by
        rw [hk]; linear_combination -2 * e₁ - 2 * (1 + R σ ε σ) * ht
      one_sub_eq := by
        rw [hk]; linear_combination -2 * e₂ - 2 * (1 - R σ ε σ) * ht
      one_add_eq_fermion := by
        rw [hk]; linear_combination -2 * e₃ - 2 * (1 + R σ ε σ) * ht
      fermion_sq := by linear_combination e₄
      mul_fermion := by linear_combination e₅
      mul_vacuum := by linear_combination e₆
      fermion_eq := mul_right_cancel₀ n₁ (by linear_combination e₇)
      left_sq_eq := by linear_combination e₈
      neg_left_sq := by linear_combination e₉
      neg_right_sq := by linear_combination e₁₀ }
  · intro h x y z u p q h1 h2 h3 h4
    have e₁ := h.one_add_eq_vacuum
    have e₂ := h.one_sub_eq
    have e₃ := h.one_add_eq_fermion
    rw [hk] at e₁ e₂ e₃
    rw [sum_ising]
    cases x <;> cases y <;> cases p <;> first | (exfalso; revert h1; decide) | skip
    all_goals cases z <;> cases u <;> first | (exfalso; revert h2; decide) | skip
    all_goals cases q <;>
      first | (exfalso; revert h3; decide) | (exfalso; revert h4; decide) | skip
    all_goals simp [kitaevF, fusion, a₁, a₂, a₃, a₄, a₅]
    all_goals first
      | linear_combination h.fermion_sq
      | linear_combination h.mul_fermion
      | linear_combination h.mul_vacuum
      | linear_combination R ε σ σ * h.fermion_eq
      | linear_combination h.left_sq_eq
      | linear_combination h.neg_left_sq
      | linear_combination h.neg_right_sq
      | linear_combination -1 / 2 * e₁ - (1 + R σ ε σ) * ht
      | linear_combination -1 / 2 * e₂ - (1 - R σ ε σ) * ht
      | linear_combination -1 / 2 * e₃ - (1 + R σ ε σ) * ht

/-- The official hexagon equations hold for the associativity relations of the Ising anyons exactly
when the exchanges with the vacuum are trivial and the others solve the system. -/
theorem hexagon_iff (hκ : κ ^ 2 = 1) : Hexagon fusion (kitaevF κ) R ↔
    (∀ a, R one a a = 1 ∧ R a one a = 1) ∧ SolvesHexagons κ R := by
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    have hR : ∀ a, R one a a = 1 ∧ R a one a = 1 := by
      intro a
      have n₁ := (h₀ one a a (Or.inl ⟨rfl, rfl⟩)).2
      have n₂ := (h₀ a one a (by cases a <;> decide)).2
      have e₁ := h₂ a one one a a a
      have e₂ := h₁ a one one a a a
      simp only [sum_ising] at e₁ e₂
      constructor
      · cases a <;> simp [kitaevF, fusion] at e₁ <;> field_simp at e₁ <;> simp_all
      · cases a <;> simp [kitaevF, fusion] at e₂ <;> simp_all
    refine ⟨hR, (firstHexagon_iff hκ hR).1 h₁, (firstHexagon_iff hκ fun a => ?_).1 h₂⟩
    simp [hR a]
  · rintro ⟨hR, h₁, h₂⟩
    refine ⟨fun a b c h => ⟨?_, ?_⟩, (firstHexagon_iff hκ hR).2 h₁,
      (firstHexagon_iff hκ fun a => by simp [hR a]).2 h₂⟩
    · revert a b c
      decide
    · have n₁ : R σ ε σ ≠ -1 := fun h0 => by
        have := h₁.neg_right_sq
        norm_num [h0] at this
      cases a <;> cases b <;> cases c <;> first | (exfalso; revert h; decide) | skip
      all_goals intro h0
      all_goals first
        | exact one_ne_zero ((hR _).1.symm.trans h0)
        | exact one_ne_zero ((hR _).2.symm.trans h0)
        | simpa [h0] using h₁.fermion_eq
        | simpa [h0] using h₁.neg_left_sq
        | simpa [h0] using h₁.neg_right_sq
        | refine n₁ (eq_neg_of_add_eq_zero_right (h₁.one_add_eq_vacuum.trans ?_)); simp [h0]; done
        | refine n₁ (eq_neg_of_add_eq_zero_right (h₁.one_add_eq_fermion.trans ?_)); simp [h0]

/-- Numbers that solve the equations of the first hexagon identity. -/
theorem solvesFirstHexagon_of (hκ : κ ^ 2 = 1) (h₁ : R ε ε one = -1) (h₂ : R ε σ σ ^ 2 = -1)
    (h₃ : R σ ε σ ^ 2 = -1) (h₄ : (√2 : ℝ) * R σ σ one ^ 2 = κ * (1 + R σ ε σ))
    (h₅ : R σ σ ε = -(R σ ε σ * R σ σ one)) : SolvesFirstHexagon κ R where
  one_add_eq_vacuum := by linear_combination -κ * h₄ - (1 + R σ ε σ) * hκ
  one_sub_eq := by
    rw [h₅]
    linear_combination κ * R σ ε σ * h₄ + R σ ε σ * (1 + R σ ε σ) * hκ + h₃
  one_add_eq_fermion := by
    rw [h₅]
    linear_combination -κ * h₄ - (1 + R σ ε σ) * hκ + κ * (√2 : ℝ) * R σ σ one ^ 2 * h₃
  fermion_sq := by rw [h₁]; norm_num
  mul_fermion := by rw [h₅]; linear_combination -R σ σ one * h₃
  mul_vacuum := by rw [h₅, neg_neg]
  fermion_eq := h₁
  left_sq_eq := h₂.trans h₁.symm
  neg_left_sq := by rw [h₂, neg_neg]
  neg_right_sq := by rw [h₃, neg_neg]

/-- The solutions of the whole system: the exchange of two fermions is `-1`, the two exchanges of a
vortex and a fermion are the same square root `s` of `-1`, and the exchanges of two vortices are a
square root `a` of `κ (1 + s) / √2` and `-s a`. -/
theorem solvesHexagons_iff (hκ : κ ^ 2 = 1) : SolvesHexagons κ R ↔
    R ε ε one = -1 ∧ R ε σ σ = R σ ε σ ∧ R σ ε σ ^ 2 = -1 ∧
      (√2 : ℝ) * R σ σ one ^ 2 = κ * (1 + R σ ε σ) ∧ R σ σ ε = -(R σ ε σ * R σ σ one) := by
  constructor
  · rintro ⟨h, h'⟩
    have n₁ : R σ σ ε ≠ 0 := fun h0 => by
      have h₁ := h.one_sub_eq
      have h₂ := h.one_add_eq_fermion
      have h₃ := h.neg_right_sq
      rw [h0] at h₁ h₂
      have : (2 : ℂ) = 0 := by linear_combination h₁ + h₂
      norm_num at this
    have e := congrArg (·⁻¹) h'.mul_fermion
    simp only [mul_inv, inv_inv] at e
    refine ⟨h.fermion_eq, mul_right_cancel₀ n₁ (e.trans h.mul_fermion.symm), ?_, ?_, ?_⟩
    · linear_combination -h.neg_right_sq
    · linear_combination -κ * h.one_add_eq_vacuum - (√2 : ℝ) * R σ σ one ^ 2 * hκ
    · linear_combination h.mul_vacuum
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    have n₁ : R σ ε σ ≠ 0 := fun h0 => by simp [h0] at h₃
    have n₂ : κ ≠ 0 := fun h0 => by simp [h0] at hκ
    have n₃ : R σ σ one ≠ 0 := fun h0 => by
      have : 1 + R σ ε σ = 0 := by simpa [h0, n₂] using h₄.symm
      rw [eq_neg_of_add_eq_zero_right this] at h₃
      norm_num at h₃
    have i₁ : (R σ ε σ)⁻¹ = -R σ ε σ := inv_eq_of_mul_eq_one_right (by linear_combination -h₃)
    refine ⟨solvesFirstHexagon_of hκ h₁ (h₂ ▸ h₃) h₃ h₄ h₅, solvesFirstHexagon_of hκ ?_ ?_ ?_ ?_ ?_⟩
    · simp [h₁]
    · simp [i₁, h₃]
    · simp [h₂, i₁, h₃]
    · rw [h₂, i₁, inv_pow]
      field_simp
      linear_combination -(√2 : ℝ) * κ * (1 - R σ ε σ) / 2 * h₄ +
        κ * (1 - R σ ε σ) * R σ σ one ^ 2 / 2 * sqrt_two_mul_self -
        (√2 : ℝ) * (1 - R σ ε σ ^ 2) / 2 * hκ + (√2 : ℝ) / 2 * h₃
    · rw [h₂, i₁, h₅]
      field_simp
      exact h₃.symm

/-- Kitaev's braiding rules solve the system when `α` is a sign and `θ ^ 2 = κ exp (i α π / 4)`. -/
theorem solvesHexagons_kitaevR {θ α : ℂ} (hκ : κ ^ 2 = 1) (hα : α ^ 2 = 1)
    (hθ : (√2 : ℝ) * θ ^ 2 = κ * (1 + Complex.I * α)) : SolvesHexagons κ (kitaevR θ α κ) := by
  have hI := Complex.I_sq
  have h₂ := sqrt_two_mul_self
  have n₁ : κ ≠ 0 := fun h0 => by simp [h0] at hκ
  have n₂ : θ ≠ 0 := fun h0 => by
    have h : Complex.I * α = -1 := by simpa [h0, n₁, eq_neg_iff_add_eq_zero, add_comm] using hθ.symm
    have : (2 : ℂ) = 0 := by linear_combination (1 - Complex.I * α) * h + α ^ 2 * hI - hα
    norm_num at this
  rw [solvesHexagons_iff hκ]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · simp only [kitaevR]
    linear_combination α ^ 2 * hI - hα
  · simp only [kitaevR]
    field_simp
    linear_combination -(√2 : ℝ) / 2 * (1 - Complex.I * α) * hθ +
      θ ^ 2 * (1 - Complex.I * α) / 2 * h₂ + (√2 : ℝ) * κ / 2 * (α ^ 2 * hI - hα)
  · simp only [kitaevR]
    field_simp
    linear_combination ((√2 : ℝ) * θ ^ 2 + κ * (1 + Complex.I * α)) / 2 * hθ - θ ^ 4 / 2 * h₂ +
      (1 + Complex.I * α) ^ 2 / 2 * hκ + (α ^ 2 * hI - hα) / 2

/-- The second hexagon identity does not follow from the first one. -/
theorem exists_solvesFirstHexagon_not : ∃ R, SolvesFirstHexagon 1 R ∧ ¬ SolvesHexagons 1 R := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((1 + Complex.I) / (√2 : ℝ)) two_pos
  have hI := Complex.I_sq
  refine ⟨fun x y c => match x, y, c with
    | ε, ε, one => -1
    | ε, σ, σ => -Complex.I
    | σ, ε, σ => Complex.I
    | σ, σ, one => a
    | σ, σ, ε => -(Complex.I * a)
    | _, _, _ => 1, solvesFirstHexagon_of (by norm_num) rfl ?_ ?_ ?_ rfl, fun h => ?_⟩
  · simp
  · simp
  · simp only [ha]
    field_simp [sqrt_two_ne_zero]
  · have := ((solvesHexagons_iff (by norm_num)).1 h).2.1
    simp [neg_eq_self, Complex.I_ne_zero] at this

/-- The trivial exchange does not solve the equations. -/
theorem not_solvesFirstHexagon_one : ¬ SolvesFirstHexagon κ 1 := fun h => by
  have := h.fermion_eq
  norm_num at this

end Published2.IsingBraidingSanity
