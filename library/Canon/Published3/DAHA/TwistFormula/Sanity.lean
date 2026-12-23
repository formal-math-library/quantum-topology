/-
Tests of the q-commutator and of the twist formulas of the genus two spherical DAHA.
-/
import Canon.DAHA.GenusTwo.Twist.Sanity
import Canon.Published3.DAHA.TwistFormula

/-!
# Tests for the twist formulas
-/

namespace Published3

namespace TwistFormulaTests

open GenusTwoDAHA

variable {K : Type*} [Field K] {u w : Kˣ}

section Algebra

variable {B : Type*} [Ring B] [Algebra K B]

/-- The formula of the inverse twist: the roles of the two elements are exchanged. -/
theorem qCommutator_inv (f g : B) : qCommutator u⁻¹ f g = qCommutator u g f := by
  have h : ((↑u⁻¹ : K) ^ 2 - (↑u⁻¹ : K) ^ (-2 : ℤ))⁻¹ = -((u : K) ^ 2 - (u : K) ^ (-2 : ℤ))⁻¹ := by
    rw [← inv_neg]
    simp [zpow_neg]
  rw [qCommutator, qCommutator, h, deformedCommutator, deformedCommutator, inv_inv, neg_smul,
    ← smul_neg, neg_sub]

/-- The q-commutator vanishes for elements with `g f = q^{1/2} f g`. -/
theorem qCommutator_eq_zero_iff (h : (u : K) ^ 4 ≠ 1) (f g : B) :
    qCommutator u f g = 0 ↔ g * f = (u : K) ^ 2 • (f * g) := by
  have hu := u.ne_zero
  have hd : ((u : K) ^ 2 - (u : K) ^ (-2 : ℤ))⁻¹ ≠ 0 := by
    refine inv_ne_zero fun e => h ?_
    rw [zpow_neg, zpow_ofNat] at e
    field_simp at e
    linear_combination e
  rw [qCommutator, smul_eq_zero_iff_right hd, deformedCommutator, sub_eq_zero]
  constructor
  · intro e
    have := congrArg ((u : K) • ·) e
    simpa [smul_smul, pow_two] using this.symm
  · intro e
    rw [e, smul_smul]
    congr 1
    simp [pow_two]

end Algebra

/-- The q-commutator of two matrix units for `q = 16`. -/
theorem qCommutator_matrix :
    qCommutator (Units.mk0 (2 : ℚ) two_ne_zero) !![0, 1; 0, 0] !![0, 0; 1, 0] =
      (!![8 / 15, 0; 0, -2 / 15] : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [qCommutator, deformedCommutator, Matrix.mul_apply, Fin.sum_univ_two, zpow_neg]

/-- The formula agrees with the one by which the twists are computed. -/
theorem twistedKnotOperator_eq (l m : Loop) :
    twistedKnotOperator u w l m = twistImage u w l m := by
  have h : ∀ f g : Module.End K (RatFun K),
      Published3.qCommutator u f g = GenusTwoDAHA.qCommutator u f g := fun f g => by
    simp [Published3.qCommutator, GenusTwoDAHA.qCommutator, deformedCommutator, zpow_neg]
  cases l with
  | A i => cases m with
    | A k => rfl
    | B k =>
      by_cases e : k = i
      · subst e; simp [twistedKnotOperator, loopsCross, twistImage]
      · simp [twistedKnotOperator, loopsCross, twistImage, h, e, Ne.symm e]
  | B i => cases m with
    | B k => rfl
    | A k =>
      by_cases e : k = i
      · subst e; simp [twistedKnotOperator, loopsCross, twistImage]
      · simp [twistedKnotOperator, loopsCross, twistImage, h, e]

/-- The twist automorphisms of the genus two spherical DAHA, which are defined without this formula,
take the restriction of the operator of `m` to the restriction of the operator given by it. -/
theorem isRestriction_twistedKnotOperator [CharZero K]
    (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0)
    {τ : Loop → (sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w)} (h : IsTwistFamily u w τ)
    (l m : Loop) (g : sphericalDAHA u w)
    (hm : IsRestriction (g : Module.End K (symmetricPolynomials K)) (knotOperator u w m)) :
    IsRestriction (τ l g : Module.End K (symmetricPolynomials K))
      (twistedKnotOperator u w l m) := by
  rw [twistedKnotOperator_eq]
  exact TwistTests.isTwistFamily_apply hg h₂ h l m g hm

/-- The twist along `A_1` takes the operator of `B_{13}` to one with the value
`q^{-1/4} t^{-1/2} (x₁₃ + x₁₃⁻¹)` at `1`, and the twist along `B_{13}` takes the operator of `A_1`
to one with the value `q^{1/4} t^{1/2} (x₁₃ + x₁₃⁻¹)`. -/
theorem twistedKnotOperator_one (h : (u : K) ^ 4 ≠ 1) :
    twistedKnotOperator u w (.A 0) (.B 1) 1 =
        algebraMap K (RatFun K) ((u : K)⁻¹ * ((w : K) ^ 2)⁻¹) * (X 1 + (X 1)⁻¹) ∧
      twistedKnotOperator u w (.B 1) (.A 0) 1 =
        algebraMap K (RatFun K) ((u : K) * (w : K) ^ 2) * (X 1 + (X 1)⁻¹) := by
  rw [twistedKnotOperator_eq, twistedKnotOperator_eq]
  exact ⟨TwistTests.twistImage_A_one h, TwistTests.twistImage_B_one h⟩

/-- A twist changes neither the operator of its own loop nor those of the disjoint loops: the loops
of one letter, and `A_i` with the `B` loop that avoids `i`. -/
theorem twistedKnotOperator_disjoint (i k : Fin 3) :
    twistedKnotOperator u w (.A i) (.A k) = knotOperator u w (.A k) ∧
      twistedKnotOperator u w (.B i) (.B k) = knotOperator u w (.B k) ∧
      twistedKnotOperator u w (.A k) (.B k) = knotOperator u w (.B k) ∧
      twistedKnotOperator u w (.B k) (.A k) = knotOperator u w (.A k) := by
  simp [twistedKnotOperator, loopsCross]

/-- The twist along `B_{ij}` after the twist along `A_i` takes the operator of `B_{ij}` to that of
`A_i`, which gives the braid relation of the two twists. -/
theorem twistedKnotOperator_braid (h : (u : K) ^ 4 ≠ 1) {i k : Fin 3} (hik : i ≠ k) :
    qCommutator u (knotOperator u w (.B k)) (twistedKnotOperator u w (.B k) (.A i)) =
      knotOperator u w (.A i) := by
  have hd : (u : K) ^ 2 - ((u : K) ^ 2)⁻¹ ≠ 0 := fun e => h (by
    have hu := u.ne_zero
    field_simp at e
    linear_combination e)
  have hc : algebraMap K (RatFun K) u ^ 2 - (algebraMap K (RatFun K) u ^ 2)⁻¹ ≠ 0 := by
    simpa using (map_ne_zero (algebraMap K (RatFun K))).2 hd
  have hu : algebraMap K (RatFun K) u ≠ 0 := (map_ne_zero _).2 u.ne_zero
  refine LinearMap.ext fun f => ?_
  have e := knotOperator_A_serre u w i k (Ne.symm hik) f
  have hB : ∀ g, knotOperator u w (.B k) g = (X k + (X k)⁻¹) * g := fun g => rfl
  rw [twistedKnotOperator, if_pos (by simp [loopsCross, hik]), Published3.qCommutator,
    Published3.qCommutator, deformedCommutator, deformedCommutator]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, hB]
  rw [e]
  simp only [Algebra.smul_def, zpow_neg, zpow_ofNat, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, map_inv₀, map_sub, map_add, map_pow]
  generalize algebraMap K (RatFun K) u = a at hc hu ⊢
  generalize knotOperator u w (.A i) f = p
  generalize knotOperator u w (.A i) ((X k + (X k)⁻¹) * f) = r
  generalize (X k + (X k)⁻¹ : RatFun K) = y
  generalize hD : a ^ 2 - (a ^ 2)⁻¹ = D at hc ⊢
  field_simp
  rw [← hD]
  field_simp
  ring

end TwistFormulaTests

end Published3
