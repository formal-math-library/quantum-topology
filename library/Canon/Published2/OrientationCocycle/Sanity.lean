/-
Tests for the orientation cocycle of the real projective line.
-/
import Canon.Lemmas.Links2.OrientationCocycle
import Canon.Published2.OrientationCocycle

/-!
# Tests for the orientation cocycle

The points `0`, `1`, `∞` follow each other in the positive sense, and so do three real numbers in
increasing order.  The value is the sign of the product of the determinants of representatives.  It
changes its sign when two points are exchanged, is invariant under `SL₂(ℝ)`, and is a cocycle.
-/

namespace Published2.OrientationCocycleSanity

open Projectivization GarsideBaxter.Anosov
open scoped LinearAlgebra.Projectivization MatrixGroups

/-- Value. The points `0`, `1`, `∞` follow each other in the positive sense. -/
theorem value_pos : orientationCocycle (mk ℝ ![0, 1] (by simp)) (mk ℝ ![1, 1] (by simp))
    (mk ℝ ![1, 0] (by simp)) = 1 := by
  rw [orientationCocycle_mk]
  simp [crossValue]

/-- Value. The points `∞`, `1`, `0` follow each other in the negative sense. -/
theorem value_neg : orientationCocycle (mk ℝ ![1, 0] (by simp)) (mk ℝ ![1, 1] (by simp))
    (mk ℝ ![0, 1] (by simp)) = -1 := by
  rw [orientationCocycle_mk]
  simp [crossValue]

/-- Value. Three points of which two are equal have the value `0`. -/
theorem value_self (x y : ℙ ℝ (Fin 2 → ℝ)) : orientationCocycle x x y = 0 ∧
    orientationCocycle x y x = 0 ∧ orientationCocycle y x x = 0 := by
  induction x with | h u hu
  induction y with | h v hv
  simp only [orientationCocycle_mk]
  simp [crossValue, mul_comm]

/-- Value. Three real numbers in increasing order follow each other in the positive sense. -/
theorem value_affine {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    orientationCocycle (mk ℝ ![a, 1] (by simp)) (mk ℝ ![b, 1] (by simp))
      (mk ℝ ![c, 1] (by simp)) = 1 := by
  rw [orientationCocycle_mk, sign_pos]
  · simp
  · simp [crossValue]
    nlinarith [mul_pos (mul_pos (sub_pos.2 hab) (sub_pos.2 hbc)) (sub_pos.2 (hab.trans hbc))]

/-- Property. The value changes its sign when the last two points are exchanged. -/
theorem swap_right (x y z : ℙ ℝ (Fin 2 → ℝ)) :
    orientationCocycle x z y = -orientationCocycle x y z := by
  induction x with | h u hu
  induction y with | h v hv
  induction z with | h w hw
  simp only [orientationCocycle_mk]
  rw [← SignType.coe_neg, ← Left.sign_neg]
  congr 2
  simp only [crossValue]
  ring

/-- Property. The value does not change when the points are permuted cyclically. -/
theorem rotate (x y z : ℙ ℝ (Fin 2 → ℝ)) :
    orientationCocycle y z x = orientationCocycle x y z := by
  induction x with | h u hu
  induction y with | h v hv
  induction z with | h w hw
  simp only [orientationCocycle_mk]
  congr 2
  ring

/-- Property. The group `SL₂(ℝ)` keeps the value. -/
theorem smul (M : SL(2, ℝ)) (x y z : ℙ ℝ (Fin 2 → ℝ)) :
    orientationCocycle (M • x) (M • y) (M • z) = orientationCocycle x y z := by
  have h (M : SL(2, ℝ)) {x y z : ℙ ℝ (Fin 2 → ℝ)} (h : FockGoncharov.IsInPositiveOrder ![x, y, z]) :
      FockGoncharov.IsInPositiveOrder ![M • x, M • y, M • z] := by
    convert IsInPositiveOrder.smul h M using 1
    funext i
    fin_cases i <;> rfl
  have h' (x y z : ℙ ℝ (Fin 2 → ℝ)) : FockGoncharov.IsInPositiveOrder ![M • x, M • y, M • z] ↔
      FockGoncharov.IsInPositiveOrder ![x, y, z] :=
    ⟨fun k => by simpa using h M⁻¹ k, h M⟩
  classical exact if_congr (h' x y z) rfl (if_congr (h' z y x) rfl rfl)

/-- Different lines have linearly independent vectors. -/
private theorem crossValue_ne_zero {u v : Fin 2 → ℝ} {hu : u ≠ 0} {hv : v ≠ 0}
    (h : mk ℝ u hu ≠ mk ℝ v hv) : crossValue u v ≠ 0 := by
  refine fun h0 => h ((mk_eq_mk_iff' ℝ _ _ _ _).2 ?_)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  refine ⟨u i / v i, funext fun j => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi]
  simp only [crossValue] at h0
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Property. **The cocycle identity.** -/
theorem cocycle (x y z w : ℙ ℝ (Fin 2 → ℝ)) : orientationCocycle y z w - orientationCocycle x z w +
    orientationCocycle x y w - orientationCocycle x y z = 0 := by
  by_cases h1 : x = y
  · subst h1
    simp [(value_self x _).1]
  by_cases h2 : x = z
  · subst h2
    rw [(value_self x w).1, (value_self x y).2.1, ← rotate x y w, swap_right y x w]
    ring
  by_cases h3 : x = w
  · subst h3
    rw [(value_self x z).2.1, (value_self x y).2.1, rotate x y z]
    ring
  by_cases h4 : y = z
  · subst h4
    simp [(value_self y _).1, (value_self y _).2.2]
  by_cases h5 : y = w
  · subst h5
    rw [(value_self y z).2.1, (value_self y x).2.2, swap_right x y z]
    ring
  by_cases h6 : z = w
  · subst h6
    simp [(value_self z _).2.2]
  induction x with | h a ha
  induction y with | h b hb
  induction z with | h c hc
  induction w with | h d hd
  have hp : crossValue a b * crossValue c d - crossValue a c * crossValue b d +
      crossValue a d * crossValue b c = 0 := by
    simp only [crossValue]
    ring
  have ht (u v : Fin 2 → ℝ) : crossValue v u = -crossValue u v := by
    simp only [crossValue]
    ring
  have key : ∀ p q r s t u : SignType, p ≠ 0 → q ≠ 0 → r ≠ 0 → s ≠ 0 → t ≠ 0 → u ≠ 0 →
      ¬ (p * u = 1 ∧ q * t = -1 ∧ r * s = 1) → ¬ (p * u = -1 ∧ q * t = 1 ∧ r * s = -1) →
      ((s * u * -t : SignType) : ℤ) - (q * u * -r : SignType) + (p * t * -r : SignType) -
        (p * s * -q : SignType) = 0 := by decide
  rw [orientationCocycle_mk, orientationCocycle_mk, orientationCocycle_mk, orientationCocycle_mk,
    ht b d, ht a d, ht a c]
  simp only [sign_mul, Left.sign_neg]
  refine key _ _ _ _ _ _ (sign_ne_zero.2 (crossValue_ne_zero h1))
    (sign_ne_zero.2 (crossValue_ne_zero h2)) (sign_ne_zero.2 (crossValue_ne_zero h3))
    (sign_ne_zero.2 (crossValue_ne_zero h4)) (sign_ne_zero.2 (crossValue_ne_zero h5))
    (sign_ne_zero.2 (crossValue_ne_zero h6)) ?_ ?_
  · rw [← sign_mul, ← sign_mul, ← sign_mul, sign_eq_one_iff, sign_eq_neg_one_iff, sign_eq_one_iff]
    rintro ⟨h, h', h''⟩
    linarith
  · rw [← sign_mul, ← sign_mul, ← sign_mul, sign_eq_neg_one_iff, sign_eq_one_iff,
      sign_eq_neg_one_iff]
    rintro ⟨h, h', h''⟩
    linarith

end Published2.OrientationCocycleSanity
