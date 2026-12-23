/-
Tests for the pairs of parameters of double points.
-/
import Canon.Geometry.Manifold.DoublePoint
import Canon.Published2.PlaneCurve.DoublePair
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for the pairs of parameters of double points

* The two parameters may be exchanged and moved by the period; no parameter makes a pair with
  itself.
* A closed curve has no such pair exactly when it is injective on a period.
* Examples: the figure eight `(sin t, sin 2t)` has its only double point at the parameters `0` and
  `π`; the unit circle has none, but run through twice it meets itself everywhere.
* The double points `Manifold.IsDoublePoint` of a curve on the unit circle have such a pair.
-/

namespace Published2.PlaneCurve.DoublePairSanity

open Real
open scoped Manifold

variable {X : Type*} {T : ℝ} {γ : ℝ → X} {a b : ℝ}

/-- Equality modulo the period. -/
private theorem coe_eq_coe_iff : (a : AddCircle T) = b ↔ ∃ m : ℤ, a = b + m * T := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun m ↦ ?_
  rw [zsmul_eq_mul]
  constructor <;> intro h <;> linarith

/-! ### The pairs -/

/-- The parameters may be exchanged. -/
theorem isDoublePair_comm : IsDoublePair T γ a b ↔ IsDoublePair T γ b a := by
  rw [IsDoublePair, IsDoublePair, ne_comm, eq_comm (a := γ a)]

/-- A parameter does not make a pair with itself. -/
theorem not_isDoublePair_self : ¬ IsDoublePair T γ a a := fun h ↦ h.1 rfl

/-- The parameters may be moved by the period. -/
theorem isDoublePair_add_period (h : Function.Periodic γ T) :
    IsDoublePair T γ (a + T) b ↔ IsDoublePair T γ a b := by
  rw [IsDoublePair, IsDoublePair, h a, AddCircle.coe_add_period]

/-- A closed curve has no pair exactly when it is injective on a period. -/
theorem forall_not_isDoublePair_iff (hT : 0 < T) (h : Function.Periodic γ T) :
    (∀ a b, ¬ IsDoublePair T γ a b) ↔ Set.InjOn γ (Set.Ico 0 T) := by
  have := Fact.mk hT
  refine ⟨fun H a ha b hb hab ↦ ?_, fun H a b hab ↦ hab.1 ?_⟩
  · rw [← AddCircle.coe_eq_coe_iff_of_mem_Ico (p := T) (a := 0) (by simpa using ha)
      (by simpa using hb)]
    exact not_not.1 fun hne ↦ H a b ⟨hne, hab⟩
  · have key (x : ℝ) : γ (AddCircle.equivIco T 0 x) = γ x := by
      obtain ⟨m, hm⟩ := coe_eq_coe_iff.1 (AddCircle.coe_equivIco (p := T) (a := 0) (y := x))
      rw [hm]
      exact h.int_mul m x
    have e := H (by simpa using (AddCircle.equivIco T 0 a).2)
      (by simpa using (AddCircle.equivIco T 0 b).2) ((key a).trans (hab.2.trans (key b).symm))
    exact (AddCircle.equivIco T 0).injective (Subtype.ext e)

/-! ### Examples -/

/-- The figure eight `(sin t, sin 2t)` has exactly one double point, with the parameters `0`
and `π`. -/
theorem isDoublePair_figureEight :
    IsDoublePair (2 * π) (fun t ↦ (sin t, sin (2 * t))) a b ↔
      ((a : AddCircle (2 * π)) = (0 : ℝ) ∧ (b : AddCircle (2 * π)) = π) ∨
        ((a : AddCircle (2 * π)) = π ∧ (b : AddCircle (2 * π)) = (0 : ℝ)) := by
  have hne : ((0 : ℝ) : AddCircle (2 * π)) ≠ π := fun h ↦ by
    have h' : cos 0 = cos π := congrArg Angle.cos h
    norm_num at h'
  have hsin {x y : ℝ} (h : (x : AddCircle (2 * π)) = y) (hy : sin y = 0) : sin x = 0 :=
    (congrArg Angle.sin h : sin x = sin y).trans hy
  constructor
  · rintro ⟨hab, h⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have hc : cos a ≠ cos b := fun hc ↦ hab (Real.Angle.cos_sin_inj hc h₁)
    have hs : sin a = 0 := by
      by_contra hs
      rw [sin_two_mul, sin_two_mul, ← h₁] at h₂
      exact hc (mul_left_cancel₀ (mul_ne_zero two_ne_zero hs) h₂)
    rcases sin_eq_zero_iff_cos_eq.1 hs with ha | ha <;>
      rcases sin_eq_zero_iff_cos_eq.1 (h₁.symm.trans hs) with hb | hb
    · exact absurd (ha.trans hb.symm) hc
    · exact Or.inl ⟨Angle.cos_sin_inj (by simp [ha]) (by simp [hs]),
        Angle.cos_sin_inj (by simp [hb]) (by simp [← h₁, hs])⟩
    · exact Or.inr ⟨Angle.cos_sin_inj (by simp [ha]) (by simp [hs]),
        Angle.cos_sin_inj (by simp [hb]) (by simp [← h₁, hs])⟩
    · exact absurd (ha.trans hb.symm) hc
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · refine ⟨by rw [ha, hb]; exact hne, ?_⟩
      simp [sin_two_mul, hsin ha sin_zero, hsin hb sin_pi]
    · refine ⟨by rw [ha, hb]; exact hne.symm, ?_⟩
      simp [sin_two_mul, hsin ha sin_pi, hsin hb sin_zero]

/-- The unit circle has no double point. -/
theorem not_isDoublePair_circle : ¬ IsDoublePair (2 * π) Circle.exp a b :=
  fun h ↦ h.1 (coe_eq_coe_iff.2 (Circle.exp_eq_exp.1 h.2))

/-- The unit circle, run through twice, meets itself at every parameter. -/
theorem isDoublePair_circle_twice : IsDoublePair (4 * π) Circle.exp a (a + 2 * π) := by
  refine ⟨fun h ↦ ?_, (Circle.periodic_exp a).symm⟩
  obtain ⟨m, hm⟩ := coe_eq_coe_iff.1 h
  have h₁ : π * ((2 * m + 1 : ℤ) : ℝ) = 0 := by
    push_cast
    linarith
  have h₂ : (2 * m + 1 : ℤ) = 0 := by
    exact_mod_cast (mul_eq_zero.1 h₁).resolve_left pi_ne_zero
  lia

/-! ### Double points -/

/-- A double point of a curve on the unit circle has a pair of parameters, and no others. -/
theorem exists_isDoublePair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Circle → F}
    {p : F} (h : Manifold.IsDoublePoint (𝓡 1) f p) :
    ∃ a b, IsDoublePair (2 * π) (fun t ↦ f (Circle.exp t)) a b ∧
      ∀ t : ℝ, f (Circle.exp t) = p ↔
        (t : AddCircle (2 * π)) = a ∨ (t : AddCircle (2 * π)) = b := by
  obtain ⟨x, y, hxy, hp, -⟩ := h
  obtain ⟨a, rfl⟩ := Circle.exp_surjective x
  obtain ⟨b, rfl⟩ := Circle.exp_surjective y
  have key (t : ℝ) : f (Circle.exp t) = p ↔
      (t : AddCircle (2 * π)) = a ∨ (t : AddCircle (2 * π)) = b := by
    rw [coe_eq_coe_iff, coe_eq_coe_iff, ← Circle.exp_eq_exp, ← Circle.exp_eq_exp]
    exact Set.ext_iff.1 hp (Circle.exp t)
  refine ⟨a, b, ⟨fun h ↦ hxy (Circle.exp_eq_exp.2 (coe_eq_coe_iff.1 h)), ?_⟩, key⟩
  exact ((key a).2 (Or.inl rfl)).trans ((key b).2 (Or.inr rfl)).symm

end Published2.PlaneCurve.DoublePairSanity
