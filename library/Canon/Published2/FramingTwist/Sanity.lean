/-
Tests for the twists of a trivialisation over a circle.
-/
import Canon.Published2.FramingTwist
import Canon.Published2.SolidTorusTwist
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Tests for the twists of a trivialisation over a circle

The formula in terms of angles; the twist by `w ↦ wᵏ` is the `k`-fold twist of the solid torus;
twists compose as the maps multiply; every change of trivialisation by rotations is the twist by
exactly one map, and a change by reflections is not a twist.
-/

namespace Published2.FramingTwistSanity

open FramingTwist

/-- Value. When the map sends the angle `t` to the angle `F t`, the plane over the angle `t` is
turned by the angle `F t`. -/
theorem twist_exp {g : C(Circle, Circle)} {F : ℝ → ℝ} (h : ∀ t, g (Circle.exp t) = Circle.exp (F t))
    (t : ℝ) (z : ℂ) :
    twist g (Circle.exp t, z) = (Circle.exp t, Complex.exp (F t * Complex.I) * z) := by
  refine Prod.ext rfl ?_
  rw [← Circle.coe_exp, ← h]
  rfl

/-- Value. The twist by the map `w ↦ wᵏ` is the `k`-fold twist of the open solid torus. -/
theorem twist_zpow (k : ℤ) : ⇑(twist ⟨fun w => w ^ k, continuous_zpow k⟩) =
    SolidTorusTwist.openTwist k := rfl

/-- Property. The twist by `h` followed by the twist by `g` is the twist by `g h`. -/
theorem twist_mul (g h : C(Circle, Circle)) : (twist h).trans (twist g) = twist (g * h) :=
  Homeomorph.ext fun p => Prod.ext rfl (mul_assoc ((g p.1 : Circle) : ℂ) (h p.1) p.2).symm

/-- Property. The twist by the constant map `1` changes nothing. -/
theorem twist_one : twist 1 = Homeomorph.refl _ :=
  Homeomorph.ext fun p => Prod.ext rfl (one_mul p.2)

/-- Property. Every change of trivialisation by rotations is the twist by exactly one map of the
circle to `SO(2)`. -/
theorem existsUnique_twist {φ : Circle × ℂ → ℂ} (hφ : Continuous φ)
    (h : ∀ w, ∃ u : Circle, ∀ z, φ (w, z) = u * z) :
    ∃! g : C(Circle, Circle), ∀ w z, twist g (w, z) = (w, φ (w, z)) := by
  choose u hu using h
  have hc : Continuous u := by
    refine Continuous.subtype_mk (f := fun w => φ (w, 1)) (by fun_prop) (fun w => ?_) |>.congr ?_
    · rw [hu, mul_one]
      exact (u w).2
    · intro w
      exact Subtype.ext ((hu w 1).trans (mul_one _))
  refine ⟨⟨u, hc⟩, fun w z => Prod.ext rfl (hu w z).symm, fun g hg => ContinuousMap.ext fun w => ?_⟩
  have h1 := congrArg Prod.snd (hg w 1)
  rw [hu] at h1
  exact Circle.ext (mul_right_cancel₀ one_ne_zero h1)

/-- Non-example. The reflection of all planes is not a twist. -/
theorem twist_ne_conj (g : C(Circle, Circle)) :
    ⇑(twist g) ≠ fun p => (p.1, (starRingEnd ℂ) p.2) := by
  intro h
  have h1 := congrArg Prod.snd (congrFun h (1, 1))
  have h2 := congrArg Prod.snd (congrFun h (1, Complex.I))
  change (g 1 : ℂ) * 1 = _ at h1
  change (g 1 : ℂ) * Complex.I = _ at h2
  simp only [mul_one, map_one, Complex.conj_I] at h1 h2
  rw [h1, one_mul] at h2
  exact absurd (congrArg Complex.im h2) (by norm_num)

end Published2.FramingTwistSanity
