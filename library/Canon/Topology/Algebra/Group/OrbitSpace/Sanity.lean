import Canon.Topology.Algebra.Group.OrbitSpace
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.Group.Basic

namespace OrbitSpaceSanity

open Metric

/-- The translation action of `ℝ` on itself is
continuous as a map `ℝ × ℝ → ℝ`, and each translation `x ↦ x + g` is a homeomorphism of `ℝ` with
inverse `x ↦ x - g`.
Original citation: Milne, Modular Functions and Modular Forms, p. 13.
See more: Friedl, Algebraic topology I-VI, 3.7.
Catalogue: nt-def-continuous-group-action. -/
theorem real_translation_continuous_homeomorph :
    ContinuousVAdd ℝ ℝ ∧ Continuous (fun p : ℝ × ℝ => p.1 +ᵥ p.2) ∧
      ∀ g : ℝ, (⇑(Homeomorph.vadd g : ℝ ≃ₜ ℝ) = fun x => x + g) ∧
        ⇑(Homeomorph.vadd g : ℝ ≃ₜ ℝ).symm = fun x => x - g := by
  refine ⟨inferInstance, continuous_vadd, fun g => ⟨?_, ?_⟩⟩
  · funext x
    simp [add_comm]
  · funext x
    rw [Homeomorph.vadd_symm]
    simp [sub_eq_add_neg, add_comm]

/-- Under the rotation group `Circle` of `ℝ² = ℂ` acting by
multiplication, the orbit of a point `z` is the circle of radius `‖z‖` about the origin (a genuine
circle, of positive radius, when `z ≠ 0`).
Original citation: Milne, Modular Functions and Modular Forms, p. 13.
See more: Friedl, Algebraic topology I-VI, 3.7.
Catalogue: nt-def-orbit. -/
theorem orbit_circle_eq_sphere (z : ℂ) :
    MulAction.orbit Circle z = sphere (0 : ℂ) ‖z‖ := by
  ext w
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨c, rfl⟩
    exact Circle.norm_smul c z
  · intro hw
    by_cases hz : z = 0
    · subst hz
      rw [norm_zero, norm_eq_zero] at hw
      subst hw
      exact ⟨1, one_smul _ _⟩
    · refine ⟨⟨w / z, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
      · rw [norm_div, hw, div_self (norm_ne_zero_iff.mpr hz)]
      · change (w / z) * z = w
        exact div_mul_cancel₀ w hz

/-- The horizontal line `ℝ × {0}` in `ℝ²`. Acting on `ℝ²` by addition it is the
action of `ℝ` by translation in the first coordinate.
Original citation: Milne, Modular Functions and Modular Forms, p. 14.
See more: Wikipedia, Continuous group action.
Catalogue: nt-def-orbit-space-with-the-quotient-topology. -/
def horizontalLine : AddSubgroup (ℝ × ℝ) :=
  (AddMonoidHom.inl ℝ ℝ).range

/-- Two points of the plane are in the same orbit of the horizontal translations iff they have
the same second coordinate. -/
theorem horizontal_orbitRel_iff (a b : ℝ × ℝ) :
    AddAction.orbitRel horizontalLine (ℝ × ℝ) a b ↔ a.2 = b.2 := by
  rw [AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨h, t, rfl⟩, rfl⟩
    change (t, (0 : ℝ)).2 + b.2 = b.2
    simp
  · intro h
    refine ⟨⟨(a.1 - b.1, 0), a.1 - b.1, rfl⟩, ?_⟩
    change ((a.1 - b.1, (0 : ℝ)) + b) = a
    ext
    · simp
    · simp [h]

/-- The orbit space `ℝ\ℝ²` of the
plane under translation in the first coordinate, with the quotient topology, is homeomorphic to
`ℝ`, by the second coordinate.
Original citation: Milne, Modular Functions and Modular Forms, p. 14.
See more: Hoskins, Moduli problems and geometric invariant theory.
Catalogue: nt-def-orbit-space-with-the-quotient-topology. -/
theorem horizontal_orbitSpace_homeomorphic_real :
    Nonempty (AddAction.orbitRel.Quotient horizontalLine (ℝ × ℝ) ≃ₜ ℝ) := by
  refine ⟨
    { toFun := Quotient.lift Prod.snd fun a b h => (horizontal_orbitRel_iff a b).1 h
      invFun := fun y => Quotient.mk _ ((0 : ℝ), y)
      left_inv := ?_
      right_inv := fun y => rfl
      continuous_toFun := continuous_snd.quotient_lift _
      continuous_invFun := continuous_quotient_mk'.comp (by fun_prop) }⟩
  intro q
  induction q using Quotient.inductionOn with
  | h a => exact Quotient.sound ((horizontal_orbitRel_iff _ _).2 rfl)

end OrbitSpaceSanity
