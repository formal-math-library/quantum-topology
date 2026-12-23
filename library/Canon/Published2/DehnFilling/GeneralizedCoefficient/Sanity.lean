/-
Tests for the inclusion of the primitive Dehn surgery coefficients in the generalized ones.
-/
import Canon.Geometry.Hyperbolic.DehnFillingParameter
import Canon.Published2.DehnFilling.GeneralizedCoefficient

/-!
# Tests for the inclusion of the primitive coefficients in the generalized ones

The inclusion keeps the two entries and the symbol `∞`; it is injective, and its image consists of
`∞` and the pairs of coprime integers.
-/

namespace Published2.DehnFilling.GeneralizedCoefficientSanity

open scoped OnePoint

/-- A torus near which nothing is glued in has the generalized coefficient `∞`. -/
theorem toGeneralized_infty : toGeneralized ⟨∞, Or.inl rfl⟩ = ∞ :=
  rfl

/-- The pair `(α, β)` of coprime integers is taken as a pair of real numbers. -/
theorem toGeneralized_coe {α β : ℤ} (h : IsCoprime α β) :
    toGeneralized ⟨((α, β) : ℤ × ℤ), Or.inr ⟨α, β, h, rfl⟩⟩ = (((α : ℝ), (β : ℝ)) : ℝ × ℝ) :=
  rfl

/-- Example. The coefficient `(5, -2)` is the point `(5, -2)` of the plane. -/
theorem toGeneralized_five_neg_two :
    toGeneralized ⟨((5, -2) : ℤ × ℤ), Or.inr ⟨5, -2, ⟨1, 2, by norm_num⟩, rfl⟩⟩ =
      (((5 : ℝ), (-2 : ℝ)) : ℝ × ℝ) := by
  rw [toGeneralized_coe ⟨1, 2, by norm_num⟩]
  norm_num

/-- Different primitive coefficients are different points of the sphere. -/
theorem toGeneralized_injective : Function.Injective toGeneralized := by
  have hinj : Function.Injective fun p : ℤ × ℤ => ((p.1 : ℝ), (p.2 : ℝ)) := fun p q h =>
    Prod.ext (Int.cast_injective (congrArg Prod.fst h)) (Int.cast_injective (congrArg Prod.snd h))
  exact (Option.map_injective hinj).comp Subtype.val_injective

/-- The points of the sphere that come from primitive coefficients are `∞` and the pairs of coprime
integers. -/
theorem mem_range_toGeneralized_iff (d : OnePoint (ℝ × ℝ)) :
    d ∈ Set.range toGeneralized ↔
      d = ∞ ∨ ∃ α β : ℤ, IsCoprime α β ∧ d = (((α : ℝ), (β : ℝ)) : ℝ × ℝ) := by
  constructor
  · rintro ⟨⟨c, rfl | ⟨α, β, h, rfl⟩⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨α, β, h, rfl⟩
  · rintro (rfl | ⟨α, β, h, rfl⟩)
    · exact ⟨_, toGeneralized_infty⟩
    · exact ⟨_, toGeneralized_coe h⟩

/-- Non-example. The generalized coefficient `(2, 0)`, for which the completion has a cone angle
`π`, does not come from a primitive one. -/
theorem two_zero_notMem_range :
    ((((2 : ℝ), (0 : ℝ)) : ℝ × ℝ) : OnePoint (ℝ × ℝ)) ∉ Set.range toGeneralized := by
  rw [mem_range_toGeneralized_iff]
  rintro (h | ⟨α, β, h, he⟩)
  · exact OnePoint.coe_ne_infty _ h
  · have h2 := OnePoint.coe_injective he
    have hα : (2 : ℝ) = α := congrArg Prod.fst h2
    have hβ : (0 : ℝ) = β := congrArg Prod.snd h2
    obtain rfl : 2 = α := by exact_mod_cast hα
    obtain rfl : 0 = β := by exact_mod_cast hβ
    obtain ⟨a, b, hab⟩ := h
    omega

/-- Non-example. The generalized coefficient `(1 / 2, 0)` does not come from a primitive one. -/
theorem half_zero_notMem_range :
    ((((1 / 2 : ℝ), (0 : ℝ)) : ℝ × ℝ) : OnePoint (ℝ × ℝ)) ∉ Set.range toGeneralized := by
  rw [mem_range_toGeneralized_iff]
  rintro (h | ⟨α, β, -, he⟩)
  · exact OnePoint.coe_ne_infty _ h
  · have h2 : (1 / 2 : ℝ) = α := congrArg Prod.fst (OnePoint.coe_injective he)
    have h3 : (2 * α : ℝ) = 1 := by rw [← h2]; norm_num
    have h4 : 2 * α = 1 := by exact_mod_cast h3
    omega

/-- Link with `Hyperbolic.dehnFillingParameter`. The point of the sphere is that of the filling
data: the pair of a solid torus that is glued in, or nothing. -/
theorem toGeneralized_eq_dehnFillingParameter (d : primitiveCoefficients) :
    toGeneralized d = Hyperbolic.dehnFillingParameter
      (Option.map (fun p : ℤ × ℤ => ((p.1 : ℝ), (p.2 : ℝ))) d.1) := by
  obtain ⟨c, rfl | ⟨α, β, h, rfl⟩⟩ := d
  · rfl
  · rfl

end Published2.DehnFilling.GeneralizedCoefficientSanity
