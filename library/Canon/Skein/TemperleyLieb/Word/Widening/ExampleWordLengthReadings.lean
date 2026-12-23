import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Group.TypeTags.Basic

namespace TemperleyLieb.WordLengthReadings

/-- The exponent sum of `a b a⁻¹ b⁻¹` is `0`, and its word length is `4` (`a ≠ b`). -/
theorem exponentSum_band_commutator (n : ℕ) (a b : {p : Fin n × Fin n // p.2 < p.1})
    (hab : a ≠ b) :
    Multiplicative.toAdd (FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))
        (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹)) = 0 ∧
      FreeGroup.norm
        (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹) = 4 := by
  refine ⟨?_, ?_⟩
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    rfl
  · have hL : FreeGroup.IsReduced [(a, true), (b, true), (a, false), (b, false)] :=
      FreeGroup.isReduced_cons_cons.2 ⟨fun _ => rfl, FreeGroup.isReduced_cons_cons.2
        ⟨fun h => absurd h.symm hab, FreeGroup.isReduced_cons_cons.2
          ⟨fun _ => rfl, FreeGroup.IsReduced.singleton⟩⟩⟩
    change FreeGroup.norm (FreeGroup.mk [(a, true), (b, true), (a, false), (b, false)]) = 4
    rw [FreeGroup.norm, FreeGroup.toWord_mk, hL.reduce_eq]
    rfl

/-- The spelling `a a a⁻¹` has three letters as written, and word length `1`. -/
theorem spelling_length_band_unreduced (n : ℕ) (a : {p : Fin n × Fin n // p.2 < p.1}) :
    [(a, true), (a, true), (a, false)].length = 3 ∧
      FreeGroup.norm (FreeGroup.mk [(a, true), (a, true), (a, false)]) = 1 := by
  refine ⟨rfl, ?_⟩
  have h : FreeGroup.mk [(a, true), (a, true), (a, false)] = FreeGroup.of a :=
    mul_inv_cancel_right (FreeGroup.of a) (FreeGroup.of a)
  rw [h]
  exact FreeGroup.norm_of a

end TemperleyLieb.WordLengthReadings
