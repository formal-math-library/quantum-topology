import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.SpaceSpan

/-!
# The bracket is faithful on the skeins of space

Every link of space is a multiple of the empty link, whose bracket is one, so a skein of space
with bracket zero is zero.
-/

noncomputable section

open scoped Manifold

namespace Canon.Skein.SpaceBracket

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A skein of space with bracket zero is zero. -/
theorem eq_zero_of_spaceBracket_eq_zero {x : SkeinModule (standardOrientation 3) R A}
    (hx : spaceBracket A x = 0) : x = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t : R,
      x = t • SkeinModule.mk (standardOrientation 3) R A (FramedLink.emptyLink _ _) := by
    clear hx
    induction x using SkeinModule.induction_on with
    | h0 => exact ⟨0, (zero_smul _ _).symm⟩
    | hmk a L =>
      obtain ⟨t, ht⟩ := Skein.PlanarCircle.exists_mk_eq_smul_empty R A L
      exact ⟨a * t, by rw [ht, smul_smul]⟩
    | hadd a b ha hb =>
      obtain ⟨s, rfl⟩ := ha
      obtain ⟨t, rfl⟩ := hb
      exact ⟨s + t, (add_smul _ _ _).symm⟩
  rw [map_smul, spaceBracket_empty, smul_eq_mul, mul_one] at hx
  rw [hx, zero_smul]

end Canon.Skein.SpaceBracket

end
