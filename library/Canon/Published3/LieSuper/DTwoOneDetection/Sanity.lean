/-
Tests for the elements of Vogel's algebra that only `D(2,1;α)` detects.
-/
import Canon.Published3.LieSuper.DTwoOneDetection
import Canon.Lemmas.LieSuper.Ladder.BasicSimple
import Canon.Lemmas.LieSuper.Ladder.DTwoOneWitness
import Canon.LieSuper.Classical.Sanity

/-!
# Tests for `Published3.LieSuper.IsDetectedOnlyByDTwoOne`

An element with the property, a product of five polynomials in the elements `t`, `x_3` and `x_5` of
Vogel's algebra, and elements without it: the unit, which `sl(2)` detects, and zero and `t`, which
no `D(2,1;α)` detects. The product of `t` and an element with the property is detected by no basic
simple Lie superalgebra.
-/

noncomputable section

universe u

namespace Published3.LieSuper

open _root_.Jacobi LieSuperalgebraB LieSuperalgebraB.ClassicalSanity

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Algebra ℚ K]

/-- An element of Vogel's algebra that is detected by `D(2,1;α)` alone. -/
theorem isDetectedOnlyByDTwoOne_vogelU : IsDetectedOnlyByDTwoOne K Lambda.vogelU := by
  refine ⟨fun L _ _ g B hg hB hD => hg.vogelCharacter_vogelU (not_exists.mpr hD) hB, ?_⟩
  obtain ⟨L, _, _, g, B, α, h1, h2, h3, h4⟩ :=
    exists_isDTwoOneAlpha_vogelCharacter_vogelU_ne_zero.{u, u} (K := K)
  exact ⟨L, _, _, g, B, α, h1, h3, h2, h4⟩

/-- The element `t` does not have the property: the Killing form of `D(2,1;α)` is zero, and so is
its character on `t`. -/
theorem not_isDetectedOnlyByDTwoOne_T : ¬IsDetectedOnlyByDTwoOne K Lambda.T := by
  rintro ⟨-, L, _, _, g, B, α, hg, hB, hD, h⟩
  have := hg.1
  exact h (vogelCharacter_eq_of_val_eq_triangle hB hg.2.1 (fun x y => by
    rw [hD.supertrace_bracket_comp_bracket, mul_zero, zero_mul]) Lambda.T Lambda.val_T)

/-- Zero does not have the property: no Lie superalgebra detects it. -/
theorem not_isDetectedOnlyByDTwoOne_zero : ¬IsDetectedOnlyByDTwoOne K 0 := by
  rintro ⟨-, L, _, _, g, B, α, hg, hB, -, h⟩
  have := hg.1
  obtain ⟨χ, hχ⟩ := exists_ringHom_vogelCharacter_of_isSimple hB hg.2.1
  exact h ((hχ 0).symm.trans (map_zero χ))

/-- No basic simple Lie superalgebra detects the product of `t` and an element that is detected by
`D(2,1;α)` alone. -/
theorem IsDetectedOnlyByDTwoOne.vogelCharacter_T_mul {u : Lambda}
    (hu : IsDetectedOnlyByDTwoOne K u) {L : Type u} [AddCommGroup L] [Module K L]
    {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} (hg : g.IsBasicSimple)
    (hB : g.IsMetrized B) : g.vogelCharacter B (Lambda.T * u) = 0 := by
  have := hg.1
  obtain ⟨χ, hχ⟩ := exists_ringHom_vogelCharacter_of_isSimple hB hg.2.1
  rw [← hχ, map_mul, hχ, hχ]
  by_cases hD : ∃ α : K, g.IsDTwoOneAlpha α
  · obtain ⟨α, hD⟩ := hD
    rw [vogelCharacter_eq_of_val_eq_triangle hB hg.2.1 (t := 0) (fun x y => by
      rw [hD.supertrace_bracket_comp_bracket, mul_zero, zero_mul]) Lambda.T Lambda.val_T, zero_mul]
  · rw [hu.1 L g B hg hB (not_exists.mp hD), mul_zero]

/-- The unit of Vogel's algebra does not have the property: every basic simple Lie superalgebra
detects it, for instance `sl(2)`. -/
theorem not_isDetectedOnlyByDTwoOne_one : ¬IsDetectedOnlyByDTwoOne K 1 := by
  intro h
  have hs := (sl_isBasicSimple K 2 0 (by decide) (by decide)).1
  have := hs.1
  obtain ⟨hsl, hB⟩ := sl_isMetrized (F := K) (m := 2) (n := 0) (by decide)
  obtain ⟨χ, hχ⟩ := exists_ringHom_vogelCharacter_of_isSimple hB hs.2.1
  have h1 := h.1 _ _ _ hs hB fun α hα => by
    have h17 := finrank_of_isDTwoOneAlpha _ α hα
    have h3 := finrank_of_isSl _ 2 0 (by decide) hsl
    rw [h17] at h3
    exact absurd h3 (by decide)
  rw [← hχ, map_one] at h1
  exact one_ne_zero h1

end Published3.LieSuper

end
