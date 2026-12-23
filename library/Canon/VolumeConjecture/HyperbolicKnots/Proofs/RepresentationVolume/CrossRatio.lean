import Canon.Lemmas.ExtendedBloch.TupleSymbol
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Volume

/-!
# The Bloch–Wigner function of a cross-ratio

The value of the symbol of four points is the Bloch–Wigner function of their cross-ratio.  It
changes its sign when two of the points are exchanged and under complex conjugation.

## Main results

* `KashaevVolumeConjecture.blochWignerHom_tupleSymbol`
* `KashaevVolumeConjecture.blochWigner_inv`, `KashaevVolumeConjecture.blochWigner_conj`
-/

noncomputable section

open FiniteTypeFoundations
open scoped OnePoint ComplexConjugate

namespace KashaevVolumeConjecture

/-- **The value of the symbol of four points** is the Bloch–Wigner function of their cross-ratio. -/
theorem blochWignerHom_tupleSymbol (x : Fin 4 → OnePoint ℂ) :
    blochWignerHom (PreBloch.tupleSymbol x) =
      Complex.blochWigner (PreBloch.crossRatio (x 0) (x 1) (x 2) (x 3)) := by
  by_cases h : Function.Injective x
  · rw [PreBloch.tupleSymbol_of_injective h,
      FurtherNotions.UnorderedGluing.blochWignerHom_symbol_eq]
    rfl
  · rw [PreBloch.tupleSymbol_of_not_injective h, map_zero]
    rw [PreBloch.injective_iff_crossRatio, not_and_or, not_not, not_not] at h
    rcases h with h | h <;> rw [h]
    · exact_mod_cast (FurtherTheory.QuadType.blochWigner_ofReal 0).symm
    · exact_mod_cast (FurtherTheory.QuadType.blochWigner_ofReal 1).symm

/-- The Bloch–Wigner function changes its sign under inversion. -/
theorem blochWigner_inv (z : ℂ) : Complex.blochWigner z⁻¹ = -Complex.blochWigner z := by
  have h := congrArg blochWignerHom (PreBloch.tupleSymbol_swap_left ((0 : ℂ) : OnePoint ℂ) ∞
    ((1 : ℂ) : OnePoint ℂ) (z : OnePoint ℂ))
  rw [map_neg, blochWignerHom_tupleSymbol, blochWignerHom_tupleSymbol] at h
  simpa [PreBloch.crossRatio, PreBloch.det, PreBloch.coord] using h

/-- The Bloch–Wigner function changes its sign under complex conjugation. -/
theorem blochWigner_conj (z : ℂ) : Complex.blochWigner (conj z) = -Complex.blochWigner z := by
  by_cases him : z.im = 0
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext rfl him.symm⟩
    rw [Complex.conj_ofReal, FurtherTheory.QuadType.blochWigner_ofReal, neg_zero]
  · have hz : z ≠ 0 ∧ z ≠ 1 := ⟨fun h => him (by simp [h]), fun h => him (by simp [h])⟩
    have hz' : conj z ≠ 0 ∧ conj z ≠ 1 :=
      ⟨by simpa using hz.1, fun h => hz.2 (by simpa using congrArg conj h)⟩
    have h := wignerShape_of_eq_conj (z := ⟨z, hz⟩) (w := ⟨conj z, hz'⟩)
      (Complex.mem_slitPlane_iff.2 (.inr (by simpa using him))) rfl
    rwa [← blochWignerHom_symbol, ← blochWignerHom_symbol,
      FurtherNotions.UnorderedGluing.blochWignerHom_symbol_eq,
      FurtherNotions.UnorderedGluing.blochWignerHom_symbol_eq] at h

/-- The cross-ratio of four complex numbers. -/
theorem crossRatio_coe (a b c d : ℂ) :
    PreBloch.crossRatio a b c d = (d - a) * (c - b) / ((d - b) * (c - a)) := by
  simp [PreBloch.crossRatio, PreBloch.det, PreBloch.coord]

/-- The cross-ratio of three complex numbers and `∞`. -/
theorem crossRatio_coe_infty (a b c : ℂ) :
    PreBloch.crossRatio a b c ∞ = (c - b) / (c - a) := by
  simp [PreBloch.crossRatio, PreBloch.det, PreBloch.coord]

end KashaevVolumeConjecture
