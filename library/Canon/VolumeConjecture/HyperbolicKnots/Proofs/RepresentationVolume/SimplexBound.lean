import Canon.Lemmas.ExtendedBloch.TupleSymbol
import Canon.Lemmas.Hyperbolic.IdealCycleVolume
import Canon.Manifold3.GromovNorm.Proofs.SimplexBound

/-!
# The bound on the volume of an ideal simplex

The Bloch–Wigner function at the symbol of four points at infinity is at most the volume of the
regular ideal simplex.

## Main results

* `KashaevVolumeConjecture.RepresentationVolume.abs_blochWignerHom_tupleSymbol_le`
-/

open Hyperbolic FiniteTypeFoundations
open scoped Real OnePoint

namespace KashaevVolumeConjecture.RepresentationVolume

/-- The Bloch–Wigner function at a symbol is at most the volume of the regular ideal simplex. -/
theorem abs_blochWignerHom_symbol_le (z : PreBloch.Shape) :
    |blochWignerHom (PreBloch.Group.symbol z)| ≤ v3 := by
  have key : ∀ {α β γ : ℝ}, 0 < α → 0 < β → 0 < γ → α + β + γ = π →
      |lobachevsky α + lobachevsky β + lobachevsky γ| ≤ v3 := fun hα hβ hγ h => by
    rw [Manifold3.GromovThurston.v3_eq, abs_of_pos (sum_lobachevsky_pos hα hβ hγ h)]
    exact lobachevsky_add_add_le hα hβ hγ h
  rw [blochWignerHom_symbol]
  rcases lt_trichotomy z.1.im 0 with him | him | him
  · obtain ⟨α, β, γ, hα, hβ, hγ, h, hw⟩ := exists_angleVertex_eq
      (w := (starRingEnd ℂ) z.1) (by simpa using him)
    rw [wignerShape_eq_neg_sum_lobachevsky hα hβ hγ h him hw.symm, abs_neg]
    exact key hα hβ hγ h
  · rw [wignerShape_eq_zero him, abs_zero]
    exact ENNReal.toReal_nonneg
  · obtain ⟨α, β, γ, hα, hβ, hγ, h, hw⟩ := exists_angleVertex_eq him
    rw [wignerShape_eq_sum_lobachevsky hα hβ hγ h hw.symm]
    exact key hα hβ hγ h

/-- **The volume of an ideal simplex** is at most that of the regular one. -/
theorem abs_blochWignerHom_tupleSymbol_le (x : Fin 4 → OnePoint ℂ) :
    |blochWignerHom (PreBloch.tupleSymbol x)| ≤ v3 := by
  by_cases h : Function.Injective x
  · rw [PreBloch.tupleSymbol_of_injective h]
    exact abs_blochWignerHom_symbol_le _
  · rw [PreBloch.tupleSymbol_of_not_injective h, map_zero, abs_zero]
    exact ENNReal.toReal_nonneg

end KashaevVolumeConjecture.RepresentationVolume
