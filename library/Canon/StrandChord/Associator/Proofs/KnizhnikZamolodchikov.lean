/-
The Knizhnik–Zamolodchikov associator is an associator: proof.
-/
import Canon.StrandChord.Associator.Statements
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.StrandChord.TwistAssociator

/-!
# The Knizhnik–Zamolodchikov associator is an associator: proof
-/

namespace StrandChord

open CompletedChordAlgebra

/-- The Knizhnik–Zamolodchikov associator `Φ_KZ = φ(u₁₂ / (2 π i), u₂₃ / (2 π i))` is an
associator, and it satisfies the hexagon relation with the inverses of the elements `R`.

Route: the source derives the four properties from the Kontsevich integral; here they are
derived from the differential equation, as in Drinfeld's proof. By
`KZAssociator.phi_eq_kzPhi` and the naturality `KZAssociator.map_kzPhi` of the ratio of the
normalised solutions, `Φ_KZ` is the ratio `KZAssociator.kzPhi` of the chords `u₁₂ / (2 π i)`
and `u₂₃ / (2 π i)` (`KZAssociator.map_lift_phi`), and every cabling map sends it to the ratio
of the images of the chords (`CompletedChordAlgebra.pull_kzPhi`). Property 1, which the source
reads off the explicit formula 10.2.16, is `KZAssociator.kzPhi_of_commute`: deleting a strand
kills one of the two chords, and the ratio of commuting elements is `1`. Property 2, for which
the source computes the Kontsevich integral of two tangles (Section 10.1.10), is
`KZAssociator.kzPhi_swap_mul`, the symmetry `z ↦ 1 - z` of the equation. Property 3, the
combinatorial Kontsevich integral of the trivial tangle on four strands in the source, is
`KZAssociator.kzPhi_pentagon`: the five-cycle relation `KZAssociator.kzPhi_five_cycle`, proved
from the equation in two variables, applied to `u₁₂`, `u₁₂ + u₁₃ + u₂₃`, `u₂₃`,
`u₂₃ + u₂₄ + u₃₄`, `u₃₄`, with the four-term relations `ChordAlgebra.of_chord_mul_comm` and
`ChordAlgebra.of_chord_mul_add` and the shifts `KZAssociator.kzPhi_add_left` and
`KZAssociator.kzPhi_add_right` by central elements. Property 4, for which the source cites
Theorem 10.3.7 and Exercise 14 of Chapter 9, is `KZAssociator.kzPhi_hexagon`, proved from the half
monodromy of the normalised solutions, at the three chords on three strands, whose sum is central,
with `R_ij = exp(π i u_ij / (2 π i))`
(`StrandChord.rMatrix_val_eq_expS`); the assembly is
`StrandChord.isAssociator_kzPhi_chordPart_of`. The hexagon relation with the inverses follows
from the axioms of an associator: `StrandChord.IsAssociator.hexagon_inv`.
Departure: no Kontsevich integral and no explicit formula for the coefficients are used. -/
theorem isAssociator_kzAssociator_proved :
    IsAssociator ℂ kzAssociator ∧
      permute ℂ (finRotate 3) kzAssociator * double ℂ 1 (rMatrix ℂ (0 : Fin 2) 1)⁻¹.val *
          kzAssociator =
        (rMatrix ℂ (0 : Fin 3) 2)⁻¹.val * permute ℂ (Equiv.swap 0 1) kzAssociator *
          (rMatrix ℂ (0 : Fin 3) 1)⁻¹.val :=
  have e : kzAssociator =
      KZAssociator.kzPhi (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
        (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) := by
    unfold kzAssociator evalChords
    exact KZAssociator.map_lift_phi
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) _
  have h : IsAssociator ℂ kzAssociator :=
    e ▸ isAssociator_kzPhi_chordPart_of (by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [Complex.I_ne_zero])
  ⟨h, h.hexagon_inv ℂ⟩

end StrandChord
