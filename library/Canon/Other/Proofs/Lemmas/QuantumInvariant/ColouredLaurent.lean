import Canon.Other.Proofs.Lemmas.Algebra.IntegralTrace
import Canon.Other.Proofs.Lemmas.Algebra.Laurent.IntegrallyClosed
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Weyl.Specialisation

/-!
# Coloured numbers as integral Laurent polynomials

At the generic parameter the coloured number of a braid in Weyl modules is integral over
`ℤ[s, s⁻¹]`, hence lies in it. As it is also one fraction of Laurent polynomials at every
parameter, it is the same integral Laurent polynomial at every parameter.

## Main results

* `Canon.LusztigSpecialisation.exists_laurent_isColouredInvariant`
-/

noncomputable section

open TensorProduct
open scoped LaurentPolynomial

namespace Canon.LusztigSpecialisation

open lusztigForm (laurentQ evalLaurent_map_laurentQ)

/-- An integral Laurent polynomial read with rational coefficients has the same values. -/
lemma evalLaurent_eval₂_laurentQ (Q : ℤ[T;T⁻¹]) {k : Type*} [Field k] [CharZero k] (s : kˣ) :
    evalLaurent s (LaurentPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℚ)) laurentQ Q) =
      LaurentPolynomial.eval₂ (Int.castRingHom k) s Q := by
  induction Q using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T m a =>
    simp only [map_mul, LaurentPolynomial.eval₂_T, eq_intCast, map_intCast]
    congr 1
    have h : ∀ u : (LaurentPolynomial ℚ)ˣ, evalLaurent s (u : LaurentPolynomial ℚ) =
        (Units.map (evalLaurent s : LaurentPolynomial ℚ →* k) u : k) := fun _ => rfl
    rw [h, map_zpow, evalLaurent_map_laurentQ]

variable {I : Type*} [Fintype I] {D : CartanDatum I} {J : Type*} [Fintype J]

/-- The coloured number of a braid in Weyl modules is one integral Laurent polynomial in `s` at
every parameter. -/
theorem exists_laurent_isColouredInvariant (hD : D.IsFiniteType) (g : J → I → ℕ) {n : ℕ}
    (β : BraidGroup n) (colour : Fin n → J)
    (hcolour : ∀ p, colour (BraidGroup.toPerm β p) = colour p) :
    ∃ P : ℤ[T;T⁻¹], ∀ {k : Type} [Field k] [CharZero k] (ζ s : kˣ),
      s ^ D.weightDenominator = ζ →
        IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β colour
          (LaurentPolynomial.eval₂ (Int.castRingHom k) s P) := by
  classical
  set ζ₀ : (RatFunc ℚ)ˣ := qVar ^ D.weightDenominator with hζ₀
  have hζ : Function.Injective (evalLaurent ζ₀) :=
    evalLaurent_qVar_pow_injective D.weightDenominator_pos
  have hq : Function.Injective (evalLaurent (qVar : (RatFunc ℚ)ˣ)) := by
    simpa using evalLaurent_qVar_pow_injective one_pos
  have := fun j => finiteDimensional_weylModule (ζ := ζ₀) (n := g j) hD
  let V := ∀ j, WeylModule D ζ₀ (g j)
  have hV : IsTypeOne D ζ₀ V := isTypeOne_pi fun j => isTypeOne_weylModule D ζ₀ _
  obtain ⟨word, hword⟩ := hD.exists_isLongestWord
  obtain ⟨R, hR, hbij, -⟩ := exists_isRMatrixAction hζ hD (s := qVar) rfl hword hV hV
  obtain ⟨ρ, hρ⟩ := hR.exists_braidHom hζ hD (isFGenerated_weylProduct hζ) hbij n
  have hL : IsModuleLattice D hζ V (weylProductLattice D ζ₀ g qVar) :=
    isModuleLattice_weylProductLattice hζ hD (L := D.weightDenominator) rfl
  have := hL.finiteDimensional_power (n := n)
  set x₀ := LinearMap.trace (RatFunc ℚ) (⨂[RatFunc ℚ] _ : Fin n, V)
    ((ρ β : Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] _ : Fin n, V)) *
      PiTensorProduct.map fun p => colouredPivot D ζ₀ (fun j => WeylModule D ζ₀ (g j)) (colour p))
  have hint : IsIntegral (laurentSubring (qVar : (RatFunc ℚ)ˣ)) x₀ := isIntegral_trace_of_map_le _
    hL.powerLattice_fg hL.span_powerLattice fun z hz =>
      hR.braidHom_mem_powerLattice hD hL hρ β _ (map_mem_powerLattice
        (fun p a ha => colouredPivot_mem (L := D.weightDenominator) rfl (colour p) ha hζ) hz)
  obtain ⟨P, hP⟩ := mem_range_integralLaurentHom_of_isIntegral hint
  have hx₀ : IsColouredInvariant D ζ₀ qVar (fun j => WeylModule D ζ₀ (g j)) β colour x₀ :=
    .of_trace ⟨hD, inferInstanceAs (FiniteDimensional (RatFunc ℚ) V),
      fun j => isTypeOne_weylModule D ζ₀ _, hcolour, word, R, ρ, hR, hρ, rfl⟩
  obtain ⟨N, d, hN⟩ := exists_fraction_isColouredInvariant g hD β colour
  let P' : LaurentPolynomial ℚ :=
    LaurentPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℚ)) lusztigForm.laurentQ P
  have hcross : P' * d = N := hq <| by
    rw [map_mul, evalLaurent_eval₂_laurentQ P qVar, ← (hN ζ₀ qVar x₀ hx₀).2]
    exact congrArg (· * evalLaurent qVar d) hP
  refine ⟨P, fun {k} _ _ ζ s hs => ?_⟩
  obtain ⟨x, hx⟩ := exists_isColouredInvariant_weylModule g hD hs β colour hcolour
  obtain ⟨hd, he⟩ := hN ζ s x hx
  convert hx
  refine mul_right_cancel₀ hd ?_
  rw [he, ← evalLaurent_eval₂_laurentQ P s, ← map_mul, hcross]

end Canon.LusztigSpecialisation

end
