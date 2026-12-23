import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyColour

/-!
# Ring maps and values of Laurent polynomials

A ring endomorphism of the complex numbers carries the value of an integer Laurent polynomial at a
unit to its value at the image of the unit.

## Main results

* `Canon.map_bracketEval`
-/

noncomputable section

namespace Canon

/-- Ring maps carry values of Laurent polynomials to values. -/
theorem map_bracketEval (σ : ℂ →+* ℂ) (a : ℂˣ) (p : LaurentPolynomial ℤ) :
    σ (bracketEval a p) = bracketEval (Units.map (σ : ℂ →* ℂ) a) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | C_mul_T n x =>
    simp [bracketEval, map_zpow₀]

end Canon

end
