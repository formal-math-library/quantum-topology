import Canon.Other.Proofs.QuantumInvariant.WRT.SimpleLie

/-!
# Roots of unity at which the invariant of the surgery is defined

At a root of `Z'_g` the parameters of the modules are roots of unity and the curled unknots in the
Kirby colour have non-zero values.

## Main results

* `Canon.CartanDatum.IsWRTRoot.isOfFinOrder_rMatrixRoot`
* `Canon.CartanDatum.IsWRTRoot.isOfFinOrder_quantumParameter`
* `Canon.CartanDatum.IsWRTRoot.exists_curlValue`
-/

noncomputable section

namespace Canon.CartanDatum

open LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ}

/-- The root `s` of the parameter is a root of unity. -/
theorem IsWRTRoot.isOfFinOrder_rMatrixRoot (hζ : D.IsWRTRoot ζ) :
    IsOfFinOrder (D.rMatrixRoot ζ : ℂ) :=
  Units.isOfFinOrder_val.2 hζ.1.pow

/-- The parameter is a root of unity. -/
theorem IsWRTRoot.isOfFinOrder_quantumParameter (hζ : D.IsWRTRoot ζ) :
    IsOfFinOrder (D.quantumParameter ζ : ℂ) :=
  Units.isOfFinOrder_val.2 hζ.1.pow

/-- The curled unknots in the Kirby colour have non-zero values. -/
theorem IsWRTRoot.exists_curlValue (hζ : D.IsWRTRoot ζ) :
    ∃ u : ℤˣ → ℂ, ∀ e : ℤˣ, u e ≠ 0 ∧ D.IsColourValue ζ (BraidGroup.σ (n := 2) 0 ^ (e : ℤ))
      (fun _ ↦ ()) (fun _ : Unit ↦ D.kirbyCandidate ζ) (u e) :=
  Classical.skolem.1 hζ.2.1.2.2

end Canon.CartanDatum

end
