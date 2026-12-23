import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.CurlValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.Slide
import Canon.Other.Proofs.QuantumInvariant.WRT.SimpleLie

/-!
# The roots of the levels lie in `Z'_g`

At a level `ℓ` that is a multiple of the lacing number, at least the lacing number times the dual
Coxeter number, the colour `Ω_g` is a strong Kirby colour.

## Main results

* `Canon.CartanDatum.IsNormalisedSimple.isWRTRoot_kirbyLevelRoot`
-/

noncomputable section

namespace Canon.CartanDatum

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}

/-- **The root of a level lies in `Z'_g`.** -/
theorem IsNormalisedSimple.isWRTRoot_kirbyLevelRoot (hD : D.IsNormalisedSimple)
    (hℓd : D.lacingNumber ∣ ℓ) (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ) :
    D.IsWRTRoot (D.kirbyLevelRoot ℓ) :=
  have h := hD.isStrongHandleSlideColour_kirbyCandidate hℓd hℓ
  ⟨h.1.1.2, ⟨h, h.1, fun ε => hD.exists_curlValue_ne_zero hℓd hℓ ε⟩, hD⟩

end Canon.CartanDatum

end
