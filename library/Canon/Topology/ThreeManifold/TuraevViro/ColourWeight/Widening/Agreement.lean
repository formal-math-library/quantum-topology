import Canon.Topology.ThreeManifold.TuraevViro.ColourWeight
import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic.Widening.CheckColorWeightPrinted

/-!
# The weight of a colour and the balanced quantum integer

The weight `TuraevViro.colourWeight`, given by the quotient `(q^n - q^(-n)) / (q - q⁻¹)`, agrees
with `QuantumGroup.colorWeight`, given by the division-free balanced quantum integer, at every
unit `q` of `ℂ` with `q ≠ q⁻¹`.
-/

namespace TuraevViro.ColourWeightAgreement

/-- For a nonzero complex number `q` with `q ≠ q⁻¹`, the weight of a colour computed from the
balanced quantum integer is the quotient form `TuraevViro.colourWeight`. -/
theorem colorWeight_eq_colourWeight (q : ℂˣ) (i : ℕ) (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0) :
    QuantumGroup.colorWeight q i = TuraevViro.colourWeight (q : ℂ) i := by
  have key := QuantumGroup.CheckColorWeightPrinted.sub_inv_mul_balancedInt_natCast q (i + 1)
  push_cast at key
  rw [QuantumGroup.colorWeight, TuraevViro.colourWeight, ← key, mul_div_cancel_left₀ _ hq]

end TuraevViro.ColourWeightAgreement
