import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleOperator
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistDimension
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistWeights

/-!
# The twist exponent of a weight of the root lattice

For a dominant weight of the root lattice the twist exponent over `s`, with `s ^ L = v`, is `2 L`
times that of the lattice element, so the inverse twist is a power of `q = v ^ 2`.

## Main statements

* `Canon.CartanDatum.IsFiniteType.weylTwistExponent_of_rootHom`
-/

noncomputable section

open AddMonoidAlgebra

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

open LusztigSpecialisation

/-- The twist exponent of a Weyl module with highest weight in the root lattice. -/
theorem IsFiniteType.weylTwistExponent_of_rootHom [Fintype I] (h : D.IsFiniteType)
    {l : I →₀ ℤ} {n : I → ℕ}
    (hn : D.weightLattice.rootHom l = fun i ↦ (n i : ℤ)) :
    weylTwistExponent D n = 2 * (D.weightDenominator * D.twistExponentOfRoot l) := by
  rw [weylTwistExponent, ← hn, h.gcd_mul_weightExponent_rootHom, h.weightPairing_twoRho_rootHom,
    weightPairing_rootHom, ← D.two_mul_halfNorm, twistExponentOfRoot]
  ring

end Canon.CartanDatum

end
