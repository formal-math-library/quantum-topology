import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.Root
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleOperator
import Canon.Other.Proofs.QuantumInvariant.WRT.SUn

/-!
# The sum over colours of the model links of Seifert manifolds

At the level `k` of `SU(n)` a chain hanging from a component of weight `b` sums over the weights
of its components the Hopf link values and the twists to the framings, and the model with chains
`cs` and `h` handles sums these over the weight of the centre, a handle dividing twice by its
quantum dimension.

## Main definitions

* `Canon.CartanDatum.suQuantumDimension`, `suTwistValue`, `suHopfValue`;
* `Canon.CartanDatum.suChainValue`, `Canon.CartanDatum.suModelValue`.
-/

noncomputable section

namespace Canon.CartanDatum

open LusztigSpecialisation

variable (n k : ℕ)

/-- The quantum dimension of the weight at the level `k` of `SU(n)`. -/
def suQuantumDimension (a : Fin (n - 1) → ℕ) : ℂ :=
  (typeA (n - 1)).weylQuantumDimension ((typeA (n - 1)).quantumParameter (suLevelRoot n k)) a

/-- The twist of the weight at the level `k` of `SU(n)`, the value of a positive curl. -/
def suTwistValue (a : Fin (n - 1) → ℕ) : ℂ :=
  (((typeA (n - 1)).rMatrixRoot (suLevelRoot n k) ^ weylTwistExponent (typeA (n - 1)) a : ℂˣ) : ℂ)

/-- The value of the Hopf link with the weights `a` and `b` at the level `k` of `SU(n)`. -/
def suHopfValue (a b : Fin (n - 1) → ℕ) : ℂ :=
  (typeA (n - 1)).levelCharacter (k + n) a b * suQuantumDimension n k b

/-- The sum over the weights of the components of a chain with framings `cs` hanging from a
component of weight `b`, that component's own unknot included. -/
def suChainValue : List ℤ → (Fin (n - 1) → ℕ) → ℂ
  | [], b => suQuantumDimension n k b
  | c :: cs, b => ∑ a ∈ levelWeights n k,
      suTwistValue n k a ^ c * suHopfValue n k a b * suChainValue cs a

/-- The value in the colour of the level of the model link with chains `cs` and `h` handles. -/
def suModelValue (cs : List (List ℤ)) (h : ℕ) : ℂ :=
  ∑ b ∈ levelWeights n k, suQuantumDimension n k b ^ 2 *
    ((∑ a ∈ levelWeights n k, suQuantumDimension n k a ^ 2) / suQuantumDimension n k b) ^ (2 * h) *
      (cs.map fun c => suChainValue n k c b / suQuantumDimension n k b).prod

end Canon.CartanDatum

end
