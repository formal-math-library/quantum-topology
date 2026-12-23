/-
The associativity of the derived tensor product of p-DG modules.
-/
import Canon.Lemmas.PDG.Morita.TensorComm
import Canon.Published3.PDG.DerivedTensor

/-!
# Associativity of the derived tensor product of p-DG modules

## Main definitions

* `Published3.PDG.derivedTensorAssoc M W`: the derived tensor functor of `M ⊗ W` is that of `W`
  followed by that of `M`.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- The **associativity** of the derived tensor product: the derived tensor functor of `M ⊗ W` is
that of `W` followed by that of `M`.  At a p-DG module `V` the isomorphism is the class of the one
from `(M ⊗ W) ⊗ V` to `M ⊗ (W ⊗ V)` that moves the brackets.

Convention: the tensor products are over the ground field, as for `Published3.PDG.derivedTensor`.

See more: standard notion (associativity of the derived tensor product; Y. Qi, Hopfological algebra, §8) -/
def derivedTensorAssoc (M : PDG.Mod A) (W : PDG.Mod B) :
    derivedTensor (B := B) (tensor M W) ≅ derivedTensor W ⋙ derivedTensor M :=
  M.derivedTensorTensorIso W

end Published3.PDG
