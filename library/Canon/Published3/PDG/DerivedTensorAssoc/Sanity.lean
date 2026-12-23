import Canon.Lemmas.Links3.PDG.TensorAssoc
import Canon.Published3.PDG.DerivedTensorAssoc
import Canon.Published3.PDG.TensorAssoc

/-!
# Tests for the associativity of the derived tensor product of p-DG modules

At a p-DG module the isomorphism is the class of the one that moves the brackets.
-/

namespace Published3.PDG.DerivedTensorAssocSanity

open CategoryTheory

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- Value. At `V`, with the tensor products as the values of the derived tensor functors, the
isomorphism is the class of the one from `(M ⊗ W) ⊗ V` to `M ⊗ (W ⊗ V)`. -/
theorem derivedTensorAssoc_app (M : PDG.Mod A) (W V : PDG.Mod B) :
    (derivedTensorAssoc M W).hom.app (PDG.toDerived V) ≫
        (derivedTensor M).map (W.derivedTensorIso V).hom ≫ (M.derivedTensorIso (tensor W V)).hom =
      ((tensor M W).derivedTensorIso V).hom ≫
        (PDG.derivedQ A).map ((PDG.toHomotopy A).map ((tensorAssoc M W).hom.app V)) :=
  TensorAssociativity.derivedTensorTensorIso_app M W V

end Published3.PDG.DerivedTensorAssocSanity
