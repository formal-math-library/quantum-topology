/-
Maps between the derived tensor functors of p-DG modules.
-/
import Canon.Lemmas.PDG.Morita.TensorComm
import Canon.Published3.PDG.DerivedTensor

/-!
# Maps between derived tensor functors of p-DG modules

## Main definitions

* `Published3.PDG.derivedTensorMap f`: the natural transformation between derived tensor functors
  that a morphism of p-DG modules gives; it is an isomorphism if `f` is a quasi-isomorphism.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- The **natural transformation** between the derived tensor functors of two p-DG modules over `A`
that a morphism `f` between these modules gives: at a p-DG module `V` it is the class of `f ⊗ id`.

Convention: on the derived category of any p-DG algebra `B` in place of that of p-complexes, as for `Published3.PDG.derivedTensor`.

See more: khovanov-qi-approach-categorification-some p.15; khovanov-qi-approach-categorification-some p.17 -/
def derivedTensorMap {M N : PDG.Mod A} (f : M ⟶ N) :
    derivedTensor (B := B) M ⟶ derivedTensor N :=
  Localization.liftNatTrans (PDG.derivedQ B) (PDG.quasiIso B) (M.homotopyTensor ⋙ PDG.derivedQ A)
    (N.homotopyTensor ⋙ PDG.derivedQ A) M.derivedTensor N.derivedTensor
    (PDG.Mod.homotopyTensorMap f)

end Published3.PDG
