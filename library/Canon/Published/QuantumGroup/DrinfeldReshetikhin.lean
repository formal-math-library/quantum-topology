/-
The central operators of the modules of the restricted quantum group.
-/
import Canon.QuantumGroup.RestrictedBraiding
import Canon.RepresentationTheory.QuantumGroup.YangBaxter

/-!
# The Drinfeld–Reshetikhin map

In a braided category with a quantum trace every object `Y` acts on every object `X`: the double
braiding of `X` with `Y` is closed on the side of `Y`. For the modules of a quantum group this is
the action on `X` of a central element, the image of `Y` under the Drinfeld–Reshetikhin map.

* `Published.QuantumGroup.drinfeldReshetikhin C s ρ σ w`: the operator of the module `σ` on the
  module `ρ`, for the restricted quantum group.
-/

open TensorProduct

namespace Published.QuantumGroup

open _root_.QuantumGroup _root_.QuantumGroup.RestrictedUq

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {B : Type*} [CommRing B]
  (s : Bˣ) {V W : Type*} [AddCommGroup V] [Module B V] [Module.Projective B V] [Module.Finite B V]
  [AddCommGroup W] [Module B W] [Module.Free B W] [Module.Finite B W]

/-- The *Drinfeld–Reshetikhin operator* of the module `σ` on `W` at the module `ρ` on `V`, for the
restricted quantum group at `q = s ^ D`: the partial quantum trace over `W` of the double braiding
`V ⊗ W → W ⊗ V → V ⊗ W`. With `R` the R-matrix it is `(id ⊗ tr_W) ((1 ⊗ K_{2ρ}) R₂₁ R)`, the action
on `V` of a central element that depends on `W` alone.

See more: egno-tensor-categories p.243
See more: sawin-roots-of-unity p.12
See more: sawin-roots-of-unity p.9
Convention: the R-matrix acts on the tensor products of modules, along the reduced word `w` of the longest element of the Weyl group, and the central element is given by its operators on modules; the quantum trace of `W` is the trace after `K_{2ρ}`; for a list `w` that is no such word the value is `0`. -/
noncomputable def drinfeldReshetikhin
    (ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V)
    (σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W)
    (w : List I) : Module.End B V :=
  LinearMap.partialTrace B V W
    ((σ (K (RootDatum.rootLattice C) B (s ^ C.index) C.twoRho)).lTensor V ∘ₗ
      braiding C s σ ρ w ∘ₗ braiding C s ρ σ w)

end Published.QuantumGroup
