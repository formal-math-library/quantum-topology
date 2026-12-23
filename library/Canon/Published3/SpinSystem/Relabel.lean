import Canon.Lemmas.Links3.SpinSystem.LocalObservables
import Canon.Lemmas.Links3.SpinSystem.MoveSites

/-!
# Moving the sites of local observables

An injection of the sites of one quantum spin system in those of another with the same levels
carries the local observables of the first to local observables of the second.

## Main definitions

* `Published3.LocalObservables.relabel φ`: this homomorphism of star algebras.
* `Published3.TensorPower.shift n`: the shift by one site of the infinite tensor power of the
  `n × n` matrices.
-/

namespace Published3

open Quantum.Lattice SpinSystem

/-- The homomorphism of star algebras that moves the local observables along an injection `φ` of the
sites: a tensor product of operators `A x` at finitely many sites `x` goes to the tensor product
with `A x` at the site `φ x` and the identity at all other sites.

See more: standard notion (functoriality of the infinite tensor product of matrix algebras in injections of the index set) -/
noncomputable def LocalObservables.relabel {V W : Type*} [DecidableEq V] [DecidableEq W] {d : W → ℕ}
    (φ : V ↪ W) : LocalObservables (fun x => d (φ x)) →⋆ₐ[ℂ] LocalObservables d :=
  lift (fun X => (of (X.map φ)).comp (moveSites φ X)) fun _ Y h a =>
    (congrArg (of (Y.map φ)) (inclusion_moveSites φ h a)).symm.trans (of_inclusion _ _)

/-- The **shift** `a ↦ 1 ⊗ a` of the infinite tensor power of the algebra of `n × n` matrices: the
endomorphism that moves every tensor factor to the next place.

Original citation: Powers, An index theory for semigroups of *-endomorphisms of B(H) and type II₁ factors.
See more: standard notion (Bratteli, Jorgensen and Price, Endomorphisms of B(H), arXiv:funct-an/9408001, §5
(after Powers, 1988)) -/
noncomputable def TensorPower.shift (n : ℕ) : TensorPower n →⋆ₐ[ℂ] TensorPower n :=
  LocalObservables.relabel (d := fun _ => n) (addRightEmbedding 1)

end Published3
