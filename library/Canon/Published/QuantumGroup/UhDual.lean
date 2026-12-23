/-
The dual of a representation of the h-adic quantum group.
-/
import Canon.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhHopf
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The dual of a representation of `U_h(𝔤)`

A representation of the h-adic quantum group `QuantumGroup.UhB k C t` on a module `V` over
`k⟦X⟧` gives one on the dual module, through the antipode `S`: an element `x` sends a linear form
`φ` to `φ ∘ ρ (S x)`.

## Main definitions

* `Published.QuantumGroup.uhDualRep ρ`: the dual of the representation `ρ`.
-/

open PowerSeries

open _root_.QuantumGroup

namespace Published.QuantumGroup

variable {I k V : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  [AddCommGroup V] [Module k⟦X⟧ V]

/-- The **dual**, or contragredient, of a representation `ρ` of the h-adic quantum group on a
module `V`: an element `x` acts on the linear forms on `V` by the transpose of `ρ (S x)`, where
`S` is the antipode, so `(x φ) v = φ (S x v)`.

See more: standard notion (Snyder, Tingley, The half-twist for U_q(g) representations, arXiv:0810.0084, §2: the
dual of a module over a quantum enveloping algebra; Etingof, Semenyakin, A brief introduction to
quantum groups, arXiv:2106.05252, 2.4.1; Grinberg, Reiner, Hopf Algebras in Combinatorics,
arXiv:1409.8356, Remark 1.4.9)
See more: khovanov-functor-valued-tangles p.58
Convention: the left dual, with the antipode `S` and not its inverse. -/
noncomputable def uhDualRep (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V) :
    UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ (Module.Dual k⟦X⟧ V) :=
  AlgHom.ofLinearMap
    (Module.Dual.transpose (R := k⟦X⟧) ∘ₗ ρ.toLinearMap ∘ₗ UhB.antipode k C t)
    (by
      ext φ v
      simp [Module.Dual.transpose_apply, UhB.antipode_one])
    (fun a b => by
      ext φ v
      simp [Module.Dual.transpose_apply, UhB.antipode_mul])

end Published.QuantumGroup
