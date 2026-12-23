/-
The one-dimensional representations of the quantum group given by signs.
-/
import Canon.QuantumGroup.RootLattice
import Canon.Lemmas.QuantumGroup.Presentation
import Mathlib.Data.Int.Order.Units

/-!
# The sign characters of a quantum group

Unlike a semisimple Lie algebra, the quantum group `U_q(𝔤)` has one-dimensional representations
other than the trivial one: there is one for each choice of signs, one sign for each simple root.
When `q` is not a root of unity there are no others.

## Main definition

* `Published3.signCharacter k q C ε`: the one-dimensional representation attached to the signs `ε`.
-/

noncomputable section

namespace Published3

open _root_.QuantumGroup

variable {I : Type*}

/-- The **sign character** of the quantum group `U_q(𝔤)` with generators `E_i`, `F_i` and
`K_i^{±1}`, attached to a family of signs `ε i = ±1`, one for each simple root: the one-dimensional
representation, that is, the algebra map to the ground field, that kills every `E_i` and every `F_i`
and sends `K_i` to the sign `ε i`.  So `K_μ`, for `μ = ∑ i, m i α_i`, is sent to the product of the
powers `ε i ^ m i`.

See more: egno-tensor-categories p.121 -/
def signCharacter (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I) (ε : I → ℤˣ) :
    Uq k q (RootDatum.rootLattice C) →ₐ[k] k :=
  Uq.lift (fun _ => 0) (fun _ => 0) (fun μ => ((μ.prod fun i m => ε i ^ m : ℤˣ) : ℤ))
    (by simp)
    (fun μ ν => by
      rw [Finsupp.prod_add_index' (by simp) (fun i m n => zpow_add _ m n)]
      push_cast
      rfl)
    (by simp) (by simp)
    (fun i => by simp [RootDatum.rootLattice, Finsupp.prod_neg_index, Int.units_inv_eq_self])
    (by simp) (by simp [qSerre]) (by simp [qSerre])

end Published3
