/-
The encoding of qudits in metaplectic anyons.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Qudits in metaplectic anyons

Let `N > 1` be odd.  Four metaplectic anyons with the total charge `Y_i` have `N` states: the first
pair may have any charge `a` in `ℤ/N`, and the second pair has the charge `i - a`.  They encode one
qudit with `N` basis states.  A register of `n` qudits takes `2 n` pairs of anyons.

## Main definitions

* `Published3.Metaplectic.pairCharges ε x`: the charges of the pairs in a basis state.
* `Published3.Metaplectic.quditEncoding R ε`: the encoding of all states.
-/

namespace Published3.Metaplectic

variable {n N : ℕ}

/-- The charges of the `2 n` pairs of metaplectic anyons that encode the basis state `x` of a
register of `n` qudits: the qudit `i` takes the pairs `2 i` and `2 i + 1`, whose charges are `x i`
and `ε i - x i` for the fixed total charge `ε i`.

See more: cui-wang-universal-quantum-computation p.12
Convention: a pair of the type `Y_a` has the charge `a` or `-a`, and the total charge tells which; the source names only the types, and it lists the five basis states of one qudit for `N = 5` and `ε = 1` in another order. -/
def pairCharges (ε x : Fin n → ZMod N) (p : Fin (n * 2)) : ZMod N :=
  if p.modNat = 0 then x p.divNat else ε p.divNat - x p.divNat

/-- The **encoding of a register of qudits** in metaplectic anyons: it sends the basis state `x` of
the register to the state of the anyons whose pairs have the charges `pairCharges ε x`.  The blocks
of four anyons have the fixed total charges `ε i`.

See more: cui-wang-universal-quantum-computation p.10
See more: cui-wang-universal-quantum-computation p.12
Convention: the value of a qudit is the charge of its first pair; a pair of type `Y_a` has the charge `a` or `-a`, which the total charge tells; states of the anyons are functions of these charges, while the source fixes the total charge, orders the basis states otherwise and, for `N = 3`, negates `Y`, `Y`. -/
noncomputable def quditEncoding (R : Type*) [Semiring R] (ε : Fin n → ZMod N) :
    ((Fin n → ZMod N) → R) →ₗ[R] (Fin (n * 2) → ZMod N) → R :=
  Function.ExtendByZero.linearMap R (pairCharges ε)

end Published3.Metaplectic
