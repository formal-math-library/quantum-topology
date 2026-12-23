/-
The gates that are obtained by braiding metaplectic anyons.
-/
import Canon.Published3.Metaplectic.BraidGates
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Order.Cover

/-!
# Gates from braiding metaplectic anyons

The states of `2 n` metaplectic anyons with a fixed total charge that are grouped into `n` pairs are
labelled by the charges of the pairs, elements of `ℤ/N` with a fixed sum.  The braid group on `2 n`
strands acts on them by exchanges of neighbouring anyons.

## Main definitions

* `Published3.Metaplectic.braidGates ψ n`: the group of all gates that braiding gives.
-/

namespace Published3.Metaplectic

/-- The **braid gates** of `2 n` metaplectic anyons: the group of unitary matrices that is generated
by the exchanges of the two anyons of a pair, the exchanges of neighbouring anyons of consecutive
pairs, and the phases.

See more: cui-wang-universal-quantum-computation p.10
See more: cui-wang-universal-quantum-computation p.12
Convention: `ψ` stands for `x ↦ e^(-2πix/N)`, `N` odd, where all exchanges are unitary; the source has one total charge, the matrices act on all at once, the states whose charges have the sum `s` being those of total charge `Y_j` for `s = ±j`; phases are included as exchanges are given up to a common phase. -/
def braidGates {N : ℕ} [NeZero N] (ψ : AddChar (ZMod N) ℂ) (n : ℕ) :
    Subgroup (Matrix.unitaryGroup (Fin n → ZMod N) ℂ) :=
  Subgroup.closure {U | (∃ i, U.1 = pairExchange ψ i) ∨
    (∃ i j, i ⋖ j ∧ U.1 = linkExchange ψ i j) ∨ ∃ c : ℂ, U.1 = c • 1}

end Published3.Metaplectic
