/-
The braid generators of metaplectic anyons on the charges of the pairs.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.ZMod.Basic

/-!
# Braiding of metaplectic anyons

Let `N > 1` be odd.  The metaplectic anyons of the theory `SO(N)₂` are its simple objects of
dimension `√N`.  When an even number of them is grouped into pairs, the states of fixed total charge
have a basis that is labelled by the charges of the pairs.  These charges are read as elements `a i`
of `ℤ/N`: the object `Y_j` is the charge `j` or `-j`, and the sum of all charges is fixed.  In this
basis the braid generators act by Gaussian matrices.  They are given here up to one common phase and
for an additive character `ψ` of `ℤ/N` in the place of `x ↦ e^(-2πix/N)`.

## Main definitions

* `Published3.Metaplectic.pairExchange ψ i`: the exchange of the two anyons of the pair `i`.
* `Published3.Metaplectic.linkExchange ψ i j`: the exchange of two neighbouring anyons, of which one
  belongs to the pair `i` and the other to the pair `j`.
-/

namespace Published3.Metaplectic

variable {N : ℕ} {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **exchange of the two metaplectic anyons of a pair** `i`: it multiplies the state with the
charges `a` by the phase `ψ (a i ^ 2)`.

See more: cui-wang-universal-quantum-computation p.12
Convention: the source has the matrices for `N = 3` and `N = 5` and two pairs; a common phase of all generators is left out. -/
def pairExchange (ψ : AddChar (ZMod N) K) (i : ι) : Matrix (ι → ZMod N) (ι → ZMod N) K :=
  Matrix.diagonal fun a => ψ (a i ^ 2)

/-- The **exchange of two neighbouring metaplectic anyons of different pairs** `i` and `j`: a charge
`k` passes from `j` to `i` with the amplitude `ψ (-k ^ 2)`, divided by the Gauss sum of all these
amplitudes.

See more: cui-wang-universal-quantum-computation p.12
Convention: the source has the matrices for `N = 3` and `N = 5` and two pairs; a common phase of all generators is left out; for even `N` the Gauss sum can be zero, as for `N = 2`, and then the matrix is zero. -/
def linkExchange [NeZero N] (ψ : AddChar (ZMod N) K) (i j : ι) :
    Matrix (ι → ZMod N) (ι → ZMod N) K :=
  Matrix.of fun b a =>
    (∑ k, if b = a + Pi.single i k - Pi.single j k then ψ (-k ^ 2) else 0) / ∑ k, ψ (-k ^ 2)

end Published3.Metaplectic
