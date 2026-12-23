import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Cell complexes given by incidence numbers

A Lefschetz complex consists of cells of each dimension and of the incidence numbers of cells of
successive dimensions. This is all that one needs to know of a cell complex to form its chains and
cochains: the boundary of a cell is the sum of the cells of the next lower dimension, each with its
incidence number as coefficient.

## Main definitions

* `Published2.LefschetzComplex R`: a Lefschetz complex with incidence numbers in `R`.
* `LefschetzComplex.boundary`: the boundary map on finite chains.
* `LefschetzComplex.coboundary`: the coboundary of a cochain.
* `LefschetzComplex.augmentation`: the sum of the coefficients of a 0-chain.
* `LefschetzComplex.IsCellular`: a group acts on the complex by automorphisms.
-/

universe u v

namespace Published2

/-- A **Lefschetz complex** over a commutative ring `R`: for each `n` a set of `n`-dimensional
cells, and for every cell `a` of dimension `n + 1` and every cell `b` of dimension `n` an incidence
number `[a : b]` in `R`. For each `a` only finitely many `[a : b]` are different from zero, and for
all cells `a` and `c` of dimensions `n + 2` and `n` the sum of `[a : b] * [b : c]` over the cells
`b` between them vanishes.

Original citation: Lefschetz, Algebraic Topology.
See more: Kubica and Mrozek, Lefschetz complexes as finite topological spaces, arXiv:1903.05934, Section
2.3; Toledano Laredo, Quasi-Coxeter algebras, Dynkin diagram cohomology and quantum Weyl groups,
arXiv:math/0506529
Convention: closure finite complexes, with any number of cells; that a cell with incidence number zero may still be a face is not recorded. -/
structure LefschetzComplex (R : Type u) [CommRing R] where
  /-- The cells of dimension `n`. -/
  Cell : ℕ → Type v
  /-- The incidence numbers of a cell of dimension `n + 1` with all cells of dimension `n`. -/
  incidence (n : ℕ) : Cell (n + 1) → Cell n →₀ R
  /-- The boundary of a boundary vanishes. -/
  sum_incidence (n : ℕ) (a : Cell (n + 2)) (c : Cell n) :
    ((incidence (n + 1) a).sum fun b r => r * incidence n b c) = 0

namespace LefschetzComplex

variable {R : Type u} [CommRing R] (K : LefschetzComplex.{u, v} R)

/-- The **boundary map** from the `(n + 1)`-chains of a Lefschetz complex, the finite linear
combinations of its cells of dimension `n + 1`, to the `n`-chains. The boundary of a cell `a` is the
sum of the cells `b` of dimension `n`, with the incidence numbers `[a : b]` as coefficients.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.16.
See more: Kubica, Mrozek, Lefschetz complexes as finite topological spaces, arXiv:1903.05934, §2.3;
Druţu, Kapovich, Geometric Group Theory; Mukherjee, Pramanik, Rakshit, An effective Mayer-Vietoris
theorem for discrete Morse homology, arXiv:2603.13143 -/
noncomputable def boundary (n : ℕ) : (K.Cell (n + 1) →₀ R) →ₗ[R] (K.Cell n →₀ R) :=
  Finsupp.linearCombination R (K.incidence n)

/-- The **coboundary** of an `n`-cochain with values in an `R`-module, that is, of a function `f` on
the cells of dimension `n`. Its value at a cell `a` of dimension `n + 1` is the value of `f` at the
boundary of `a`, the sum of `[a : b] • f b` over the cells `b` of dimension `n`.

See more: standard textbooks -/
def coboundary {A : Type*} [AddCommGroup A] [Module R A] (n : ℕ) (f : K.Cell n → A)
    (a : K.Cell (n + 1)) : A :=
  (K.incidence n a).sum fun b r => r • f b

/-- The **augmentation** of a Lefschetz complex: it takes a 0-chain, a finite linear combination of
cells of dimension zero, to the sum of its coefficients.

See more: standard textbooks -/
noncomputable def augmentation : (K.Cell 0 →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun _ => 1

/-- A group that permutes the cells of each dimension **acts by automorphisms** of the Lefschetz
complex when `[g a : g b] = [a : b]` for each of its elements `g`.

See more: K. S. Brown, Cohomology of Groups, section I.4
Convention: the cells are oriented and the group respects their orientations, as can be arranged for a free action. -/
def IsCellular (G : Type*) [Group G] [∀ n, MulAction G (K.Cell n)] : Prop :=
  ∀ (n : ℕ) (g : G) (a : K.Cell (n + 1)) (b : K.Cell n),
    K.incidence n (g • a) (g • b) = K.incidence n a b

end LefschetzComplex

end Published2
