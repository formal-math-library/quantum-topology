/-
Shuffles of two sequences and their diagrams in a Khovanov–Lauda–Rouquier algebra.
-/
import Canon.KLR.Concat
import Canon.Lemmas.KLR.Spanning
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Intervals

/-!
# Shuffles and their diagrams

A shuffle of two sequences `i` and `j` has a diagram in the Khovanov–Lauda–Rouquier algebra
`R(ν + ν')`, which takes the entries of `i` to the left of those of `j` with as few crossings as
possible. The restriction of modules from `R(ν + ν')` to `R(ν) ⊗ R(ν')` is free on these diagrams.

## Main definitions

* `Published3.KLR.Shuffle i j`: the shuffles of `i` and `j`.
* `Published3.KLR.Shuffle.diagram Q s`: the diagram of a shuffle.
* `Published3.KLR.Shuffle.degree c s`: its degree.
-/

universe u v

open KLRAlgebra

namespace Published3.KLR

variable {I : Type u} {ν ν' : Multiset I}

/-- A **shuffle** of `i` and `j`: an ordering of `ν + ν'` with some of its positions marked, which
reads `i` at the marked positions and `j` at all the others.

See more: khovanov-lauda-i p.33 -/
structure Shuffle (i : Seq ν) (j : Seq ν') where
  /-- The underlying sequence. -/
  seq : Seq (ν + ν')
  /-- The marked positions. -/
  positions : Finset (Fin (Multiset.card (ν + ν')))
  /-- At the marked positions stands `i`. -/
  map_positions : (positions.sort (· ≤ ·)).map seq = List.ofFn i
  /-- At the other positions stands `j`. -/
  map_compl : (positionsᶜ.sort (· ≤ ·)).map seq = List.ofFn j

namespace Shuffle

variable {i : Seq ν} {j : Seq ν'} (s : Shuffle i j)

/-- The **diagram of a shuffle** `k` of `i` and `j`, an element of `R(ν + ν')` with `k` at the
bottom and `i j` at the top. It has no dots, and its strands cross as seldom as possible: one after
the other, from the left, the strands of `i` cross the strands of `j` on their left.

See more: khovanov-lauda-i p.32
Convention: the diagrams of shuffles are the `_{ij}b_w` of the source for the minimal representatives `w` of the cosets; products are read from the top. -/
noncomputable def diagram {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) :
    KLRAlgebra Q (ν + ν') :=
  (((s.positions.sort (· ≥ ·)).flatMap fun q =>
    List.Ico (s.positions.filter (· < q)).card q).map (tau Q (ν + ν'))).prod * idem Q s.seq

/-- The **degree** `deg(i, j, k)` of the diagram of a shuffle `k` of `i` and `j`, for the form
`c a b = a · b`: the sum of the degrees `-(a · b)` of its crossings. An entry `b` of `j` crosses
the entries `a` of `i` after it.

See more: khovanov-lauda-i p.33 -/
def degree (c : I → I → ℤ) : ℤ :=
  ∑ x ∈ s.positionsᶜ ×ˢ s.positions with x.1 < x.2, -c (s.seq x.1) (s.seq x.2)

end Shuffle

end Published3.KLR
