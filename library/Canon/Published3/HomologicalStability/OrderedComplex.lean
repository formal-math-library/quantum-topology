/-
Complexes of ordered simplices with an action of a group, and their faces.
-/
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Basic

/-!
# Complexes of ordered simplices

The proofs of homological stability let a group act on a complex whose simplices are words in a set
of vertices, the entries of a word being the vertices of the simplex in their order.  This is a
semi-simplicial set: the faces of a simplex are obtained by leaving out one entry.

## Main definitions

* `Published3.OrderedComplex G V`: a complex of ordered simplices with vertices in `V` and an action
  of the group `G`.
* `Published3.OrderedComplex.face`: the faces of a simplex.
-/

namespace Published3

/-- A **complex of ordered simplices** with vertices in the set `V`, on which the group `G` acts: a
set of finite sequences of vertices that contains, with a sequence, all sequences obtained from it
by leaving out one entry and all sequences obtained by letting an element of `G` act on every entry.
A sequence with `k` entries is a simplex of dimension `k - 1`.

See more: standard notion (Friedrich, Homological stability of automorphism groups of quadratic modules and
manifolds, arXiv:1612.04584, Section 2 (after van der Kallen, 1980), the chain condition;
Ananthakrishna, Conway, Ergen, Kosanović, Kremer, Nonino, Powell, Ray, Ruppik, Topological
manifolds, Definition 16.2)
Convention: entries may be repeated, and the empty sequence is allowed as a simplex of dimension `-1`; the simplices are given for each number `k` of entries; the action of the group is part of the notion. -/
structure OrderedComplex (G V : Type*) [Group G] [MulAction G V] where
  /-- The simplices with `k` entries. -/
  simplices (k : ℕ) : Set (Fin k → V)
  removeNth_mem {k : ℕ} {σ : Fin (k + 1) → V} (hσ : σ ∈ simplices (k + 1)) (i : Fin (k + 1)) :
    i.removeNth σ ∈ simplices k
  smul_mem {k : ℕ} {σ : Fin k → V} (hσ : σ ∈ simplices k) (g : G) : g • σ ∈ simplices k

variable {G V : Type*} [Group G] [MulAction G V]

/-- The `i`-th **face** of an ordered simplex: the `i`-th entry of the sequence is left out.

See more: standard notion (Friedman, An elementary illustrated introduction to simplicial sets,
arXiv:0809.4221, Section 2.3 (after Rourke–Sanderson, 1971); Gallier, The Classification Theorem for
Compact Surfaces, arXiv:0805.0562; Riehl, Verity, ∞-Cosmoi for Lean, Definition 1.2.2) -/
def OrderedComplex.face (X : OrderedComplex G V) {k : ℕ} (i : Fin (k + 1))
    (σ : X.simplices (k + 1)) : X.simplices k :=
  ⟨i.removeNth σ.1, X.removeNth_mem σ.2 i⟩

end Published3
