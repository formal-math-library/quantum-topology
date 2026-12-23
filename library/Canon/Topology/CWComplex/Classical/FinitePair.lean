import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# Finite CW pairs

A finite CW pair `(K, L)` consists of a CW complex `K` with finitely many cells and a
subcomplex `L` of `K`. Mathlib has the two ingredients, the class `Topology.RelCWComplex.Finite`
and the structure `Topology.RelCWComplex.Subcomplex`; here they are put together as a property of
a pair of subsets of a space.

## Main definition

* `Topology.CWComplex.IsFinitePair K L`: the pair `(K, L)` is a finite CW pair.
-/

namespace Topology.CWComplex

open RelCWComplex

variable {X : Type*} [TopologicalSpace X]

/-- The pair `(K, L)` is a finite CW pair: the CW complex `K` is finite, that is, it has only
finitely many cells, and `L` is a subcomplex of `K`, the underlying set of one of Mathlib's
subcomplexes of `K`. The ambient space is Hausdorff, as in the definition of a CW complex: then
the closed subsets of `K` are the closed subsets of `X` contained in `K`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.340.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §36.3 Definition (d); §38.4 Definition before
Theorem 38.14; Miller, Lectures on Algebraic Topology, Definition 15.1; Brooke-Taylor, Products of
CW complexes, arXiv:1710.05296
Convention: a CW complex is a subset `K` of an ambient space `X` with Mathlib's structure
`Topology.CWComplex K`, and `L` is a subset of `X`. -/
@[nolint unusedArguments]
def IsFinitePair [T2Space X] (K : Set X) [CWComplex K] (L : Set X) : Prop :=
  RelCWComplex.Finite K ∧ ∃ E : Subcomplex K, (E : Set X) = L

end Topology.CWComplex
