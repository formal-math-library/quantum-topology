import Canon.Jacobi.Connected
import Mathlib.GroupTheory.Perm.Sign

/-!
# Renaming the legs of diagrams, and antisymmetric diagrams

The legs of a uni-trivalent graph have names.  A bijection of the names carries the diagrams
modulo AS and IHX with one set of names to those with another one; the permutations of the names
thereby act on the diagrams.  An element is antisymmetric when each permutation of its legs
multiplies it by the sign of the permutation.

## Main definitions

* `Published2.JacobiDiagram.renameLegs R e`: the legs are renamed along the bijection `e`.
* `Published2.JacobiDiagram.IsAntisymmetric x`: the element `x` is antisymmetric in its legs.
-/

noncomputable section

namespace Published2.JacobiDiagram

open Jacobi

/-- The **renaming of the legs** along a bijection `e` of their names, as a linear map of the spaces
of diagrams modulo AS and IHX: the class of a graph goes to the class of the same graph in which
the leg `l` has the name `e l`.  For a permutation of the names this is the action of the symmetric
group, which permutes the legs.

See more: cdm-vassiliev-book p.223
Convention: over any commutative ring, and for all graphs, connected or not; the names of the legs form any set in place of the numbers from one to the number of legs. -/
def renameLegs (R : Type*) [CommRing R] {L M : Type*} [DecidableEq L] [DecidableEq M] (e : L ≃ M) :
    Space R L →ₗ[R] Space R M :=
  Space.relabelLegs R e

/-- An element `x` of the space of diagrams with legs `L` is **antisymmetric** with respect to
permutations of the legs when every permutation of `L` multiplies it by the sign of the
permutation.  The elements of Vogel's algebra `Λ` are the antisymmetric ones among the
combinations of connected diagrams with three legs.

See more: cdm-vassiliev-book p.223
See more: standard textbooks
Convention: for any finite number of legs and over any commutative ring. -/
def IsAntisymmetric {R : Type*} [CommRing R] {L : Type*} [DecidableEq L] [Fintype L]
    (x : Space R L) : Prop :=
  ∀ σ : Equiv.Perm L, renameLegs R σ x = Equiv.Perm.sign σ • x

end Published2.JacobiDiagram
