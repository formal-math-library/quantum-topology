import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.Coset.Defs

/-!
# The Bass–Serre trees of a free product

A free product `A ∗ B` acts on a tree whose vertices are the left cosets of the two factors and
whose edges are the elements of the group.  If `B` is infinite cyclic, then `A ∗ B` is also an HNN
extension of `A`, and as such it acts on a tree whose vertices are the left cosets of `A` only.

## Main definitions

* `Published2.BassSerreTree.Vertex A B`: the vertices of the tree of `A ∗ B`.
* `Published2.BassSerreTree.ends A B`: the ends of its edges.
* `Published2.BassSerreTree.tree A B`: the tree of the free product `A ∗ B`.
* `Published2.BassSerreTree.hnnTree A`: the tree of `A ∗ ℤ` as an HNN extension of `A`.
-/

namespace Published2.BassSerreTree

open Monoid.Coprod
open scoped Monoid.Coprod

variable (A B : Type*) [Group A] [Group B]

/-- The **vertices** of the Bass–Serre tree of the free product `A ∗ B`: the left cosets `g A` and
the left cosets `g B`.

Original citation: Serre, Trees.
See more: standard notion (Bays, Geometrische Gruppentheorie I, Theorem 6.5 (proof), A trivial). -/
abbrev Vertex : Type _ :=
  ((A ∗ B) ⧸ (inl : A →* A ∗ B).range) ⊕ ((A ∗ B) ⧸ (inr : B →* A ∗ B).range)

/-- The **ends** of the edge `g` of the Bass–Serre tree of `A ∗ B`: it starts at the vertex `g A`
and ends at the vertex `g B`.

Original citation: Serre, Trees.
See more: standard notion (Bays, Geometrische Gruppentheorie I, Theorem 6.5 (proof), A trivial). -/
def ends (g : A ∗ B) : Vertex A B × Vertex A B :=
  (.inl g, .inr g)

/-- The **Bass–Serre tree** of the free product `A ∗ B`.  Its vertices are the left cosets of `A`
and of `B`, its edges are the elements of `A ∗ B`, and the edge `g` joins `g A` to `g B`.  The
oriented edge `inl g` runs from `g A` to `g B`, and `inr g` is its reverse.

Original citation: Serre, Trees.
See more: standard notion (Bays, Geometrische Gruppentheorie I, Theorem 6.5 (proof), A trivial). -/
def tree : LinkGraph (Vertex A B) ((A ∗ B) ⊕ (A ∗ B)) where
  reverse := Sum.swap
  reverse_reverse := Sum.swap_swap
  reverse_ne e := by cases e <;> exact nofun
  target := Sum.elim (fun g => (ends A B g).2) fun g => (ends A B g).1

/-- The **Bass–Serre tree** of the free product `A ∗ ℤ`, regarded as the HNN extension of `A` with
the stable letter `t` and trivial associated subgroups.  Its vertices are the left cosets of `A`,
its edges are the elements of the group, and the edge `g` joins `g A` to `g t A`.  The oriented edge
`inl g` runs from `g A` to `g t A`, and `inr g` is its reverse.

Original citation: Serre, Trees.
See more: standard notion (Bays, Geometrische Gruppentheorie I, Definition 7.27 with Remark 7.10 (loop, trivial
edge group)).
Convention: the infinite cyclic group is `Multiplicative ℤ`, with the generator `t = ofAdd 1`. -/
def hnnTree : LinkGraph ((A ∗ Multiplicative ℤ) ⧸ (inl : A →* A ∗ Multiplicative ℤ).range)
    ((A ∗ Multiplicative ℤ) ⊕ (A ∗ Multiplicative ℤ)) where
  reverse := Sum.swap
  reverse_reverse := Sum.swap_swap
  reverse_ne e := by cases e <;> exact nofun
  target := Sum.elim (fun g => (g * inr (.ofAdd 1) : A ∗ Multiplicative ℤ)) fun g => g

end Published2.BassSerreTree
