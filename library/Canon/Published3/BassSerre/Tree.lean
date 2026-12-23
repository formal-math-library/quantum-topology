/-
The Bass–Serre tree of a graph of groups.
-/
import Canon.Published3.BassSerre.FundamentalGroup
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The Bass–Serre tree

The fundamental group of a graph of groups acts on a graph, the Bass–Serre tree.  Its vertices are
the left cosets of the groups of the vertices, and its edges are the left cosets of the groups of
the edges.

## Main definitions

* `Published3.BassSerre.TreeVertex T`: the vertices of the Bass–Serre tree.
* `Published3.BassSerre.tree T`: the Bass–Serre tree.
-/

universe u

namespace Published3.BassSerre

variable {Γ : BassSerre.GraphOfGroups.{u}} (T : Set Γ.E)

/-- The **vertices of the Bass–Serre tree** of a graph of groups relative to a maximal tree `T`: for
every vertex `v` the left cosets, in the fundamental group, of the image of the group of `v`.  The
fundamental group acts on them by multiplication from the left.

Original citation: Serre, Trees.
See more: standard notion (Bays, Geometrische Gruppentheorie I, Definition 7.27, Theorem 7.32, Remark 7.48;
Druţu and Kapovich, Geometric Group Theory). -/
abbrev TreeVertex : Type u :=
  Σ v, FundamentalGroup Γ T ⧸ (ofVertex T v).range

/-- The **Bass–Serre tree** of a graph of groups relative to a maximal tree `T`.  It has an edge for
each coset `g G_e` of the group of an edge `e`, from the coset of `g` for the tail of `e` to the
coset of `g t_e` for the head of `e`.

Original citation: Serre, Trees.
See more: standard notion (Bays, Geometrische Gruppentheorie I, Definition 7.27; Druţu and Kapovich, Geometric
Group Theory).
Convention: a simple graph; if `T` is a maximal tree, the usual graph has no loops and no two edges with the same ends. -/
def tree : SimpleGraph (TreeVertex T) :=
  .fromRel fun x y => ∃ (e : Γ.E) (g : FundamentalGroup Γ T),
    x = ⟨Γ.tail e, g⟩ ∧ y = ⟨Γ.head e, (g * stableLetter T (e, true) : FundamentalGroup Γ T)⟩

end Published3.BassSerre
