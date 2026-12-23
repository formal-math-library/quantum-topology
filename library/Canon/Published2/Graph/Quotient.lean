import Canon.Published2.Graph.Action
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# The quotient of a graph by a group

## Main definitions

* `Published2.Graph.quotient h`: the quotient graph `G \ Γ` of a graph on which the group `G` acts
  without inversions.
-/

namespace Published2.Graph

open MulAction

variable {V L G : Type*} [Group G] [MulAction G V] [MulAction G L] {Γ : LinkGraph V L}

/-- The **quotient graph** `G \ Γ` of a graph `Γ` on which the group `G` acts without inversions.
Its vertices and its oriented edges are the orbits of those of `Γ`; the orbit of an edge ends at the
orbit of the end of the edge, and its reverse is the orbit of the reverse.

Original citation: Serre, Trees.
See more: standard notion (Bays, Geometrische Gruppentheorie I (lecture notes, 2022-23), Definition 2.8;
Diekert and Weiß, Context-Free Groups and Bass-Serre Theory, arXiv:1307.8297; Everitt, Galois
theory, graphs and free groups, arXiv:math/0606326) -/
def quotient (h : ActsWithoutInversions G Γ) :
    LinkGraph (orbitRel.Quotient G V) (orbitRel.Quotient G L) where
  reverse := Quotient.map' Γ.reverse fun _ e ⟨g, hg⟩ => ⟨g, by rw [← hg]; exact (h.reverse_smul g e).symm⟩
  reverse_reverse := by
    rintro ⟨e⟩
    exact congrArg _ (Γ.reverse_reverse e)
  reverse_ne := by
    rintro ⟨e⟩ he
    obtain ⟨g, hg⟩ := Quotient.exact he
    exact h.smul_ne_reverse g e hg
  target := Quotient.map' Γ.target fun _ e ⟨g, hg⟩ => ⟨g, by rw [← hg]; exact (h.target_smul g e).symm⟩

end Published2.Graph
