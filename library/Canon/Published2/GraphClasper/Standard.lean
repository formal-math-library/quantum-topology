/-
The flat graph claspers with one edge, and with one node and three edges.
-/
import Canon.Lemmas.Links2.Clasper.StandardAtlas

/-!
# Two flat graph claspers

A drawing in the plane stands for a graph clasper whose surface lies flat in the plane of the
drawing.  The two simplest drawings are one edge with its two ends, and one node with three edges
that lead to their outer ends.  Their graph claspers lie in the plane of height `0` of the space
`ℝ × ℂ`, whose points are a height and a point of the plane.  At the ends of the edges sit leaves or
disk-leaves.  With leaves alone the first is a basic clasper (`Clasper.GraphClasper.IsBasic`) and
the second a Y-graph (`Clasper.GraphClasper.IsYGraph`).

## Main definitions

* `Published2.GraphClasper.chord e γ hl hd`: the flat graph clasper with one edge.
* `Published2.GraphClasper.star e γ hl hd hn`: the flat graph clasper with one node and three edges.
-/

open Clasper

namespace Published2.GraphClasper

variable {l d : ℕ}

/-- The graph clasper that is drawn as **one edge**: it lies flat in the plane of height `0` of
`ℝ × ℂ` and consists of the standard band with a leaf or a disk-leaf at each of its two ends.  With
two leaves it is the standard picture of a basic clasper.

The bijection `e` numbers the leaves and the disk-leaves: it says at which end each of them sits.
The set `γ`, in the source a link, avoids the leaves and their neighbourhood, but it may run through
their holes; it crosses the disk-leaves in vertical lines.

See more: habiro-claspers p.10 ; habiro-claspers p.12 ; habiro-claspers p.7
Convention: the clasper of a drawing, with blackboard framing, not any clasper with one edge; a basic clasper has two leaves; here disk-leaves may take their places. -/
noncomputable def chord (e : Fin l ⊕ Fin d ≃ Bool) (γ : Set (ℝ × ℂ))
    (hl : ∀ i, ∀ p ∈ leafDomain, bandEnd (e (.inl i)) p ∉ γ)
    (hd : ∀ i, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, bandEnd (e (.inr i)) p ∈ γ ↔ p.2 ∈ F) :
    Clasper.GraphClasper stdOr γ where
  numLeaves := l
  numDiskLeaves := d
  numNodes := 0
  numEdges := 1
  leaf i := bandEnd (e (.inl i)) '' stdAnnulus
  diskLeaf i := bandEnd (e (.inr i)) '' stdDisc
  node v := v.elim0
  edge _ := stdBand
  exists_atlas' := ⟨_, _, _, isAtlas_chord e hl hd⟩

/-- The graph clasper that is drawn as a **Y**: it lies flat in the plane of height `0` of `ℝ × ℂ`
and consists of one node, the standard disc, from which three edges lead in the directions `1`,
`e^{2πi/3}` and `e^{4πi/3}` to three leaves or disk-leaves.  With three leaves it is the standard
picture of a Y-graph.

The bijection `e` numbers the leaves and the disk-leaves: it says at the end of which edge each of
them sits. The set `γ`, in the source a link, avoids the node and the leaves and their
neighbourhoods, but it may run through the holes of the leaves; it crosses the disk-leaves in
vertical lines.

See more: chm-functorial-lmo-invariant p.39 ; habiro-claspers p.10 ; habiro-claspers p.12
Convention: the clasper of a drawing, with blackboard framing, not any clasper of this shape; a Y-graph has three leaves; here disk-leaves may take their places. -/
noncomputable def star (e : Fin l ⊕ Fin d ≃ Fin 3) (γ : Set (ℝ × ℂ))
    (hl : ∀ i, ∀ p ∈ leafDomain, outerEnd (e (.inl i)) p ∉ γ)
    (hd : ∀ i, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, outerEnd (e (.inr i)) p ∈ γ ↔ p.2 ∈ F)
    (hn : ∀ p ∈ nodeDomain, p ∉ γ) : Clasper.GraphClasper stdOr γ where
  numLeaves := l
  numDiskLeaves := d
  numNodes := 1
  numEdges := 3
  leaf i := outerEnd (e (.inl i)) '' stdAnnulus
  diskLeaf i := outerEnd (e (.inr i)) '' stdDisc
  node _ := stdDisc
  edge k := slotRot k '' stdBand
  exists_atlas' := ⟨_, _, _, isAtlas_star e hl hd hn⟩

end Published2.GraphClasper
