/-
The virtual link of a Gauss diagram, the Gauss diagram of the virtual Hopf link, and the
reflection of a Gauss diagram.
-/
import Canon.Virtual.VirtualLink

/-!
# Virtual links given by Gauss diagrams

A Gauss diagram represents a virtual link, the class of all Gauss diagrams that are joined to it by
renumberings and Reidemeister moves.  The smallest example that is no classical link is the virtual
Hopf link, whose diagram has two components and a single crossing.  Reflecting a link diagram in a
line of the plane changes the signs of all arrows of its Gauss diagram and nothing else.

## Main definitions

* `Published2.VirtualLink.ofGaussDiagram G`: the virtual link that the Gauss diagram `G`
  represents.
* `Published2.VirtualLink.virtualHopfDiagram s`: the Gauss diagram of the virtual Hopf link whose
  crossing has the sign `s`.
* `Published2.VirtualLink.reflect G`: the reflection of `G`, with the signs of all arrows changed.
-/

namespace Published2.VirtualLink

variable {n : ℕ}

/-- The **virtual link represented by a Gauss diagram** `G`: its Gauss diagrams are the ones that a
finite chain of renumberings and Reidemeister moves joins to `G`.

See more: cdm-vassiliev-book p.35
Convention: a Gauss diagram on `n` circles represents a virtual link with `n` components; the source has `n = 1`. -/
def ofGaussDiagram (G : GaussDiagramB n) : Virtual.VirtualLink n where
  diagrams := {G' | G.VirtualEquiv G'}
  nonempty := ⟨G, Relation.EqvGen.refl G⟩
  mem_iff _ hG _ := ⟨fun h => (hG.symm _ _).trans _ _ _ h, fun h => hG.trans _ _ _ h⟩

/-- The **Gauss diagram of the virtual Hopf link**, also called pseudo-Hopf link: two circles and a
single arrow, from the first circle to the second, with the sign `s`.  The virtual Hopf link has a
diagram with one classical crossing, at which the first component passes over the second.

See more: carter-kamada-saito-stable-equivalence p.7
See more: boden-karimi-classical-results-alternating p.5
Convention: the link is positive for `s = 1` and negative for `s = -1`; the upper component is the first one. -/
def virtualHopfDiagram (s : ℤˣ) : GaussDiagramB 2 where
  arrows := 1
  circle := ![(↑[GaussDiagramB.tail (0 : Fin 1)] : Cycle (Fin 1 × Bool)),
    ↑[GaussDiagramB.head (0 : Fin 1)]]
  nodup := by decide
  mem_iff := by decide
  sign _ := s

/-- The **reflection** of a Gauss diagram `G`: the signs of all arrows are changed, and the arrows
keep their places and their directions.  If `G` is the Gauss diagram of a link diagram in the plane,
this is the Gauss diagram of its mirror image in a line of the plane.

See more: standard textbooks -/
def reflect (G : GaussDiagramB n) : GaussDiagramB n where
  arrows := G.arrows
  circle := G.circle
  nodup := G.nodup
  mem_iff := G.mem_iff
  sign a := -G.sign a

end Published2.VirtualLink
