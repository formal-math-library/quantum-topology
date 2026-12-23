/-
The second Reidemeister move on link diagrams on a surface.
-/
import Canon.Diagram.PlaneMoves
import Canon.Virtual.StableEquivalence

/-!
# The second Reidemeister move on a surface

The projection of a link in a thickened surface `S × [0, 1]` is a link diagram on `S`, if it is
regular.  The second Reidemeister move pushes a finger of one strand of the diagram over or under
another strand, inside a disc of the surface.  The finger crosses the other strand twice.

## Main definitions

* `Published3.SurfaceLink.AddsBigon`: the diagram of a link arises from that of another link by a
  second move that adds two crossings.
-/

namespace Published3.SurfaceLink

open Set Diagram.PlaneDiagram
open scoped Manifold

/-- The `i`-th component of the link `P` passes over another strand at the parameter `s`: over the
same point of the surface there is a point of the link at a lower height. -/
def IsOver (P : Virtual.SurfaceLink) (i : Fin P.n) (s : ℝ) : Prop :=
  ∃ j t, P.proj j t = P.proj i s ∧ P.height j t < P.height i s

/-- The part of the diagram of the link `P` in the disc `D` consists of two arcs that do not cross
themselves, the arc of the `i`-th component with parameters in `[a, b]` and the arc of the `j`-th
component with parameters in `[c, d]`.  Only the ends of the arcs lie on the boundary of `D`. -/
def MeetsInTwoArcs (P : Virtual.SurfaceLink) (D : Set P.S) (i j : Fin P.n) (a b c d : ℝ) : Prop :=
  (∀ k u, P.proj k u ∈ D ↔ OnArc i a b k u ∨ OnArc j c d k u) ∧
    (∀ k u, P.proj k u ∈ interior D ↔ InArc i a b k u ∨ InArc j c d k u) ∧
    InjOn (P.proj i) (Icc a b) ∧ InjOn (P.proj j) (Icc c d)

/-- The points of the surface at which the two arcs of the diagram of `P` meet. -/
def arcCrossings (P : Virtual.SurfaceLink) (i j : Fin P.n) (a b c d : ℝ) : Set P.S :=
  P.proj i '' Icc a b ∩ P.proj j '' Icc c d

/-- The diagram of the link `Q` on a surface arises from that of the link `P` on the same surface by
a **second Reidemeister move that adds two crossings**.  There is a closed disc outside of which the
diagrams agree, as directed curves and in the choice of the upper branches, and in which each of
them consists of the same two arcs, none of which crosses itself.  The arcs of `P` do not meet; in
`Q` one of them has been pushed across the other, so that they cross at exactly two points, and the
same arc passes over at both.

See more: carter-kamada-saito-stable-equivalence p.2
Convention: the diagrams are projections of links, so their strands are numbered and directed; the surface is closed and each of its components carries a strand, as for every link in a thickened surface here; a diagram on a surface with boundary is read on a closed surface into which it embeds. -/
def AddsBigon (P Q : Virtual.SurfaceLink) : Prop :=
  ∃ (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, ((L i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x)
    (D : Set P.S) (i j : Fin P.n) (a b c d : ℝ),
    Q = P.withLink L h₁ h₂ ∧ P.IsRegular ∧ Q.IsRegular ∧ Virtual.IsSmoothDisc P.model D ∧
      MeetsInTwoArcs P D i j a b c d ∧ MeetsInTwoArcs (P.withLink L h₁ h₂) D i j a b c d ∧
      (∀ k u, P.proj k u ∉ interior D →
        (L k u).1 = P.proj k u ∧ (IsOver (P.withLink L h₁ h₂) k u ↔ IsOver P k u)) ∧
      arcCrossings P i j a b c d = ∅ ∧
      (arcCrossings (P.withLink L h₁ h₂) i j a b c d).ncard = 2 ∧
      ∀ s ∈ Icc a b, (L i s).1 ∈ arcCrossings (P.withLink L h₁ h₂) i j a b c d →
        IsOver (P.withLink L h₁ h₂) i s

end Published3.SurfaceLink
