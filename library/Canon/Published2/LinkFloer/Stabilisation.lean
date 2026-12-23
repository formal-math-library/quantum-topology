/-
Stabilisations of link diagrams near a basepoint.
-/
import Canon.Lemmas.Links2.LinkFloer.SplitComponents

/-!
# Stabilisations of a link diagram near a basepoint

A Heegaard diagram of a link can be given one more basepoint of each kind without changing the link.
In a small disc about a basepoint `z i` one draws a lower and an upper circle which meet in two
points. A new basepoint `w` is placed inside both circles, and the basepoint `z i` is replaced by
two basepoints, one inside the lower circle only and one inside the upper circle only.

## Main definitions

* `Published2.LinkFloer.SplitsBasepoint`: such a pair of circles with its basepoints.
* `Published2.LinkFloer.SplitsBasepoint.diagram`: the stabilised diagram.
* `Published2.LinkFloer.IsBasepointStabilisation`: a diagram is found from another in this way.
-/

open Set Matrix FloerAnalysis Published2.FreeStabilisation

namespace Published2.LinkFloer

/-- The new pair `P` of circles with its basepoint `w` **splits the basepoint** `z i` of the link
diagram `D` into the points `x` and `y`. The two circles meet in exactly two points, and they lie
with `w`, `x`, `y` and `z i` in a closed disc of the surface which meets no other circle and
contains no other basepoint. The new lower circle encloses `w` and `x`, but not `y`, and the new
upper circle encloses `w` and `y`, but not `x`: a point is enclosed if it lies in the component of
`w` in the complement of the lower circles, or of the upper circles.

See more: manolescu-ozsvath-sarkar-combinatorial p.9 ; zemke-link-cobordisms-functoriality p.20
Convention: both new circles are small, as in the first source; the second one lets the new lower circle run anywhere in its component. -/
def SplitsBasepoint (D : LinkDiagram) (i : Fin D.k) (P : NewPair D.toPointedDiagram)
    (x y : D.Surface) : Prop :=
  (range P.lower ∩ range P.upper).ncard = 2 ∧
    (∃ φ : Metric.closedBall (0 : ℂ) 1 → D.Surface, Topology.IsEmbedding φ ∧
      {P.w, x, y, D.z i} ∪ range P.lower ∪ range P.upper ⊆ range φ ∧
      Disjoint (range φ) ((⋃ l, range (D.lower l)) ∪ (⋃ l, range (D.upper l)) ∪ range D.w ∪
        D.z '' {i}ᶜ)) ∧
    x ∈ connectedComponentIn (⋃ l, range (P.diagram.lower l))ᶜ P.w \
      (range P.upper ∪ connectedComponentIn (⋃ l, range (P.diagram.upper l))ᶜ P.w) ∧
    y ∈ connectedComponentIn (⋃ l, range (P.diagram.upper l))ᶜ P.w \
      (range P.lower ∪ connectedComponentIn (⋃ l, range (P.diagram.lower l))ᶜ P.w)

namespace SplitsBasepoint

variable {D : LinkDiagram} {i : Fin D.k} {P : NewPair D.toPointedDiagram} {x y : D.Surface}

/-- The **stabilised link diagram**: the circles and the basepoint `w` of a new pair that splits the
basepoint `z i` are added to the diagram `D`, and `z i` is replaced by the two points into which it
is split.

See more: manolescu-ozsvath-sarkar-combinatorial p.9 ; zemke-link-cobordisms-functoriality p.20
Convention: the new circles and the basepoints `w` and `x` come first, and `y` takes the place of `z i`. -/
def diagram (h : SplitsBasepoint D i P x y) : LinkDiagram where
  toPointedDiagram := P.diagram
  z := vecCons x (Function.update D.z i y)
  basepoint_injective := (Links.split_basepoint h.2.1 h.2.2.1 h.2.2.2).1
  lower_component_z := (Links.split_basepoint h.2.1 h.2.2.1 h.2.2.2).2.1
  upper_component_z := (Links.split_basepoint h.2.1 h.2.2.1 h.2.2.2).2.2

end SplitsBasepoint

/-- The link diagram `D'` is a **stabilisation of `D` near a basepoint** of the second kind: up to a
diffeomorphism it is `D` with the circles and basepoints of a new pair that splits a basepoint.

See more: manolescu-ozsvath-sarkar-combinatorial p.9 ; zemke-link-cobordisms-functoriality p.20 -/
def IsBasepointStabilisation (D D' : LinkDiagram) : Prop :=
  ∃ (i : Fin D.k) (P : NewPair D.toPointedDiagram) (x y : D.Surface)
    (h : SplitsBasepoint D i P x y), PointedDiagram.AreDiffeomorphic
      h.diagram.toPointedDiagram (range h.diagram.z) D'.toPointedDiagram (range D'.z)

end Published2.LinkFloer
