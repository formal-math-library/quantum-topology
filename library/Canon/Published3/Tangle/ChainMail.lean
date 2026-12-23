import Canon.Published3.Tangle.Encircling
import Canon.Published3.Tangle.NestedArcs
import Canon.Published3.Tangle.TetrahedralTangle
import Canon.QuantumTeichmuller.OrderedTriangulation

/-!
# The chain mail of a triangulation

The chain-mail link of a closed oriented triangulated three-manifold has a circle for every edge and
a circle for every face.  It lies in the handlebody whose balls are the tetrahedra and whose handles
are the faces.  The circle of an edge runs through the tetrahedra and faces around the edge, and the
circle of a face goes round the three strands that pass through the face.  An embedding of the
handlebody in the three-sphere makes it a framed link there.

In a sliced diagram every tetrahedron gives a tetrahedral tangle, whose triples of ends belong to
its sides.  The triples are carried past one another until those of glued sides stand next to each
other, and there they are encircled and joined.

## Main definitions

* `Published3.IsChainMail`: a sliced diagram is a chain mail of a triangulation.
-/

universe u v

namespace Published3

open Diagram.Layered SlicedTangle QuantumTeichmuller

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

namespace ChainMail

variable (X : OrderedTriangulation) (e : X.Edge → I) (d : X.Face → I)

/-- The colour of the edge of the tetrahedron `t` between its vertices `a` and `b`. -/
def edgeColour (t : X.Tet) (a b : Fin 4) (h : a ≠ b) : I :=
  e (X.edge t ⟨{a, b}, Finset.card_pair h⟩)

/-- The ends at a side of a tetrahedron, one for each edge of the side.  At a positive side with the
vertices `a < b < c` the strands of `bc` and `ab` run upwards and that of `ac` runs downwards, and
at a negative side the row of ends is the dual one. -/
def sideEnds (s : X.Tet × Fin 4) : List (TangleEnd I) :=
  let c (j k : Fin 3) (h : j ≠ k) : I :=
    edgeColour X e s.1 (s.2.succAbove j) (s.2.succAbove k) (Fin.succAbove_right_injective.ne h)
  let l := [(c 1 2 (by decide), true), (c 0 1 (by decide), true), (c 0 2 (by decide), false)]
  if X.sideSign s = 1 then l else dualEnds l

/-- The sides of a tetrahedron in the order in which its tetrahedral tangle has their ends. -/
def sides (t : X.Tet) : List (X.Tet × Fin 4) :=
  if X.sign t = 1 then [(t, 2), (t, 1), (t, 3), (t, 0)] else [(t, 2), (t, 0), (t, 3), (t, 1)]

/-- The tetrahedral tangle of a tetrahedron, with an arc for every edge. -/
def tetrahedronWord (t : X.Tet) : List (SimpleTangle I K) :=
  let c := edgeColour X e t
  if X.sign t = 1 then
    tetrahedralWord (c 1 3 (by decide), true) (c 0 1 (by decide), true) (c 0 3 (by decide), false)
      (c 0 2 (by decide), false) (c 2 3 (by decide), false) (c 1 2 (by decide), false)
  else
    tetrahedralWord (c 0 3 (by decide), true) (c 0 1 (by decide), false) (c 1 3 (by decide), false)
      (c 1 2 (by decide), false) (c 2 3 (by decide), false) (c 0 2 (by decide), false)

/-- The tetrahedral tangles of a list of tetrahedra, side by side. -/
def tetrahedraWord : List X.Tet → List (SimpleTangle I K)
  | [] => []
  | t :: ts => tetrahedronWord X e t ++
      (tetrahedraWord ts).map (Layer.whisker ((sides X t).flatMap (sideEnds X e)) [])

/-- The two triples of ends of a face, which is given by its positive side `s`, are joined by nested
arcs, and a circle goes round these arcs. -/
def faceWord (s : X.Tet × Fin 4) : List (SimpleTangle I K) :=
  (encirclingWord true (sideEnds X e s) (d (X.face s.1 s.2))).map
    (Layer.whisker [] (sideEnds X e (X.partner s))) ++ capsWord (sideEnds X e (X.partner s))

/-- The arcs and circles of a list of faces, side by side. -/
def facesWord : List (X.Tet × Fin 4) → List (SimpleTangle I K)
  | [] => []
  | s :: ss => (faceWord X e d s).map (Layer.whisker []
      (ss.flatMap fun s => sideEnds X e s ++ sideEnds X e (X.partner s))) ++ facesWord ss

/-- One step in the construction of a diagram `P.2` whose upper ends come in the bundles `P.1`: two
neighbouring bundles are carried past each other. -/
def BundleStep {β : Type*} (ends : β → List (TangleEnd I))
    (P Q : List β × List (SimpleTangle I K)) : Prop :=
  ∃ (L R : List β) (x y : β) (over : Bool), P.1 = L ++ x :: y :: R ∧ Q = (L ++ y :: x :: R,
    P.2 ++ (crossingWord over (ends x) (ends y)).map
      (Layer.whisker (L.flatMap ends) (R.flatMap ends)))

end ChainMail

open ChainMail in
/-- The sliced diagram `D` is a **chain mail** of the closed oriented triangulation `X`, in which
the circle of an edge `a` has the colour `e a` and the circle of a face `f` has the colour `d f`.
From the bottom to the top it consists of the tetrahedral tangles of all tetrahedra, side by side,
of crossings by which the triples of ends of the sides are carried past one another, and of the arcs
that join the two triples of every face, with a circle round them.

See more: detcherry-kalfagianni-yang-tv-volume p.12
Convention: for the handles dual to a closed triangulation, where the source also has an ideal one; the embedding of the handlebody in the three-sphere is any one with the tetrahedra in a row, joined by untwisted handles. -/
def IsChainMail (X : OrderedTriangulation) (e : X.Edge → I) (d : X.Face → I)
    (D : SlicedTangle bot top [] []) : Prop :=
  ∃ (ts : List X.Tet) (ss : List (X.Tet × Fin 4)) (w : List (SimpleTangle I K)),
    ts.Nodup ∧ (∀ t, t ∈ ts) ∧ ss.Nodup ∧ (∀ s, s ∈ ss ↔ X.sideSign s = 1) ∧
      Relation.ReflTransGen (BundleStep (sideEnds X e))
        (ts.flatMap (sides X), tetrahedraWord X e ts)
        (ss.flatMap fun s => [s, X.partner s], w) ∧
      D.1 = w ++ facesWord X e d ss

end Published3
