import Canon.Published3.PolyhedralGluing.Weight

/-!
# Checkerboard colourings of the surfaces of polyhedra

The boundary curves of disjoint discs in a polyhedron cut its surface into regions.  A checkerboard
colouring paints the regions in two colours, which change across the curves.

## Main definitions

* `Published3.PolyhedralGluing.DiscSystem.Region`: the regions between the boundary curves.
* `Published3.PolyhedralGluing.DiscSystem.IsCheckerboardColouring`: the colour changes exactly at
  the boundary curves of given discs.
-/

namespace Published3.PolyhedralGluing.DiscSystem

variable {D : Type*} [Finite D] {G : PolyhedralGluing D} (A : G.DiscSystem)

/-- The arcs of the curves cut a face into parts, and the crossings cut its sides into pieces.  The
piece that starts at the place `x` is followed on the boundary of its part by the piece that starts
at `nextPiece x`.  If the first piece ends at a crossing, the boundary goes on along the arc to the
other end of the arc; otherwise it goes on round the vertex. -/
def nextPiece (x : Place A.count) : Place A.count :=
  if h : x.2.1 < A.count x.1 then (A.arc ⟨x.1, x.2.1, h⟩).place else ⟨G.next x.1, 0⟩

/-- The place at which the same piece starts as a part of a side of the other face. -/
def flipPiece (x : Place A.count) : Place A.count :=
  ⟨G.flip x.1, x.2.rev.cast (congrArg (· + 1) (A.count_flip x.1).symm)⟩

/-- The **regions** into which the boundary curves of the discs cut the surfaces of the
polyhedra.  A region is made up of parts of faces that meet along pieces of edges, so it is a class
of such pieces.

See more: standard notion (W. B. R. Lickorish, An Introduction to Knot Theory, 1997) -/
def Region : Type _ :=
  Quot fun x y : Place A.count => y = A.nextPiece x ∨ y = A.flipPiece x

/-- The region at the piece of a side that starts at the place `x`, on the left of this side and on
its right. -/
def region (x : Place A.count) : A.Region :=
  Quot.mk _ x

/-- The colouring `c` of the regions is a **checkerboard colouring** for the boundary curves of the
discs in `X`: two regions that meet along the boundary curve of a disc have different colours
exactly when this disc is in `X`.

The regions before and after a crossing, on the way along a side, meet along the curve that crosses
the side there.

See more: standard notion (Purcell, Hyperbolic Knot Theory, arXiv:2002.12652, Exercise 1.5; Moffatt, Unsigned
state models for the Jones polynomial, arXiv:0710.4152; Boden–Chrisman–Karimi, The Gordon-Litherland
pairing for links in thickened surfaces, arXiv:2107.00426) -/
def IsCheckerboardColouring (X : Set A.Disc) (c : A.Region → Bool) : Prop :=
  ∀ p : Crossing A.count, c (A.region ⟨p.1, p.2.castSucc⟩) ≠ c (A.region p.place) ↔ A.disc p ∈ X

end Published3.PolyhedralGluing.DiscSystem
