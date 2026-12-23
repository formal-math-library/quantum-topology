import Canon.Published3.PolyhedralGluing.Basic

/-!
# Regions between parallel discs

A surface that meets every polyhedron of a gluing in discs cuts the polyhedra into regions. A region
between two parallel discs is a product of a disc with an interval.

The regions are described by the gaps that the surface leaves on the edges. The gap `x` on a side is
the part between the place `x` and the next place.

## Main definitions

* `Published3.PolyhedralGluing.Surface.IsParallel`: the gap lies at a region between parallel discs.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D]

/-- The gap `x` seen from the side `f d`, when `f` reverses the sides. -/
def reverseGap {count : D → ℕ} (f : D → D) (hf : ∀ d, count (f d) = count d) (x : Place count) :
    Place count :=
  ⟨f x.1, x.2.rev.cast (congrArg (· + 1) (hf x.1).symm)⟩

namespace Surface

variable {G : PolyhedralGluing D} (S : G.Surface)

/-- The gaps `x` and `y` are the two ends of a strip in a face: a part of the face between two arcs
of the surface that are neighbours on both sides. -/
def IsStrip (x y : Place S.count) : Prop :=
  ∃ p q : Crossing S.count, S.arc p ≠ q ∧ x = p.place ∧ G.nextPlace S.count x = q.place ∧
    y = (S.arc q).place ∧ G.nextPlace S.count y = (S.arc p).place

/-- From the gap `x` one comes to the gap `y` of the same region of a polyhedron, by going over to
the other face at the edge or through a strip. -/
def IsStep (x y : Place S.count) : Prop :=
  y = reverseGap G.flip S.count_flip x ∨ S.IsStrip x y

/-- The gap `x` lies at a region between two **parallel discs** of the surface in a polyhedron. The
part of the boundary of the polyhedron between the two discs is an annulus that consists of strips.

See more: lackenby-algorithms-3-manifold-theory p.33
See more: standard notion (W. Haken, Theorie der Normalflächen, 1961) -/
def IsParallel (x : Place S.count) : Prop :=
  ∀ y, Relation.ReflTransGen S.IsStep x y → ∃ z, S.IsStrip y z

end Surface

end Published3.PolyhedralGluing
