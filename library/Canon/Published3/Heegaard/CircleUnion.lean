import Canon.Manifold3.PointedHeegaardDiagram

/-!
# The union of the circles of one family

A Heegaard diagram has two families of circles on a surface, the lower circles `α` and the upper
circles `β`. Each family cuts the surface along the set of all points on its circles.

## Main definitions

* `Published3.Heegaard.circleUnion γ`: the union of the circles of the family `γ`.
-/

namespace Published3.Heegaard

/-- The union of the circles of a family `γ`, such as the lower circles or the upper circles of a
Heegaard diagram on the surface `S`: the set of all points that lie on one of the circles. Its
complement is the surface cut along the family.

See more: sarkar-wang-algorithm-heegaard-floer p.2
Convention: the source writes `α` both for the family of the lower circles and for this set. -/
def circleUnion {ι S : Type*} (γ : ι → Circle → S) : Set S :=
  Manifold3.circleSet γ

end Published3.Heegaard
