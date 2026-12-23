/-
The homeomorphism of a 2–3 move.
-/
import Canon.RelativeModular.Spherical.HTriangulation
import Canon.ThreeDIndex.Moves

/-!
# The homeomorphism of a 2–3 move

A 2–3 move replaces two tetrahedra with a common face by three tetrahedra around a new edge. Both
fill the same bipyramid, so the space that is triangulated does not change. More precisely, the two
triangulations have a common subdivision, in which the bipyramid is a cone on its boundary. This
gives a homeomorphism between the spaces that are glued from the tetrahedra.

## Main definition

* `Published3.IsTwoThreeHomeomorph m h`: the homeomorphism `h` is that of the move `m`.
-/

namespace Published3

open TuraevViro GluedTetrahedra

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- The homeomorphism `h` between the triangulated spaces is that **of the 2–3 move** `m`. It is the
identity on the tetrahedra that take no part in the move. The bipyramid in which the triangulations
differ is a cone on its six outer faces in both of them: the apex is the barycentre of the common
face of the two old tetrahedra, and the midpoint of the common edge of the three new ones. The map
`h` is the identity on the outer faces and takes this cone to that one linearly.

In formulas, the points of the bipyramid have barycentric coordinates with respect to its five
vertices. For a point `y` of the face that the old tetrahedron `j` has in common with the new
tetrahedron `k`, the coordinates of the vertices that are missed by `j` and by `k` are zero. The
point at the fraction `s` of the way from the apex to `y` goes to the point at the same fraction.

See more: coward-lackenby-upper-bound p.7
Convention: ideal vertices are truncated, and the cones over the triangles of the truncation, which do not occur without ideal vertices, are mapped in any way. -/
structure IsTwoThreeHomeomorph (m : TwoThreeMove T T') (h : M ≃ₜ M') : Prop where
  /-- The other tetrahedra are kept. -/
  keep : ∀ t x hx hx',
    h (T.tetrahedronMap t.1 ⟨x, hx⟩) = T'.tetrahedronMap (m.keep t).1 ⟨x, hx'⟩
  /-- The cones on the outer faces of the bipyramid are mapped linearly. -/
  cone : ∀ j k (y : Fin 5 → ℝ), y (missedOld j) = 0 → y (missedNew k) = 0 →
    y ∘ m.oldLabel j ∈ TuraevViro.truncatedTetrahedron (T.ideal (m.oldTet j)) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ hx hx', h (T.tetrahedronMap (m.oldTet j)
          ⟨AffineMap.lineMap ![0, 1 / 3, 1 / 3, 1 / 3, 0] y s ∘ m.oldLabel j, hx⟩) =
        T'.tetrahedronMap (m.newTet k)
          ⟨AffineMap.lineMap ![1 / 2, 0, 0, 0, 1 / 2] y s ∘ m.newLabel k, hx'⟩

end Published3
