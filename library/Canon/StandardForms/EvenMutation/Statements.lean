/-
Mod 2 Khovanov homology of links and Conway mutation: statement.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.Homology
import Canon.Knot.ConwayMutation
import Mathlib.Algebra.Field.ZMod

/-!
# Mutation invariance of mod 2 Khovanov homology for links

The fuller form of Bloom's corollary: links with any number of components are allowed.
-/

open scoped Manifold

namespace StandardForms.EvenMutation

/-- **Mutation invariance of mod 2 Khovanov homology.**  An oriented link of the 3-sphere with any
number of components and any Conway mutant of it have, for any oriented diagrams of the two, the
same unreduced Khovanov homology over `𝔽₂` in every bidegree, up to linear isomorphism.  The mutant
may join the arcs inside the ball to other components than before; its orientation outside the
ball is that of the link, and inside it is the turned one or its opposite, whichever fits.

Catalogue: qt-thm-w-std-bloom-s-theorem-mod-2-khovanov-homology-of-a-kno

See more: bloom-odd-khovanov-homology p.1
Convention: smooth category, with the coordinates of `Knot.Link.IsMutant` (four points in a coordinate plane, any of the three axes); homology of any oriented diagram of each link, bidegrees Khovanov's. -/
theorem nonempty_homology_linearEquiv_of_isMutant {n : ℕ}
    (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : L.IsMutant L') (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOfSphere o L) (hD' : D'.IsDiagramOfSphere o' L') (i j : ℤ) :
    Nonempty (KhovanovB.homology (ZMod 2) D o i j ≃ₗ[ZMod 2]
      KhovanovB.homology (ZMod 2) D' o' i j) :=
  sorry

end StandardForms.EvenMutation
