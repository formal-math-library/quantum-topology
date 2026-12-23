import Canon.HeegaardFloer.RelativeGrading

/-!
# The relative grading of the complex `CF^∞`

The Heegaard Floer complex `CF^∞` of a pointed Heegaard diagram is spanned by the pairs `[x, i]` of
a generator of the diagram and an integer. The relative grading of the generators extends to these
pairs, and the differential of the complex lowers it by one.

## Main definitions

* `Published3.infinityRelativeDegree M p q`: the difference of the degrees of `p` and `q`.
-/

open HeegaardFloer
open scoped Manifold ContDiff

namespace Published3

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  {G : Set D.Generator}

/-- The **relative grading** of `CF^∞`: the number `gr([x, i], [y, j]) = gr(x, y) + 2 i - 2 j` for
two pairs of a generator in `G` and an integer, where `gr(x, y) = M x - M y` is the relative grading
of the generators.

See more: ozsvath-szabo-holomorphic-disks p.34
Convention: for every set `G` of generators on which `gr` is determined as an integer, not only for rational homology spheres. -/
def infinityRelativeDegree
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0})
    (p q : G × ℤ) : ℤ :=
  M.1 p.1 - M.1 q.1 + 2 * p.2 - 2 * q.2

end Published3
