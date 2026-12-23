/-
The space of paths of almost complex structures on a manifold.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath

/-!
# The space of paths of almost complex structures

## Main definition

* `Published2.AlmostComplexPath.pathSpace I X`: the paths `J_s`, `0 ≤ s ≤ 1`, of almost complex
  structures on the manifold `X`.
-/

open HeegaardFloer
open scoped Manifold ContDiff

namespace Published2.AlmostComplexPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The **space of paths of almost complex structures** on the manifold `X`: the families `J_s`,
`0 ≤ s ≤ 1`, of almost complex structures on `X` that depend smoothly on `s` and the point.  As a
set of families of endomorphisms of the tangent spaces it carries the `C^∞` topology.

See more: ozsvath-szabo-holomorphic-disks p.20
Convention: a path is a function of all real `s`, of which only the values for `0 ≤ s ≤ 1` matter. -/
def pathSpace (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] : Set (EndomorphismPath I X) :=
  {J | IsAlmostComplexPath I J}

end Published2.AlmostComplexPath
