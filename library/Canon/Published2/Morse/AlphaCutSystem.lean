/-
The attaching circles of a Morse function as a vertex of the complex of cut systems.
-/
import Canon.Published2.Morse.Graph
import Canon.Surface.CutSystem
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The cut system of a Morse function

A Morse function with a gradient-like field on a closed three-manifold gives attaching circles on
the Heegaard surface, one for each critical point of index one. They are disjoint and do not
separate, so that they are a vertex of the complex of Hatcher and Thurston.

## Main definition

* `Published2.Morse.IsAlphaCutSystem f ξ j v`: the cut system `v` consists of these circles.
-/

open Manifold Set
open scoped Manifold

namespace Published2.Morse

/-- The cut system `v` of the surface `F`, which the map `j` places in the three-manifold `M`, is
that **of the `α`-curves** of the function `f` with its gradient-like field `ξ`: the critical points
of index one are as many as the curves of `v`, the trajectories that come from each of them cross
the surface in a simple closed curve, and the isotopy classes of these attaching circles are the
members of `v`.

See more: jtz-naturality-mapping-class p.45
See more: A. Hatcher and W. Thurston, A presentation for the mapping class group of a closed orientable surface, Topology 19 (1980), 221-237, §1
Convention: `j` is any map, in the source the inclusion of a surface that separates the critical points of index at most one from the others. -/
def IsAlphaCutSystem {M F : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace F] {g : ℕ} (f : M → ℝ) (ξ : ∀ x : M, TangentSpace (𝓡 3) x) (j : F → M)
    (v : Surface.CutSystem F g) : Prop :=
  ∃ (p : Fin g ≃ {p : M // IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 1})
    (h : ∀ i, Surface.IsSimpleClosedCurve (j ⁻¹' alphaCurve ξ (range j) (p i))),
    v.curves = range fun i => Surface.CurveClass.mk _ (h i)

end Published2.Morse
