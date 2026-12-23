/-
The cochain of a double cover and of a choice of a point in every fibre.
-/
import Mathlib.Data.ZMod.Defs
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# The cochain of a double cover

Let `p : E → X` be a double cover and let `s x` be a chosen point over each `x`.  An edge of `X`, a
singular 1-simplex, lifts to the edge of `E` that starts at the chosen point; the cochain counts
modulo two whether the lift ends at the other point over the end.  It is a cocycle, and its class in
`H¹(X; ℤ/2)` is the class of the double cover, which is the generator for the cover of real
projective space by the sphere.

## Main definitions

* `Published3.doubleCoverCochain p s`: the singular 1-cochain with values in `ℤ/2`.
-/

open CategoryTheory Simplicial

namespace Published3

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- The path of the singular 1-simplex `σ`. -/
noncomputable def singularEdge (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) (t : unitInterval) :
    X :=
  TopCat.toSSetObj₁Equiv σ (ULift.up t)

open Classical in
/-- The **cochain of the double cover** `p : E → X` for the choice `s` of a point in every fibre:
the singular 1-cochain modulo two with the value `0` on an edge that has a lift from a chosen point
to a chosen point, and the value `1` on an edge that has none, whose lift from the chosen point over
its beginning ends at the other point over its end.

Original citation: Hatcher, Algebraic Topology, Section 3.1.
See more: standard notion (Wernli, Lecture Notes on Spin Geometry, arXiv:1911.09766, Definition 2.3.9)
Convention: any two maps `p` and `s`; for the class in cohomology `p` is a covering map with two points in every fibre and `s` a section of `p`, which need not be continuous. -/
noncomputable def doubleCoverCochain (p : E → X) (s : X → E) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → ZMod 2 := fun σ =>
  if ∃ l : C(unitInterval, E), (∀ t, p (l t) = singularEdge σ t) ∧
      l 0 = s (singularEdge σ 0) ∧ l 1 = s (singularEdge σ 1) then 0 else 1

end Published3
