/-
Homotopic simple closed curves.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Basic

/-!
# Homotopic simple closed curves

The vertices of the complex of curves of a surface are simple closed curves up to homotopy.  A curve
is a subset here, without a parametrisation or an orientation, as in `Surface.IsSimpleClosedCurve`.

## Main definition

* `Published2.CurveHomotopy.IsHomotopic C D`: the simple closed curves `C` and `D` are homotopic.
-/

open Set Topology

namespace Published2.CurveHomotopy

variable {X : Type*} [TopologicalSpace X]

/-- The subsets `C` and `D` of the space `X` are **homotopic simple closed curves**: they are the
images of two embeddings of the circle which are homotopic, through maps that need not be
embeddings.

See more: masur-minsky-geometry-complex-curves p.4
Convention: the homotopy is free, it keeps no base point; the curves are unoriented, so that either of them may be run the other way round; `X` is any space, in the source a surface. -/
def IsHomotopic (C D : Set X) : Prop :=
  ∃ γ δ : C(Circle, X), IsEmbedding γ ∧ IsEmbedding δ ∧ range γ = C ∧ range δ = D ∧ γ.Homotopic δ

end Published2.CurveHomotopy
