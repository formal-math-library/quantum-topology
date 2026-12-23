/-
Isotopy of homeomorphisms.
-/
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homeomorph.Defs

/-!
# Isotopy of homeomorphisms

Two homeomorphisms `f g : X ≃ₜ Y` are isotopic when they are joined by a homotopy all of whose
stages are homeomorphisms of `X` onto `Y`.  The definition is phrased with Mathlib's
`ContinuousMap.HomotopicWith`, so that reflexivity, symmetry and transitivity come from the
homotopy API.

## Main definitions

* `Homeomorph.IsotopicB f g`: the relation of isotopy between two homeomorphisms.
-/

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two homeomorphisms `f g : X ≃ₜ Y` are *isotopic* if there is a homotopy `F : [0,1] × X → Y`
from `f` to `g` such that, for every `t`, the stage `x ↦ F (t, x)` is a homeomorphism of `X`
onto `Y`.

See more: standard textbooks
Convention: an isotopy is a homotopy through homeomorphisms; joint continuity of the inverse stages is not demanded (it is automatic when `X` is compact and `Y` is Hausdorff). -/
def IsotopicB (f g : X ≃ₜ Y) : Prop :=
  ContinuousMap.HomotopicWith (f : C(X, Y)) (g : C(X, Y)) fun h => IsHomeomorph h

end Homeomorph
