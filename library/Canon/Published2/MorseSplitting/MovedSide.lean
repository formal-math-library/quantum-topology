import Canon.Published2.FlowIsotopy.Basic
import Canon.Published2.MorseSplitting.LowerSide

/-!
# Lower sides of Morse functions up to isotopy

A Morse function on a closed connected orientable three-manifold gives a Heegaard splitting. Here
its lower handlebody is taken up to isotopy, and the function is forgotten.

## Main definition

* `Published2.MorseSplitting.IsMovedLowerSide V`: flows of vector fields carry the lower side of
  some Morse function onto the set `V`.
-/

namespace Published2.MorseSplitting

open scoped Manifold ContDiff

/-- The subset `V` of the smooth three-manifold `M` is, *up to isotopy, the lower side of a Morse
function*: for some Morse function on `M` and a lower side `U` of it, finitely many time-one maps of
flows of smooth vector fields, one after the other, carry `U` onto `V`. If `M` is closed, connected
and orientable, then `V` is one of the two handlebodies of a Heegaard splitting of `M`.

See more: jtz-naturality-mapping-class p.43
See more: ozsvath-szabo-holomorphic-disks p.5
Convention: `V` is closed and contains the Heegaard surface; `M` has no boundary and need not be compact; isotopies are compositions of flows. -/
def IsMovedLowerSide {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] (V : Set M) : Prop :=
  ∃ (f : M → ℝ) (U : Set M), IsLowerSide f U ∧ FlowIsotopy.IsFlowMovable (𝓡 3) ∅ U V

end Published2.MorseSplitting
