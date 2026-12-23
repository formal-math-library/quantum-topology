/-
Surfaces of finite type: closed surfaces with finitely many points removed.
-/
import Canon.Surface.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Surfaces of finite type

A surface is of finite type when it is a closed surface with finitely many points removed.  The
closed surface need not be connected: it has finitely many components, and so has the surface,
each component being a connected closed surface with finitely many points removed.

The predicate is topological and applies to any space, as `Surface.IsOfType` does, which reads
the type of each component.  For a surface with boundary it is to be applied to the interior.

## Main definitions

* `Surface.IsFiniteType X`: the space `X` is a surface of finite type.
-/

namespace Surface

/-- The space `X` is a surface *of finite type*: it has finitely many connected components, and
each of them is homeomorphic to a closed orientable surface with finitely many points removed,
of some genus `g` and with some number `p` of removed points.

For a connected space this says that `X` is a closed orientable surface with finitely many
points removed, that is, `Surface.IsOfType X g 0 p` for some `g` and `p`.

See more: frohman-kb-structure p.5
See more: abdiel-frohman-frobenius p.1
Convention: the closed surface may have several components, finitely many or none, so each component of the space is a connected closed orientable surface of some genus with finitely many points removed; the connected case is `Surface.IsOfType X g 0 p`; an orientation is separate data. -/
def IsFiniteType (X : Type*) [TopologicalSpace X] : Prop :=
  Finite (ConnectedComponents X) ∧
    ∀ x : X, ∃ g p : ℕ, IsOfType (connectedComponent x) g 0 p

end Surface
