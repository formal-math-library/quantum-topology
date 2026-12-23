import Canon.Skein.Algebra.Kauffman
import Canon.Skein.CharacterVariety.Trace
import Canon.Skein.Surface.SimpleDiagram
import Canon.Skein.Surface.Transport
import Canon.Topology.Knot.Isotopy
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Polynomial.Chebyshev
import Canon.Topology.Knot.Isotopy.CircleLoop


/-!
# The trace of a loop at a point of the character variety

The trace `Tr r(K)` that a classical shadow `r` of a representation of the skein algebra
compares with the operator of a knot `K` is the value of `r` at the free homotopy class of the
projection of `K`.  `Skein.HasLoopTrace r ℓ c` says that this value is `c` for the loop `ℓ`.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Skein

variable {F : Type*} [TopologicalSpace F] [PathConnectedSpace F]

/-- `c` is the trace of the character `r` on the loop `ℓ`: some path from the base point to
`ℓ 1` turns `ℓ` into an element of the fundamental group at which the trace function takes the
value `c` at `r`.  For a knot `K` in the thickened surface and `ℓ` its projection, `c` is the
number `Tr r(K)`.

See more: bonahon-wong-representations-I p.2 -/
def HasLoopTrace (r : sl2CharacterVarietyOfSpace F) (ℓ : C(Circle, F)) (c : ℂ) : Prop :=
  ∃ p : Path (PathConnectedSpace.nonempty (X := F)).some (ℓ 1),
    characterTrace ℂ 2 (PathConnectedSpace.FundamentalGroup F)
        (FundamentalGroup.Concat.mk ((p.trans ℓ.circleLoop).trans p.symm)) -
      algebraMap ℂ _ c ∈ r.asIdeal

end Skein
