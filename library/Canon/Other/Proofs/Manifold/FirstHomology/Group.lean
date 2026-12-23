import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The abelianised fundamental group

The abelianisation of the fundamental group at a base point, written additively. By the Hurewicz
theorem it is the first integral homology group of the path component of the base point, so the
whole first homology when the space is path-connected.
-/

noncomputable section

namespace Canon

/-- The abelianisation of the fundamental group of a space at a base point, written additively.
For a path-connected space it is isomorphic to first integral singular homology; in general it
sees only the path component of the base point.
-/
abbrev AbelianizedFundamentalGroup (X : Type*) [TopologicalSpace X] (x : X) : Type _ :=
  Additive (Abelianization (FundamentalGroup X x))

end Canon
