import Canon.RingTheory.HopfAlgebra.Cohomology
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# The trivial module of a bialgebra

## Main definitions

* `Bialgebra.trivialModule k H`: the field `k` with the action of `H` through the counit.
-/

noncomputable section

universe u

open CategoryTheory

namespace Bialgebra

variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H]

/-- The trivial module: `k`, on which `H` acts through the counit.

See more: mpsw-cohomology-finite-dimensional p.30
See more: standard textbooks -/
abbrev trivialModule : ModuleCat.{u} H :=
  (counitAlgHom k H).augmentationModule

end Bialgebra
