/-
Integrable representations of the Lie algebra of a group of matrices.
-/
import Canon.LinearAlgebraicGroup.Representation

/-!
# Integrable representations

A rational representation of a group of matrices has a differential, a representation of its Lie
algebra.  The representations that arise in this way are the integrable ones.

## Main definition

* `Published3.LinearAlgebraicGroup.IsIntegrable G r`: the representation `r` of the Lie algebra of
  `G` is integrable.
-/

attribute [local instance] LieRing.ofAssociativeRing

namespace Published3.LinearAlgebraicGroup

open _root_.LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The representation `r` of the Lie algebra of the complex linear algebraic group `G`, a Zariski
closed subgroup of `GL n ℂ`, is *integrable*: it is the differential of a rational representation of
`G` on the same space.

Original citation: Hochschild, Basic Theory of Algebraic Groups and Lie Algebras.
See more: standard notion (Losev, Lecture 3: Representation theory of SL2(C) and sl2(C), Section 1)
Convention: meant for Zariski closed groups; for another subgroup of `GL n ℂ` the same condition is the default. -/
def IsIntegrable (G : Subgroup (GL n ℂ)) (r : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∃ R : Representation ℂ G V, IsRational G R ∧ IsDifferential G R r

end Published3.LinearAlgebraicGroup
