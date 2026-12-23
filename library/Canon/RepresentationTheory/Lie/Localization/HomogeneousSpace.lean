/-
Modules over twisted differential operators on a homogeneous space.
-/
import Canon.RepresentationTheory.Lie.Localization.EquivariantOperators
import Mathlib.LinearAlgebra.Trace

/-!
# Twisted differential operators on a homogeneous space

Let `G` be an affine group over a field, given by its regular functions, and let `B` be a closed
subgroup. A quasi-coherent module on `G/B` is given by its pull-back to `G`, that is, by the module
`M` of the sections of the pull-back, on which `B` acts by translation on the right. For a module
over twisted differential operators on `G/B` the differential operators on `G` act on `M` too, and
the derivative of the action of `B` is given by the vector fields of the translations and by the
twist. By descent the module on `G/B` is determined by `M` and both actions. In this file and in
`Canon.RepresentationTheory.Lie.Localization.Intertwining` such `M` are used in place of sheaves on
`G/B`.

## Main definitions

* `ComplementaryLemmas.RegularFunctions.isTwisted`: the modules over twisted differential operators on
  `G/B`.
* `ComplementaryLemmas.RegularFunctions.rho`: half the sum of the positive roots.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra
open scoped ModuleCat

namespace ComplementaryLemmas.RegularFunctions

variable {k G : Type u} [Field k] [Group G] (S : RegularFunctions k G) (B : Subgroup G)

/-- The quasi-coherent modules over the twisted differential operators `D_{X,χ}` on `X = G/B`, for a
linear form `χ` on the Lie algebra of `B`. Such a module is given by its sections `M` on `G`: a
module over the differential operators on `G` with a compatible algebraic action of `B`, whose
derivative in the direction `η` is the action of the vector field `rightField η` plus `χ(η)`.

For `χ = 0` these are the modules over the differential operators on `G/B`. If `χ` is the derivative
of a character of `B`, then `D_{X,χ}` are the differential operators of the line bundle of this
character. In the source the field is algebraically closed of characteristic zero.
See more: milicic-localization-book, Ch. 1, §2, pp. 10-13.
Catalogue: infrastructure (the modules of rt-con-derived-intertwining-functor). -/
def isTwisted (χ : Module.Dual k (PointDerivation k (S.restrict B).Ring)) :
    ObjectProperty (ModuleCat.{u} (S.EquivariantOperators B)) := fun M ↦
  (S.restrict B).IsAlgebraic (translation M) fun η ↦
    operator M (S.rightField B η) + χ η • (1 : Module.End k M)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Half the sum of the positive roots, as a linear form on the Lie algebra of a Borel subgroup `B`:
half the trace of the adjoint action of this Lie algebra on itself. The positive roots are those in
the Lie algebra of `B`.
See more: milicic-localization-book, Ch. 2, §1, p. 20.
Catalogue: infrastructure (the modules of rt-con-derived-intertwining-functor). -/
def rho : Module.Dual k (PointDerivation k (S.restrict B).Ring) :=
  (2⁻¹ : k) • LinearMap.trace k _ ∘ₗ
    (LieAlgebra.ad k (PointDerivation k (S.restrict B).Ring)).toLinearMap

end ComplementaryLemmas.RegularFunctions
