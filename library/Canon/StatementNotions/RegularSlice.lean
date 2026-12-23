/-
Affine slices of the regular coadjoint orbits of a complex algebraic group.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# Slices of the regular coadjoint orbits

The coadjoint orbits of largest dimension in the dual of the Lie algebra of a complex algebraic
group are the regular ones.  For a semisimple group Kostant found an affine subspace that meets each
of them transversally and in one point.

## Main definitions

* `StatementNotions.coadjointOrbit ν`: the coadjoint orbit of a linear form on the Lie algebra.
* `StatementNotions.orbitTangent ν`: the tangent space of this orbit at `ν`.
* `StatementNotions.IsRegularSlice S`: the affine subspace `S` meets every regular coadjoint orbit
  transversally in exactly one point.
-/

noncomputable section

open HopfAlgebra

namespace StatementNotions

variable {G : ComplexAlgebraicGroup}

/-- The coadjoint orbit of a linear form `ν` on the Lie algebra: the forms `ξ ↦ ν (Ad_g ξ)` for the
points `g` of the group. -/
def coadjointOrbit (ν : Module.Dual ℂ G.LieAlg) : Set (Module.Dual ℂ G.LieAlg) :=
  Set.range fun g : G.Point ↦ ν ∘ₗ PointDerivation.adjoint g

/-- The tangent space at `ν` of its coadjoint orbit: the forms `η ↦ ν ⁅ξ, η⁆` for the elements `ξ`
of the Lie algebra. -/
def orbitTangent (ν : Module.Dual ℂ G.LieAlg) : Submodule ℂ (Module.Dual ℂ G.LieAlg) :=
  LinearMap.range ((LieAlgebra.ad ℂ G.LieAlg : G.LieAlg →ₗ[ℂ] Module.End ℂ G.LieAlg).compr₂ ν)

/-- The linear form `ν` is regular: no coadjoint orbit has a larger dimension than that of `ν`. -/
def IsRegularForm (ν : Module.Dual ℂ G.LieAlg) : Prop :=
  ∀ ν' : Module.Dual ℂ G.LieAlg,
    Module.finrank ℂ (orbitTangent ν') ≤ Module.finrank ℂ (orbitTangent ν)

/-- The affine subspace `S` of the dual of the Lie algebra is a **slice of the regular coadjoint
orbits**: it meets each of them in exactly one point, and there transversally, the direction of `S`
and the tangent space of the orbit spanning the dual of the Lie algebra.

See more: standard textbooks -/
def IsRegularSlice (S : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg)) : Prop :=
  ∀ ν, IsRegularForm ν →
    ∃ σ, (S : Set (Module.Dual ℂ G.LieAlg)) ∩ coadjointOrbit ν = {σ} ∧
      Codisjoint S.direction (orbitTangent σ)

end StatementNotions
