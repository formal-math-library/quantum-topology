/-
The root datum of a connected reductive group of matrices, with its invariant form.
-/
import Canon.Lie.RootLength
import Canon.LinearAlgebraicGroup.LieAlgebra
import Canon.QuantumGroup.ReductiveLieAlgebra

/-!
# The root datum of a reductive group with an invariant form

A connected reductive group `G` with a maximal torus `T` has a based root datum: its weights are the
characters of `T`, its simple roots and coroots those of a base of the roots.  An invariant form on
the Lie algebra of `G` induces a form on the weights.  The quantum group of `G` is built from these
data, which `G` determines up to isomorphism and the choice of the base.  This file says when given
data are those of `G`.

## Main definition

* `Published5.IsRootDatumOf G T κ D d φ b`: the root datum `D` and the form `b` on its weights are
  those of `G`, `T` and `κ`, by the maps `d` of weights and `φ` of Lie algebras.
-/

open LinearAlgebraicGroup QuantumGroup

namespace Published5

variable {n : Type*} [Fintype n] [DecidableEq n] {I : Type*} [Fintype I] {Λ : Type*}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The root datum `D`, with weight lattice `Λ`, and the bilinear form `b` on `Λ` are **the root
datum and the form on the weights** of the connected complex reductive group `G` of matrices, with
maximal torus `T` and with a nondegenerate symmetric invariant form `κ` on its Lie algebra `𝔤`.  Two
maps make the identification:

* `d` sends a weight to the differential of a character of `T`, a linear form on the Lie algebra `𝔱`
  of `T`, and every character is reached;
* `φ` is an isomorphism onto `𝔤` of the Lie algebra with the Chevalley–Serre presentation of `D`.
  It sends the generator `h μ` of a coweight `μ` to the element of `𝔱` on which the characters take
  the values of `μ`.

So different weights are different characters, `φ` sends the generators `e i` and `f i` to root
vectors of the root `d (D.root i)` and of its opposite, whose bracket is the coroot, and the roots
`d (D.root i)` are a base.  The form `b` is the one that `κ` induces on the dual of `𝔱`.

See more: standard textbooks
Convention: complex groups of matrices; a character is recorded by its differential; roots and coroots are fixed through the presentation of the Lie algebra, and any base of the roots is allowed; the form on the weights has complex values and is not normalised; meant for `G`, `T` and `κ` as said, elsewhere the same clauses are the default. -/
structure IsRootDatumOf (G T : Subgroup (GL n ℂ)) (κ : LinearMap.BilinForm ℂ (lieAlgebra G))
    (D : ReductiveDatum I Λ) (d : Λ →+ Module.Dual ℂ (lieSubalgebra G T))
    (φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G) (b : Λ →+ Λ →+ ℂ) : Prop where
  /-- The weights are the characters of the torus. -/
  range_weight : d.range = characterLattice G T
  /-- The Lie algebra of the root datum is that of the group. -/
  bijective : Function.Bijective φ
  /-- A coweight is the element of the Lie algebra of the torus with its values on the weights. -/
  apply_h : ∀ μ : Λ →+ ℤ, ∃ t : lieSubalgebra G T,
    φ (ReductiveDatum.lieAlgebra.h D ℂ μ) = t ∧ ∀ x, d x t = μ x
  /-- The form on the weights is the one induced on the dual of the Lie algebra of the torus. -/
  form_apply : ∀ x y, b x y = (lieSubalgebra G T).dualForm κ (d x) (d y)

end Published5
