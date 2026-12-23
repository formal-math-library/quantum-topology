/-
The Lie algebra of type `G₂` as derivations of the imaginary octonions.
-/
import Canon.Lemmas.Links2.Octonion.Derivation
import Mathlib.Algebra.Lie.Matrix

/-!
# The exceptional Lie algebra `G₂`

The Lie algebra of type `G₂` consists of the derivations of the octonions.  A derivation kills the
unit and keeps the imaginary octonions, where it is a skew-symmetric derivation of the cross
product.  It is written by its `7 × 7` matrix.

## Main definitions

* `Published2.Octonion.gTwo K`: the Lie algebra `G₂`.
* `Published2.Octonion.gTwoRep K`: its representation on the imaginary octonions, of dimension 7.
* `Published2.Octonion.innerDerivation K`: the derivation `D(s, t)` of two imaginary octonions.
-/

namespace Published2.Octonion

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The exceptional **Lie algebra of type `G₂`**: the Lie subalgebra of the `7 × 7` matrices that
consists of the skew-symmetric derivations of the cross product of the imaginary octonions.

See more: standard notion (Schafer, An Introduction to Nonassociative Algebras, III.8)
Convention: `K` is any field; the notion is that of characteristic zero. -/
def gTwo (K : Type*) [Field K] : LieSubalgebra K (Matrix (Fin 7) (Fin 7) K) where
  toSubmodule := LieSuperalgebraB.gTwoSubmodule K
  lie_mem' hX hY := commutator_mem hX hY

/-- The **standard representation** of the Lie algebra `G₂`: its matrices act on the seven
coordinates of the imaginary octonions.

Original citation: Fulton, Harris, Representation Theory.
See more: standard notion (Baez, The Octonions, arXiv:math/0105155, Section 4.1) -/
def gTwoRep (K : Type*) [Field K] : gTwo K →ₗ⁅K⁆ Module.End K (Fin 7 → K) :=
  LieModule.toEnd K (gTwo K) (Fin 7 → K)

/-- The **inner derivation** `D(s, t)` of the octonions attached to two imaginary octonions `s` and
`t`, as a bilinear map with values in the Lie algebra `G₂`. On an imaginary octonion `x` its value
is `(s × t) × x + 3 s × (t × x) + 3⟨s, t⟩x - 3⟨t, x⟩s`; by the product of the octonions this is
`[[s, t], x] - 3((st)x - s(tx))`.

See more: standard notion (Schafer, An Introduction to Nonassociative Algebras, III.8) -/
def innerDerivation (K : Type*) [Field K] : (Fin 7 → K) →ₗ[K] (Fin 7 → K) →ₗ[K] gTwo K :=
  LinearMap.mk₂ K (fun s t => ⟨LieSuperalgebraB.octDerivation s t, octDerivation_mem s t⟩)
    (fun s s' t => Subtype.ext (octDerivation_add_left s s' t))
    (fun c s t => Subtype.ext (octDerivation_smul_left c s t))
    (fun s t t' => Subtype.ext (octDerivation_add_right s t t'))
    (fun c s t => Subtype.ext (octDerivation_smul_right c s t))

end Published2.Octonion
