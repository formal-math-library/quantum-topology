import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The comultiplication and counit of a universal enveloping algebra

The two algebra maps are defined by the universal property of `U(L)`; the bialgebra and Hopf
algebra structures that they give are in `Canon.RingTheory.HopfAlgebra.Drinfeld.Basic`.
-/

noncomputable section

universe v u

open TensorProduct

namespace UniversalEnvelopingAlgebra

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The map `x ↦ x ⊗ 1 + 1 ⊗ x` of a Lie algebra `L` into `U(L) ⊗ U(L)`; it is a homomorphism
of Lie algebras, as the two summands commute with one another. -/
def primitiveLieHom :
    L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L where
  toFun x := ι R x ⊗ₜ 1 + 1 ⊗ₜ ι R x
  map_add' x y := by simp only [map_add, add_tmul, tmul_add]; abel
  map_smul' r x := by simp only [map_smul, smul_add, smul_tmul', tmul_smul, RingHom.id_apply]
  map_lie' {x y} := by
    simp only [LieHom.map_lie, Ring.lie_def, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, sub_tmul, tmul_sub]
    abel

/-- The comultiplication of `U(L)`: the algebra map extending `x ↦ x ⊗ 1 + 1 ⊗ x`, so that the
elements of `L` are primitive.

See more: standard textbooks -/
def comulAlgHom :
    UniversalEnvelopingAlgebra R L →ₐ[R] UniversalEnvelopingAlgebra R L ⊗[R]
      UniversalEnvelopingAlgebra R L :=
  lift R (primitiveLieHom R L)

/-- The counit of `U(L)`: the algebra map extending the zero map of `L`.

See more: standard textbooks -/
def counitAlgHom : UniversalEnvelopingAlgebra R L →ₐ[R] R := lift R 0

end UniversalEnvelopingAlgebra
