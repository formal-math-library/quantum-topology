import Canon.Lie.EnvelopingTensorPower

/-!
# Infinitesimal deformations of an associator

Let `g` be a Lie algebra over a commutative ring `k`.  When an associator `Φ` in `U(g)^{⊗ 3}[[ℏ]]`
is changed to `Φ + ℏⁿ ψ + ⋯` and keeps its R-matrix, the invariance, the counit condition, the
pentagon relation and the hexagon relations become linear equations for the element `ψ` of
`U(g)^{⊗ 3}`.  This file states these equations.

## Main definitions

* `Published2.EnvelopingAssociator.IsInfinitesimalDeformation k g ψ`: the element `ψ` satisfies
  the linearised equations of an associator.
-/

namespace Published2.EnvelopingAssociator

open scoped TensorProduct

open UniversalEnvelopingAlgebra

universe u v

/-- The element `ψ` of `U(g)^{⊗ 3}` is an infinitesimal deformation of an associator: it satisfies
the linearised equations of an associator with given R-matrix,

* `ψ` is invariant under the diagonal adjoint action of `g`;
* `(id ⊗ ε ⊗ id)(ψ) = 0`;
* the linearised pentagon relation
  `1 ⊗ ψ - (Δ ⊗ id ⊗ id)(ψ) + (id ⊗ Δ ⊗ id)(ψ) - (id ⊗ id ⊗ Δ)(ψ) + ψ ⊗ 1 = 0`;
* the linearised hexagon relation `ψ³¹² - ψ¹³² + ψ = 0`.

See more: standard textbooks
Convention: in `ψ^{ijk}` the first factor of `ψ` goes to the place `i`, the second to the place `j`, the third to the place `k`; of the two hexagon relations only the first is listed, since the linearisation `ψ²³¹ - ψ²¹³ + ψ = 0` of the second one is equivalent to it. -/
structure IsInfinitesimalDeformation (k : Type u) [CommRing k] (g : Type v) [LieRing g]
    [LieAlgebra k g] (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) : Prop where
  /-- The element `ψ` is invariant. -/
  invariant : ψ ∈ invariants k g 3
  /-- The counit applied in the middle factor sends `ψ` to `0`. -/
  counit : counitAt k g (1 : Fin 3) ψ = 0
  /-- The linearised pentagon relation. -/
  pentagon :
    legs k g (Fin.succEmb 3) ψ - comulAt k g (0 : Fin 3) ψ + comulAt k g (1 : Fin 3) ψ -
      comulAt k g (2 : Fin 3) ψ + legs k g Fin.castSuccEmb ψ = 0
  /-- The linearised hexagon relation `ψ³¹² - ψ¹³² + ψ = 0`. -/
  hexagon :
    legs k g (finRotate 3).symm.toEmbedding ψ -
      legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding ψ + ψ = 0

end Published2.EnvelopingAssociator
