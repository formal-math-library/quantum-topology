/-
The symmetric monoidal category of topologically free modules, and quasitriangular pairs.
-/
import Canon.Published2.DrinfeldCategory.InvariantAction
import Canon.Lemmas.DrinfeldCategory.Monoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Monoidal structures on topologically free modules of a Lie algebra

The topologically free modules of a Lie algebra `g` over `k[[ℏ]]` form a monoidal category with the
usual associativity constraint.  Drinfeld's categories have the same tensor product, but a series
`Φ` in `U(g)^{⊗ 3}[[ℏ]]` acts in the associativity constraint, and a series `R` in
`U(g)^{⊗ 2}[[ℏ]]` acts in the braiding.

## Main definitions

* `Published2.DrinfeldCategory.moduleHom`: the morphisms of topologically free modules.
* `Published2.DrinfeldCategory.monoidal`: the monoidal category with the usual associativity
  constraint.
* `Published2.DrinfeldCategory.IsQuasitriangular`: the pairs `(Φ, R)` that make the category of
  topologically free modules a braided monoidal category.
-/

universe u

open CategoryTheory TopologicallyFreeLieModule
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace Published2.DrinfeldCategory

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The morphisms from `X` to `Y` of topologically free modules of the Lie algebra `g` over
`k[[ℏ]]`: the `k[[ℏ]]`-linear maps from `V[[ℏ]]` to `W[[ℏ]]` that commute with the action of every
element of `g`.  They form a module over `k[[ℏ]]`.

See more: egno-tensor-categories p.285 -/
def moduleHom (X Y : TopologicallyFreeLieModule k g) :
    Submodule (PowerSeries k)
      (FormalHom.Series X.V →ₗ[PowerSeries k] FormalHom.Series Y.V) where
  carrier := {f | ∀ x : g, f ∘ₗ X.toEnd x = Y.toEnd x ∘ₗ f}
  add_mem' {f f'} hf hf' x := by
    rw [LinearMap.add_comp, LinearMap.comp_add, hf x, hf' x]
  zero_mem' x := by
    rw [LinearMap.zero_comp, LinearMap.comp_zero]
  smul_mem' c f hf x := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hf x]

variable (k g) in
/-- The **monoidal category** of topologically free modules of the Lie algebra `g` over `k[[ℏ]]`
with the usual associativity constraint `(u ⊗ v) ⊗ w ↦ u ⊗ (v ⊗ w)`.  The tensor product of
`V[[ℏ]]` and `W[[ℏ]]` is `(V ⊗ W)[[ℏ]]`, on which `x` in `g` acts by `x ⊗ 1 + 1 ⊗ x`, and the unit
is `k[[ℏ]]` with the zero action.

See more: egno-tensor-categories p.285 ; etingof-kazhdan-quantization-lie-bialgebras p.21
Convention: the case of the source's quantized enveloping algebra `U(g)[[ℏ]]` with its usual coproduct, over any commutative ring `k`. -/
noncomputable abbrev monoidal : MonoidalCategory (TopologicallyFreeLieModule k g) :=
  monoidalOfPentagon isUnit_one coeff_one_mem_invariants (by simp only [map_one, mul_one])
    (map_one _)

variable (k g) in
/-- The series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` and the invertible series `R` in `U(g)^{⊗ 2}[[ℏ]]` make
`U(g)[[ℏ]]`, with its usual coproduct, a **quasitriangular quasi-Hopf algebra**: the topologically
free modules form a braided monoidal category in which the associativity constraint is the action
of `Φ` and the braiding `V ⊗ W → W ⊗ V` is the action of `R` followed by the flip.

See more: egno-tensor-categories p.285 ; entries p.10993
Convention: the algebra is `U(g)[[ℏ]]`, whose antipode is part of `U(g)`; `R` is invariant, which says that it acts by morphisms of modules. -/
structure IsQuasitriangular
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    (R : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : Prop where
  /-- The coefficients of `R` are invariant under the diagonal adjoint action of `g`. -/
  invariant : ∀ i, PowerSeries.coeff i
    (R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈
      UniversalEnvelopingAlgebra.invariants k g 2
  /-- The monoidal category of `Φ` has a braiding, the action of `R` followed by the flip. -/
  braided : ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
    (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M), IsDrinfeldMonoidal k g Φ M ∧
      ∀ X Y : TopologicallyFreeLieModule k g,
        HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y)
          (pairIso X Y R invariant ≪≫ flipIso X Y)

end Published2.DrinfeldCategory
