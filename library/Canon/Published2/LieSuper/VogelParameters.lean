/-
The Vogel parameters of a metrized Lie superalgebra.
-/
import Canon.Lie.Casimir
import Canon.Published2.LieSuper.SplitCasimir

/-!
# Vogel parameters

The symmetric square of the adjoint representation of a simple Lie algebra is the sum of a trivial
representation, spanned by the Casimir tensor, and of at most three others.  On these the split
Casimir operator is a scalar, so that on the symmetric square it satisfies an equation of degree
three, up to a multiple of the Casimir tensor.  The roots of the equation are the Vogel parameters of
the Lie algebra, with the opposite sign.

## Main definitions

* `Published2.LieSuper.HasCharacteristicIdentity hB P κ`: the equation, for a polynomial `P`.
* `Published2.LieSuper.HasVogelParameters hB α β γ`: the Vogel parameters.
-/

open scoped TensorProduct
open Polynomial

namespace Published2.LieSuper

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The **characteristic identity of the split Casimir operator** `C` of a metrized Lie superalgebra
`g` on the supersymmetric square of the adjoint representation: the operator `P(C)`, for a polynomial
`P`, sends every supersymmetric tensor `x ⊗ y + (-1)^(|x| |y|) y ⊗ x` to `2 κ B(x, y)` times the
Casimir tensor of the form `B`.  So `P(C)` vanishes on the supersymmetric square, up to the trivial
representation that the Casimir tensor spans.

See more: standard textbooks
Convention: the Casimir tensor is `∑ e_i ⊗ e_i^*` with the left dual basis, `B (e_i^*) (e_j) = δ_ij`, as in the split Casimir operator; the factor `2` is there because `2 B(x, y)` is the value of `B` on the supersymmetric tensor. -/
def HasCharacteristicIdentity (hB : g.IsMetrized B) (P : K[X]) (κ : K) : Prop :=
  ∀ i j : ZMod 2, ∀ x ∈ g.part i, ∀ y ∈ g.part j,
    aeval (splitCasimir hB g.isCompl g.bracket g.bracket) P
        (x ⊗ₜ[K] y + (-1 : K) ^ (i.val * j.val) • y ⊗ₜ[K] x) =
      (2 * κ * B x y) • LieAlgebra.casimirTensor B.flip

/-- The metrized Lie superalgebra `g` has the **Vogel parameters** `α`, `β`, `γ`: with
`t = α + β + γ`, the Killing form of `g` is `2 t` times the form `B`, and the split Casimir operator
`C` satisfies `(C + α) (C + β) (C + γ) = 0` on the supersymmetric square of the adjoint
representation, up to the Casimir tensor, which appears with the factor `2 α β γ B(x, y)`.  So the
Casimir operator is `2 t` on `g`, and `4 t - 2 α`, `4 t - 2 β` and `4 t - 2 γ` on the parts of the
supersymmetric square besides the trivial one.

See more: standard textbooks
Convention: the parameters belong to the form `B`, and a multiple of the form has other multiples as parameters; their order does not matter; as for `sl(2)`, they need not be unique. -/
structure HasVogelParameters (hB : g.IsMetrized B) (α β γ : K) : Prop where
  /-- The Killing form is `2 (α + β + γ)` times the form `B`. -/
  killing : ∀ x y, g.supertrace (g.bracket x * g.bracket y) = 2 * (α + β + γ) * B x y
  /-- The equation of degree three of the split Casimir operator. -/
  symmetric : HasCharacteristicIdentity hB ((X + C α) * (X + C β) * (X + C γ)) (α * β * γ)

end Published2.LieSuper
