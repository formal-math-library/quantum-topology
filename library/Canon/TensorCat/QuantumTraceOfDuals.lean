/-
The quantum trace and the squared norm of a simple object of a fusion category, computed with
chosen left duals.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Scalar

/-!
# Quantum traces and squared norms from chosen duals

Let `C` be a fusion category over a field `k`. No duals are fixed for the objects of `C`: the
duality data are arguments. A left dual `x₁` of an object `x` is given by an exact pairing
`ExactPairing x₁ x` of Mathlib, with coevaluation `𝟙 ⟶ x₁ ⊗ x` and evaluation `x ⊗ x₁ ⟶ 𝟙`.

* `TensorCat.quantumTraceOfDuals k p₁ p₂ a`: the quantum trace of a morphism `a : x₂ ⟶ x` to
  `x` from a double left dual `x₂` of `x`, for the pairings `p₁` of `x₁` with `x` and `p₂` of
  `x₂` with `x₁`.
* `TensorCat.transposeOfDuals p q f`: the transpose `y' ⟶ x'` of `f : x ⟶ y` for left duals
  `x'` of `x` and `y'` of `y`.
* `TensorCat.squaredNormOfDuals k p₁ p₂ p₃ a`: the squared norm of a simple object `x`, computed
  with a left dual `x₁`, a double left dual `x₂`, a triple left dual `x₃` and an isomorphism
  `a : x₂ ≅ x`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section Transpose

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The transpose of a morphism `f : x ⟶ y` for a left dual `x'` of `x` and a left dual `y'` of
`y`: the morphism `y' ⟶ x'` that is the composite
`y' ⟶ 𝟙 ⊗ y' ⟶ (x' ⊗ x) ⊗ y' ⟶ (x' ⊗ y) ⊗ y' ⟶ x' ⊗ (y ⊗ y') ⟶ x' ⊗ 𝟙 ⟶ x'` made of the
coevaluation of the pairing `p` of `x'` with `x`, of `f`, and of the evaluation of the pairing
`q` of `y'` with `y`. For the left duals of a left rigid category it is Mathlib's
`leftAdjointMate`. -/
def transposeOfDuals {x y x' y' : C} (p : ExactPairing x' x) (q : ExactPairing y' y)
    (f : x ⟶ y) : y' ⟶ x' :=
  (λ_ y').inv ≫ p.coevaluation' ▷ y' ≫ (x' ◁ f) ▷ y' ≫ (α_ x' y y').hom ≫
    x' ◁ q.evaluation' ≫ (ρ_ x').hom

end Transpose

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The quantum trace of a morphism `a : x₂ ⟶ x` of a fusion category over `k`, relative to a
left dual `x₁` of `x` and a left dual `x₂` of `x₁`: the scalar of the endomorphism
`𝟙 ⟶ x₂ ⊗ x₁ ⟶ x ⊗ x₁ ⟶ 𝟙` of the unit object made of the coevaluation of the pairing `p₂` of
`x₂` with `x₁`, of `a` on the left factor, and of the evaluation of the pairing `p₁` of `x₁`
with `x`.

See more: dsps-dualizable-tensor-categories p.58
See more: dsps-dualizable-tensor-categories p.59
See more: dsps-dualizable-tensor-categories p.59
See more: dsps-dualizable-tensor-categories p.58
Convention: a left dual `x₁` of `x` is an exact pairing with coevaluation `𝟙 ⟶ x₁ ⊗ x` and evaluation `x ⊗ x₁ ⟶ 𝟙`; the endomorphism of the unit object is read as the scalar `c` for which it is `c • 𝟙`, and a fusion category over any field has exactly one such `c`. -/
noncomputable def quantumTraceOfDuals [IsFusion k C] {x x₁ x₂ : C} (p₁ : ExactPairing x₁ x)
    (p₂ : ExactPairing x₂ x₁) (a : x₂ ⟶ x) : k :=
  endScalar k (p₂.coevaluation' ≫ a ▷ x₁ ≫ p₁.evaluation')

/-- The squared norm of a simple object `x` of a fusion category over `k`, computed with a left
dual `x₁` of `x`, a left dual `x₂` of `x₁`, a left dual `x₃` of `x₂` and an isomorphism
`a : x₂ ≅ x`: the product of the quantum trace of `a`, relative to `x₁` and `x₂`, and of the
quantum trace of the transpose `x₃ ⟶ x₁` of the inverse of `a`, relative to `x₂` and `x₃`.

See more: dsps-dualizable-tensor-categories p.59
See more: douglas-schommer-pries-snyder-dualizable p.59
See more: dgno-braided-fusion-i p.9
See more: dsps-dualizable-tensor-categories p.59
Convention: the three pairings and the isomorphism are arguments, and the value is their scalar; over an algebraically closed field it is the same for all of them and is `TensorCat.squaredNorm`, which is proved in the tests. -/
noncomputable def squaredNormOfDuals [IsFusion k C] {x x₁ x₂ x₃ : C} [Simple x]
    (p₁ : ExactPairing x₁ x) (p₂ : ExactPairing x₂ x₁) (p₃ : ExactPairing x₃ x₂) (a : x₂ ≅ x) :
    k :=
  quantumTraceOfDuals k p₁ p₂ a.hom *
    quantumTraceOfDuals k p₂ p₃ (transposeOfDuals p₁ p₃ a.inv)

end Fusion

end TensorCat
