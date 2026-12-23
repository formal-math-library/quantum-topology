/-
The primitive elements of the graded dual of a graded Hopf algebra, outside degree one.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Primitive elements of the graded dual outside degree one

Let `A = ⨁ₖ Aₖ` be a graded Hopf algebra over a field `𝕜` with finite-dimensional components,
and let `A* = ⨁ₖ Aₖ*` be its graded dual, whose comultiplication is the transpose of the
multiplication of `A` and whose unit is the counit of `A`.  An element `a` of `A*` is primitive
when `Δ(a) = a ⊗ 1 + 1 ⊗ a`; the primitive elements of degree `k` form `P(A*)ₖ`, and `P'(A*)` is
the sum of the `P(A*)ₖ` over all degrees `k ≠ 1`.

The graded dual is taken inside the full dual `Module.Dual 𝕜 A`: an element of `Aₖ*` is a linear
form on `A` vanishing on every component but `Aₖ`.

## Main definitions

* `Bialgebra.dualPrimitive 𝕜 A`: the linear forms on `A` that are primitive for the transpose of
  the multiplication.
* `Bialgebra.dualPrimitiveNeOne 𝒜`: the space `P'(A*)`.
-/

open scoped TensorProduct

namespace Bialgebra

variable (𝕜 A : Type*) [Field 𝕜] [Ring A] [Bialgebra 𝕜 A]

/-- The primitive linear forms on a bialgebra `A`: the forms `a` with `Δ(a) = a ⊗ 1 + 1 ⊗ a`.
Here `Δ(a)` is the transpose `a ∘ μ` of the multiplication `μ : A ⊗ A → A`, a form on `A ⊗ A`;
the unit `1` of the dual is the counit of `A`; and the tensor `a ⊗ 1 + 1 ⊗ a` is read as a form
on `A ⊗ A` through `TensorProduct.dualDistrib`, so that `(f ⊗ g)(x ⊗ y) = f(x) g(y)`. -/
def dualPrimitive : Submodule 𝕜 (Module.Dual 𝕜 A) where
  carrier := {a | (LinearMap.mul' 𝕜 A).dualMap a =
    TensorProduct.dualDistrib 𝕜 A A (a ⊗ₜ[𝕜] Coalgebra.counit + Coalgebra.counit ⊗ₜ[𝕜] a)}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, ← map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
    congr 1
    abel
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      add_zero]
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_smul, ha, ← map_smul, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

variable {𝕜 A}

/-- The space `P'(A*)` of a graded Hopf algebra `A = ⨁ₖ Aₖ` over a field `𝕜`, with components
`Aₖ = 𝒜 k`: the sum over all degrees `k ≠ 1` of the spaces `P(A*)ₖ` of the primitive elements of
degree `k` of the graded dual `A* = ⨁ₖ Aₖ*`.  An element of `A*` of degree `k` is a linear form
on `A` vanishing on every component `𝒜 j` with `j ≠ k`, and it is primitive when
`Δ(a) = a ⊗ 1 + 1 ⊗ a` for the transpose `Δ` of the multiplication of `A`
(`Bialgebra.dualPrimitive`).

Convention: the graded dual is taken inside the full dual `Module.Dual 𝕜 A`, the dual of `Aₖ` being the forms on `A` that vanish on the other components, and `Δ(a)` is read as the form `a ∘ μ` on `A ⊗ A`; the definition is stated for every bialgebra `A` over a field and every family `𝒜` of subspaces, while the source has a graded Hopf algebra with finite-dimensional components.

See more: bar-natan-vassiliev-invariants p.8; bar-natan-vassiliev-invariants p.8 -/
def dualPrimitiveNeOne (𝒜 : ℕ → Submodule 𝕜 A) : Submodule 𝕜 (Module.Dual 𝕜 A) :=
  ⨆ (k : ℕ) (_ : k ≠ 1), dualPrimitive 𝕜 A ⊓ ⨅ (j : ℕ) (_ : j ≠ k), (𝒜 j).dualAnnihilator

end Bialgebra
