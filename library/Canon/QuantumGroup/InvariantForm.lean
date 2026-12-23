/-
Invariant bilinear forms of a realization.
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Canon.QuantumGroup.Realization

/-!
# Invariant bilinear forms of a realization

For a realization of a symmetrizable generalized Cartan matrix on `h`, the dual of `h` carries
a nondegenerate symmetric bilinear form `(γ | δ)`, invariant under the Weyl group, whose
pairing with a simple root is `(α_i | γ) = d i * γ (coroot i)`.  The exponents in the relations
`K γ * E i = q ^ (α_i | γ) • E i * K γ` of the quantized enveloping algebra are values of this
form.

## Main definitions

* `QuantumGroup.Realization.InvariantForm`: an invariant bilinear form of a realization.
-/

namespace QuantumGroup

namespace Realization

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- An invariant bilinear form of a realization: a bilinear form `(γ | δ)` on the dual of `h`
whose pairing with the `i`-th simple root is `(root i | γ) = d i * γ (coroot i)`, that is
invariant under every simple reflection `γ ↦ γ - γ (coroot i) • root i`, hence under the Weyl
group that these generate, and that is symmetric and nondegenerate.

See more: berenstein-zelevinsky-quantum-cluster p.25 -/
structure InvariantForm (Rz : Realization C h) where
  /-- The bilinear form `(γ | δ)` on the dual of `h`. -/
  form : LinearMap.BilinForm ℂ (Module.Dual ℂ h)
  /-- The pairing with a simple root: `(α_i | γ) = d i * γ (coroot i)`. -/
  form_root : ∀ i γ, form (Rz.root i) γ = (C.d i : ℂ) * γ (Rz.coroot i)
  /-- The form is invariant under the simple reflections. -/
  form_reflection : ∀ i γ δ,
    form (γ - γ (Rz.coroot i) • Rz.root i) (δ - δ (Rz.coroot i) • Rz.root i) = form γ δ
  /-- The form is symmetric. -/
  isSymm : form.IsSymm
  /-- The form is nondegenerate. -/
  nondegenerate : form.Nondegenerate

end Realization

end QuantumGroup
