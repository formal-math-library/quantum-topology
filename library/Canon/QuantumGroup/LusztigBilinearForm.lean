/-
Lusztig's bilinear form on the free algebra `'f`, as the one form with four laws.
-/
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Canon.QuantumGroup.LusztigFreeComul
import Canon.Lemmas.QuantumGroup.LusztigFormLaws

/-!
# Lusztig's bilinear form on `'f`

For a Cartan datum `C` on `I`, the free algebra `'f` over `ℚ(q)` on generators `θ_i` has a
comultiplication `r : 'f → 'f ⊗ 'f`, multiplicative for a twisted product of the tensor square
(`QuantumGroup.LusztigFree.comul`).  Lusztig's form is the bilinear form on `'f` that pairs `1`
with `1` to `1`, pairs distinct generators to `0` and `θ_i` with itself to `(1 - q_i²)⁻¹`, and
for which `r` is adjoint to the product on both sides.

## Main definition

* `QuantumGroup.lusztigBilinearForm C`: this form.
-/

open scoped TensorProduct

namespace QuantumGroup

open Classical in
/-- Lusztig's bilinear form on the free algebra `'f` over `ℚ(q)` on generators `θ_i`, for a
Cartan datum `C` on the index type `I`: the bilinear form `(x, y)` with values in `ℚ(q)` that
satisfies the four laws

* `(1, 1) = 1`;
* `(θ_i, θ_j) = 0` for `i ≠ j`, and `(θ_i, θ_i) = (1 - q_i²)⁻¹` with `q_i = q ^ d i`;
* `(x, y y') = (r x, y ⊗ y')`;
* `(x x', y) = (x ⊗ x', r y)`.

Here `r : 'f → 'f ⊗ 'f` is the comultiplication `LusztigFree.comul C`, and two tensors are
paired factor by factor, `(x₁ ⊗ x₂, y₁ ⊗ y₂) = (x₁, y₁) (x₂, y₂)`, which is Mathlib's tensor
product of two bilinear forms.  Exactly one bilinear form satisfies the four laws
(`LusztigFree.existsUnique_form_laws`), and the form is this one.

See more: khovanov-lauda-i p.37
See more: khovanov-lauda-i p.36
Convention: any Cartan datum is allowed, with `(θ_i, θ_i) = (1 - q_i²)⁻¹`, `q_i = q ^ d i`; for a graph every `d i` is `1` and the value is `(1 - q²)⁻¹`; `q` is Lusztig's `v⁻¹`. -/
noncomputable def lusztigBilinearForm {I : Type*} (C : CartanDatum I) :
    FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ :=
  Exists.choose (show ∃! B : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ,
      B 1 1 = 1 ∧
      (∀ i j, B (FreeAlgebra.ι (RatFunc ℚ) i) (FreeAlgebra.ι (RatFunc ℚ) j) =
        if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ else 0) ∧
      (∀ x y y', B x (y * y') =
        LinearMap.BilinForm.tmul B B (LusztigFree.comul C x) (y ⊗ₜ[RatFunc ℚ] y')) ∧
      ∀ x x' y, B (x * x') y =
        LinearMap.BilinForm.tmul B B (x ⊗ₜ[RatFunc ℚ] x') (LusztigFree.comul C y)
    from LusztigFree.existsUnique_form_laws C _)

end QuantumGroup
