/-
The Brauer generators on a tensor power of a space with a bilinear form.
-/
import Canon.Algebra.Lie.Metrized.Casimir
import Canon.LinearAlgebra.TensorPowerSite

/-!
# Brauer generators on tensor powers

A non-degenerate bilinear form `B` on a finite-dimensional space `V` gives a map `V ⊗ V → K` and an
element of `V ⊗ V`, the inverse form `∑ b_a ⊗ b^a`.  Applying the first and then inserting the
second in two neighbouring factors of `V^{⊗n}` is the action of a generator `e_i` of the Brauer
algebra.  For an orthosymplectic form on a super vector space these operators and the signed
exchanges of neighbouring factors give the Brauer algebra whose parameter is the superdimension.

## Main definitions

* `Published2.SuperForm.contraction B hB`: the operator on `V ⊗ V`.
* `Published2.SuperForm.brauerGenerator B hB n i`: the generator `e_i` on `V^{⊗n}`.
-/

open scoped TensorProduct

namespace Published2.SuperForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The operator `x ⊗ y ↦ B x y • C` on `V ⊗ V`, for the inverse form `C = ∑ b_a ⊗ b^a` of the
non-degenerate form `B`; here `b` is a basis of `V` and `b^a` the basis with
`B (b^a) (b_c) = δ_ac`. -/
noncomputable def contraction (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) :
    Module.End K (V ⊗[K] V) :=
  (TensorProduct.lift B).smulRight (B.casimirTensor hB)

/-- The action of the **Brauer generator** `e_i` on the tensor power `V^{⊗n}` of a space `V` with a
non-degenerate bilinear form: the factors `i` and `i + 1` are contracted by the form, and the
inverse form is inserted in their places.

See more: standard textbooks
Convention: factors are numbered from 0; the inverse form is `∑ b_a ⊗ b^a` with `B (b^a) (b_c) = δ_ac`, so that for an orthosymplectic form on a super vector space `e_i² = (dim V₀ - dim V₁) e_i`. The form needs no symmetry. -/
noncomputable def brauerGenerator (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (n : ℕ)
    (i : Fin (n - 1)) : Module.End K (⨂[K]^n V) :=
  TensorPower.adjacentOperator K V n i (contraction B hB)

end Published2.SuperForm
