/-
The linear map `x ⊗ y ↦ ∑ bᵢ y ⊗ aᵢ x` attached to a two-tensor `∑ aᵢ ⊗ bᵢ` of an algebra.
-/
import Canon.Lemmas.Hopf.RepBraiding

/-!
# The braiding map of a two-tensor

Let `A` be an algebra and let `V` and `W` be two modules over it.  An element `R = ∑ aᵢ ⊗ bᵢ` of
`A ⊗ A` acts on `V ⊗ W`; followed by the flip of the two factors this action is a linear map from
`V ⊗ W` to `W ⊗ V`, which depends linearly on `R`.  When `R` is the universal R-matrix of a
quasitriangular Hopf algebra, these maps are the braiding of its category of modules.

## Main definitions

* `Published3.braidingMap ρ σ`: the linear map `R ↦ (x ⊗ y ↦ ∑ bᵢ y ⊗ aᵢ x)`.
-/

namespace Published3

open TensorProduct

variable {k A V W : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The **braiding maps** of two modules `V` and `W` over an algebra `A`, with the actions `ρ` and
`σ`: the linear map that sends `R = ∑ aᵢ ⊗ bᵢ` in `A ⊗ A` to the action of `R` on `V ⊗ W` followed
by the flip of the two factors, `x ⊗ y ↦ ∑ bᵢ y ⊗ aᵢ x`.  Its value at the universal R-matrix of a
quasitriangular Hopf algebra is the braiding `c_{V,W}` of the category of modules.

Convention: `R` is any element of `A ⊗ A`, for any algebra `A` over a commutative ring and any two modules; the source takes the universal R-matrix of a Hopf algebra over a field and finite-dimensional modules.

See more: egno-tensor-categories p.215
See more: egno-tensor-categories p.216 -/
noncomputable def braidingMap (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    A ⊗[k] A →ₗ[k] V ⊗[k] W →ₗ[k] W ⊗[k] V where
  toFun R := Hopf.braidMap R ρ σ
  map_add' R R' := Hopf.braidMap_add R R' ρ σ
  map_smul' c R := by
    rw [Hopf.braidMap, map_smul, LinearMap.comp_smul]
    rfl

end Published3
