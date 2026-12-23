/-
The matrix coefficients of the modules of a ribbon Hopf algebra.
-/
import Canon.QuantumGroup.QuantumDModule.RibbonCompletion
import Mathlib.LinearAlgebra.Coevaluation

/-!
# Matrix coefficients of a ribbon Hopf algebra

For a ribbon Hopf algebra `U` the space `O ⊆ U*` is spanned by the matrix coefficients of the
finite-dimensional modules, and every module `W` has a canonical element in `End W ⊗ O`.  Rosso's
map takes `O` to `U` through the monodromy `R₂₁ R`.

## Main definitions

* `Hopf.RibbonCompletion.coefficientSpace`: the space `O`.
* `Hopf.RibbonCompletion.canonicalElement`: the element of `End W ⊗ O`.
* `Hopf.RibbonCompletion.IsRossoMap`: Rosso's map `O → U`.
* `Hopf.RibbonCompletion.IsFactorizable`: Rosso's map is injective.
-/

universe u v

open TensorProduct

noncomputable section

namespace Hopf

namespace RibbonCompletion

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)

/-- The entry of an element of `End W ⊗ X` at a linear form `ω` on `End W`: for `ω = φ ⊗ w` the
matrix coefficient `(φ ⊗ id) (T w)`. -/
def entry {W : Type*} [AddCommGroup W] [Module k W] (X : Type*) [AddCommGroup X] [Module k X]
    (ω : Module.Dual k (Module.End k W)) : Module.End k W ⊗[k] X →ₗ[k] X :=
  (TensorProduct.lid k X).toLinearMap ∘ₗ ω.rTensor X

/-- The space `O ⊆ U*` spanned by the matrix coefficients `u ↦ f (u • w)` of the modules of the
class: the linear forms on `U` of the form `ω ∘ ρ_W`, `ω` a linear form on `End W`.

See more: bzbj-integrating-quantum-groups p.42
See more: jordan-quantum-d-modules p.6
Convention: the space underlying the restricted dual F = H°, over the modules of the class of the ribbon structure; its products enter as relations of EllipticDouble and DiffOp. -/
def coefficientSpace : Submodule k (Module.Dual k U) :=
  ⨆ W : {W : FDRep k U // 𝓡.category W}, LinearMap.range W.1.ρ.toLinearMap.dualMap

/-- The matrix coefficients of a module, as a linear map to `O`. -/
def coefficient (W : FDRep k U) (hW : 𝓡.category W) :
    Module.Dual k (Module.End k W.V) →ₗ[k] 𝓡.coefficientSpace :=
  W.ρ.toLinearMap.dualMap.codRestrict _ fun ω =>
    le_iSup (fun W : {W : FDRep k U // 𝓡.category W} =>
      LinearMap.range W.1.ρ.toLinearMap.dualMap) ⟨W, hW⟩ ⟨ω, rfl⟩

/-- The canonical element of `End W ⊗ O` of a module `W` of the class: its entry at a linear
form `ω` on `End W` is the matrix coefficient `ω ∘ ρ_W`.

See more: jordan-quantum-d-modules p.7 -/
def canonicalElement (W : FDRep k U) (hW : 𝓡.category W) :
    Module.End k W.V ⊗[k] 𝓡.coefficientSpace :=
  (𝓡.coefficient W hW).lTensor _ (_root_.coevaluation k (Module.End k W.V) 1)

/-- Rosso's map `O → U`, `f ↦ (f ⊗ id)(R₂₁ R)`: a linear map that takes the canonical element of
every module `V` of the class to an element of `End V ⊗ U` which acts as `R₂₁ R` on `V ⊗ W`, for
every module `W` of the class.

See more: bzbj-integrating-quantum-groups p.43
Convention: H° is the span O of the matrix coefficients of the modules of the class. R lies in a completion, so the values are described by their action on the class, which determines them if the class separates the elements of U. -/
def IsRossoMap (e : 𝓡.coefficientSpace →ₗ[k] U) : Prop :=
  ∀ (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W),
    actOn k V.V U W.ρ (e.lTensor _ (𝓡.canonicalElement V hV)) =
      (𝓡.rMatrixSwap V W hV hW : Module.End k (V.V ⊗[k] W.V)) *
        (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V))

/-- `U` is factorizable for the ribbon structure: Rosso's map `O → U`, `f ↦ (f ⊗ id)(R₂₁ R)`, exists
and is injective, and the modules of the class see as much of `U` as all modules do: what acts as
zero on them acts as zero on every finite-dimensional module.

For a finite-dimensional `U` the second condition says that `O` is the whole dual of `U`.

See more: bzbj-integrating-quantum-groups p.43
Convention: H° is the span O of the matrix coefficients of the modules of the class, on which R acts. The class may be smaller than all finite-dimensional modules (type 1 for U_t), but must see as much of U as they do. R₂₁ R is seen by its action, so injective means that f ≠ 0 gives an element that acts on the class. -/
def IsFactorizable : Prop :=
  (∀ x : U, (∀ W : FDRep k U, 𝓡.category W → W.ρ x = 0) → ∀ W : FDRep k U, W.ρ x = 0) ∧
    ∃ e : 𝓡.coefficientSpace →ₗ[k] U, 𝓡.IsRossoMap e ∧
      ∀ f, (∀ W : FDRep k U, 𝓡.category W → W.ρ (e f) = 0) → f = 0

end RibbonCompletion

end Hopf

end
