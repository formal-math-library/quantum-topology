/-
The adjoint action in Jordan's algebra of differential operators.
-/
import Canon.Lemmas.Supplements.QuantumDModule.CoadjointMap

/-!
# The adjoint action in `D_U`

On functions on a group `G` the group acts by left and by right translations, and by conjugation.
Jordan's algebra `D_U` contains `U`, which plays the part of the left translations, and the
restricted dual `F` of `U`, the functions.  The adjoint action of `U` on its locally finite part
`U'` yields the co-adjoint map `U' → F ⊗ U'`, `y ↦ ∑ fᵢ ⊗ yᵢ`, and `∂_▷(y) = ∑ fᵢ S(yᵢ)` is the
right translation by `y`, which commutes with `U`.  So `U'` acts on every module over `D_U` by
`ad(x) = x₍₁₎ ∂_▷(x₍₂₎)`.

## Main definitions

* `Supplements.QuantumDModule.coadjoint`: the co-adjoint map `U' → F ⊗ U'`.
* `Supplements.QuantumDModule.functions`: the functions `F ⊆ D_U`.
* `Supplements.QuantumDModule.ofHeisenberg`: the map `F ⊗ U' → D_U`, `f ⊗ y ↦ f S(y)`.
* `Hopf.RibbonCompletion.DiffOp.rightTranslation`: the map `∂_▷ : U' → D_U`.
* `Hopf.RibbonCompletion.DiffOp.adjoint`: the map `ad : U' → D_U`.
-/

universe u v

open Hopf Hopf.RibbonCompletion Hopf.RibbonCompletion.DiffOp TensorProduct

noncomputable section

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators]

namespace Supplements.QuantumDModule

/-- The adjoint action of `U` on `U'` dualises to exactly one map `U' → F ⊗ U'`. -/
theorem existsUnique_coadjointMap :
    ∃! δ : (locallyFinitePart k U).1 →ₗ[k] 𝓡.coefficientSpace ⊗[k] (locallyFinitePart k U).1,
      ∀ (x : U) (y : (locallyFinitePart k U).1), (TensorProduct.lid k (locallyFinitePart k U).1
        ((Module.Dual.eval k U x ∘ₗ 𝓡.coefficientSpace.subtype).rTensor _ (δ y)) : U) =
          Hopf.adjoint k x (y : U) :=
  existsUnique_coadjoint LOperators.hasEnoughModules

/-- The co-adjoint map `U' → F ⊗ U'`, for the space `F` of matrix coefficients: it takes `y` to
`∑ fᵢ ⊗ yᵢ` with `x₍₁₎ y S(x₍₂₎) = ∑ fᵢ(x) yᵢ` for all `x` in `U`. -/
def coadjoint :
    (locallyFinitePart k U).1 →ₗ[k] 𝓡.coefficientSpace ⊗[k] (locallyFinitePart k U).1 :=
  (existsUnique_coadjointMap 𝓡).choose

/-- The functions `F ⊆ D_U`: the linear map that takes the canonical element in `End W ⊗ F` of every
module `W` to the matrix `F_W = (R₂₁)⁻¹ A_W R⁻¹`. -/
def functions : 𝓡.coefficientSpace →ₗ[k] 𝓡.DiffOp :=
  (existsUnique_functions 𝓡).choose

/-- The map `F ⊗ U' → D_U`, `f ⊗ y ↦ f S(y)`, to the Heisenberg double `D_U` of `F` and `U`. -/
def ofHeisenberg : 𝓡.coefficientSpace ⊗[k] (locallyFinitePart k U).1 →ₗ[k] 𝓡.DiffOp :=
  LinearMap.mul' k 𝓡.DiffOp ∘ₗ TensorProduct.map (functions 𝓡) ((ofU 𝓡).toLinearMap ∘ₗ
    HopfAlgebra.antipode k ∘ₗ (locallyFinitePart k U).1.val.toLinearMap)

/-- The co-adjoint map, followed by `f ⊗ y ↦ f S(y)`, preserves the unit and products, and its
values commute with `U`. -/
theorem ofHeisenberg_coadjoint : ofHeisenberg 𝓡 (coadjoint 𝓡 1) = 1 ∧
    (∀ y z, ofHeisenberg 𝓡 (coadjoint 𝓡 (y * z)) =
      ofHeisenberg 𝓡 (coadjoint 𝓡 y) * ofHeisenberg 𝓡 (coadjoint 𝓡 z)) ∧
    ∀ x y, Commute (ofU 𝓡 x) (ofHeisenberg 𝓡 (coadjoint 𝓡 y)) := by
  have hφ := (existsUnique_functions 𝓡).choose_spec.1
  have hδ := (existsUnique_coadjointMap 𝓡).choose_spec.1
  exact ⟨mul_map_coadjoint_one hφ hδ, mul_map_coadjoint_mul hφ hδ, commute_mul_map_coadjoint hφ hδ⟩

end Supplements.QuantumDModule

open Supplements.QuantumDModule

namespace Hopf.RibbonCompletion.DiffOp

/-- The right translations `∂_▷ : U' → D_U`: the value at `y` is `∑ fᵢ S(yᵢ)`, where `∑ fᵢ ⊗ yᵢ` is
the value of the co-adjoint map. -/
def rightTranslation : (locallyFinitePart k U).1 →ₐ[k] 𝓡.DiffOp :=
  AlgHom.ofLinearMap (ofHeisenberg 𝓡 ∘ₗ coadjoint 𝓡) (ofHeisenberg_coadjoint 𝓡).1
    (ofHeisenberg_coadjoint 𝓡).2.1

/-- The adjoint action `ad : U' → D_U` of the locally finite part `U'` of `U` on modules over
Jordan's algebra `D_U`: `ad(x) = x₍₁₎ ∂_▷(x₍₂₎)`. Here `x₍₁₎` is in `U ⊆ D_U`, and
`∂_▷(y) = ∑ fᵢ S(yᵢ)` for the co-adjoint map `U' → F ⊗ U'`, `y ↦ ∑ fᵢ ⊗ yᵢ`, which dualises the
adjoint action: `x₍₁₎ y S(x₍₂₎) = ∑ fᵢ(x) yᵢ` for all `x` in `U`.

See more: jordan-quantum-d-modules p.10
Convention: F ⊗ U' lies in D_U by f ⊗ y ↦ f S(y): by f ⊗ y ↦ f y, as the page reads, ∂_▷ would reverse products for a group algebra, though it is to be a homomorphism. The functions F in D_U are given by the matrices R₂₁⁻¹ A_W R⁻¹. In full: F ⊗ U' lies in D_U by f ⊗ y ↦ f S(y), as the second factor of H(F, U^o) is the opposite algebra of U, which S takes to U; so ∂_▷ preserves products. -/
def adjoint : (locallyFinitePart k U).1 →ₐ[k] 𝓡.DiffOp :=
  (Algebra.TensorProduct.lift (ofU 𝓡) (rightTranslation 𝓡)
    (ofHeisenberg_coadjoint 𝓡).2.2).comp (locallyFinitePart k U).2.1.coact

end Hopf.RibbonCompletion.DiffOp

end
