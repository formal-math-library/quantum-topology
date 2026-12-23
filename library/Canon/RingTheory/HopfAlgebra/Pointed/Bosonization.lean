import Canon.RingTheory.HopfAlgebra.Braided.Basic

noncomputable section

open Coalgebra TensorProduct WithConv

namespace YetterDrinfeldModule

variable {k H R : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring R] [Algebra k R]
  (Y : YetterDrinfeldModule k H R)

/-- The exchange map `h ⊗ s ↦ h₍₁₎.s ⊗ h₍₂₎` of the smash product, `(1 # h)(s # 1) = h₍₁₎.s # h₍₂₎`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.5, unnumbered, eq. (1.17).
See more: egno-tensor-categories, §8.25.1, p. 256, prose.
Catalogue: rt-con-radford-majid-bosonization. -/
def smashSwap : H ⊗[k] R →ₗ[k] R ⊗[k] H :=
  (lift Y.act.toLinearMap).rTensor H ∘ₗ (TensorProduct.assoc k H R H).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k H R).toLinearMap.lTensor H ∘ₗ (TensorProduct.assoc k H H R).toLinearMap ∘ₗ
      (comul (R := k) (A := H)).rTensor R

/-- The multiplication of the bosonization (smash product) `R # H` on `R ⊗ H`,
`(r # h)(s # f) = r (h₍₁₎.s) # h₍₂₎ f`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.5, unnumbered, eq. (1.17).
See more: egno-tensor-categories, §8.25.1, p. 256, prose.
Catalogue: rt-con-radford-majid-bosonization. -/
def smashMul : (R ⊗[k] H) ⊗[k] (R ⊗[k] H) →ₗ[k] R ⊗[k] H :=
  map (LinearMap.mul' k R) (LinearMap.mul' k H) ∘ₗ
    (TensorProduct.assoc k R R (H ⊗[k] H)).symm.toLinearMap ∘ₗ
    ((TensorProduct.assoc k R H H).toLinearMap ∘ₗ Y.smashSwap.rTensor H ∘ₗ
      (TensorProduct.assoc k H R H).symm.toLinearMap).lTensor R ∘ₗ
    (TensorProduct.assoc k R H (R ⊗[k] H)).toLinearMap

/-- The comultiplication of the bosonization `R # H`,
`Δ(r # h) = r⁽¹⁾ # (r⁽²⁾)₍₋₁₎ h₍₁₎ ⊗ (r⁽²⁾)₍₀₎ # h₍₂₎`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.5, unnumbered, eq. (1.17).
See more: egno-tensor-categories, §8.25.1, p. 256, prose.
Catalogue: rt-con-radford-majid-bosonization. -/
def bosonizationComul [Coalgebra k R] : R ⊗[k] H →ₗ[k] (R ⊗[k] H) ⊗[k] (R ⊗[k] H) :=
  ((LinearMap.mul' k H).lTensor R ∘ₗ (TensorProduct.assoc k R H H).toLinearMap).rTensor
      (R ⊗[k] H) ∘ₗ
    (tensorTensorTensorComm k (R ⊗[k] H) R H H).toLinearMap ∘ₗ
    ((TensorProduct.assoc k R H R).symm.toLinearMap ∘ₗ Y.coact.lTensor R).rTensor (H ⊗[k] H) ∘ₗ
    map (comul (R := k) (A := R)) (comul (R := k) (A := H))

/-- The product `x ·_σ y = σ(x₍₋₁₎, y₍₋₁₎) x₍₀₎ y₍₀₎` of the twisted braided Hopf algebra `R_σ`
(the coinvariants of `π : A^{σ_π} → H^σ`, `A = R # H`), for `σ` a convolution-invertible form on
`H`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.4, unnumbered, p. 22, prose, eq. (2.11).
Catalogue: rt-con-twisted-braided-hopf-algebra-r-obtained-twisting-bosonizatio. -/
def cocycleTwistMul (σ : (WithConv (H ⊗[k] H →ₗ[k] k))ˣ) : R ⊗[k] R →ₗ[k] R :=
  (TensorProduct.lid k R).toLinearMap ∘ₗ map σ.val.ofConv (LinearMap.mul' k R) ∘ₗ
    (tensorTensorTensorComm k H R H R).toLinearMap ∘ₗ map Y.coact Y.coact

end YetterDrinfeldModule

namespace BialgHom

variable {k A H : Type*} [CommSemiring k] [Semiring A] [Semiring H] [HopfAlgebra k A]
  [Bialgebra k H]

/-- The map `ϑ : A → A`, `ϑ(a) = a₍₁₎ ι(π(S(a₍₂₎)))`, for bialgebra maps `π : A → H`, `ι : H → A`
(onto `R = A^{co π}` when `πι = id`): the convolution product `id * ιπS`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.5, unnumbered.
Catalogue: rt-con-projection-map-r. -/
def coinvariantsProjection (π : A →ₐc[k] H) (ι : H →ₐc[k] A) : A →ₗ[k] A :=
  (toConv (LinearMap.id : A →ₗ[k] A) *
    toConv ((ι : H →ₗ[k] A) ∘ₗ (π : A →ₗ[k] H) ∘ₗ HopfAlgebra.antipode k)).ofConv

end BialgHom

namespace GradedBialgebra

variable {k G : Type*} [Field k] [Ring G] [HopfAlgebra k G] (𝒢 : ℕ → Submodule k G)
  [GradedBialgebra 𝒢]

/-- The diagram `R = {x ∈ G : (id ⊗ π₀)Δ(x) = x ⊗ 1}` of a graded Hopf algebra `G = ⨁ G(n)`: the
coinvariants of the projection `π₀` onto `G(0)` (for `G = gr A`, the diagram of `A`).
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.15.
Catalogue: rt-def-diagram-pointed-hopf-algebra. -/
def diagram : Submodule k G :=
  LinearMap.eqLocus ((GradedAlgebra.proj 𝒢 0).lTensor G ∘ₗ comul) ((TensorProduct.mk k G G).flip 1)

/-- The degree-one part `V = R(1)` of the diagram, the space carrying the infinitesimal braiding.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.15.
Catalogue: rt-def-infinitesimal-braiding. -/
def diagramDegreeOne : Submodule k G :=
  diagram 𝒢 ⊓ 𝒢 1

/-- The infinitesimal braiding `c(v ⊗ w) = ad(π₀(v₍₁₎))(w) ⊗ v₍₂₎ = v₍₋₁₎·w ⊗ v₍₀₎` on `V = R(1)`,
the Yetter–Drinfeld braiding over `G(0)` (coaction `(π₀ ⊗ id)Δ`, adjoint action), into `G ⊗ G`.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.15.
Catalogue: rt-def-infinitesimal-braiding. -/
def infinitesimalBraiding : diagramDegreeOne 𝒢 ⊗[k] diagramDegreeOne 𝒢 →ₗ[k] G ⊗[k] G :=
  map (lift HopfAlgebra.adjointRepresentation) LinearMap.id ∘ₗ
    (TensorProduct.assoc k G G G).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k G G).toLinearMap.lTensor G ∘ₗ (TensorProduct.assoc k G G G).toLinearMap ∘ₗ
    ((GradedAlgebra.proj 𝒢 0).rTensor G ∘ₗ comul).rTensor G ∘ₗ
    map (diagramDegreeOne 𝒢).subtype (diagramDegreeOne 𝒢).subtype

/-- The rank `dim V` of (the graded Hopf algebra of) a pointed Hopf algebra, `V = R(1) = P(R)`.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.15.
Catalogue: rt-def-rank-pointed-hopf-algebra. -/
def rank : Cardinal :=
  Module.rank k (diagramDegreeOne 𝒢)

end GradedBialgebra

namespace Bialgebra

variable (k A : Type*) [CommSemiring k] [Semiring A] [Bialgebra k A]

/-- A bialgebra `A` is generated in degree one if its group-like and skew-primitive elements
generate it as an algebra (for pointed `A`: `gr A` is generated in degrees `0` and `1`).
See more: andruskiewitsch-schneider-pointed-hopf, §Introduction, unnumbered (p. 3, item (3) of the
classification program).
Catalogue: rt-def-generated-degree-one. -/
def IsGeneratedInDegreeOne : Prop :=
  Algebra.adjoin k ({a : A | IsGroupLikeElem k a} ∪
    ⋃ (g : GroupLike k A) (h : GroupLike k A), (Coalgebra.skewPrimitive k g h : Set A)) = ⊤

end Bialgebra
