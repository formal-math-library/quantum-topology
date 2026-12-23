import Canon.RingTheory.GradedAlgebra.CrossedGroupAlgebra
import Canon.RingTheory.GradedAlgebra.GroupGraded
import Mathlib.LinearAlgebra.Contraction

noncomputable section

open TensorProduct

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}

namespace IsGroupGradedAlgebra

/-- The trace `Tr (f | Lα)` of a `K`-linear endomorphism of a piece `Lα` of a π-algebra, a
projective `K`-module of finite type: the contraction `P* ⊗ P → K` after `End P ≃ P* ⊗ P`,
that is `LinearMap.projectiveTrace K (𝒜 α)`.
See more: turaev-hqft-dimension-2-group-algebras, §7.1, unnumbered
(conditions (i)-(ii), formulas (7.1.a)-(7.1.b)).
Catalogue: qt-def-biangular-algebra. -/
def pieceTrace (h : IsGroupGradedAlgebra 𝒜) (α : π) : Module.End K (𝒜 α) →ₗ[K] K :=
  haveI := h.finite α
  haveI := h.projective α
  LinearMap.projectiveTrace K (𝒜 α)

/-- Left multiplication `μ_ℓ : Lα → Lα` by an element `ℓ ∈ L₁` of the neutral piece of a
π-algebra, as a `K`-linear function of `ℓ`.
See more: turaev-hqft-dimension-2-group-algebras, §7.1, unnumbered
(conditions (i)-(ii), formulas (7.1.a)-(7.1.b)).
Catalogue: qt-def-biangular-algebra. -/
def mulLeftOn (h : IsGroupGradedAlgebra 𝒜) (α : π) : 𝒜 1 →ₗ[K] Module.End K (𝒜 α) where
  toFun ℓ := (LinearMap.mulLeft K (ℓ : L)).restrict fun _ ha => one_mul α ▸ h.mul_mem ℓ.2 ha
  map_add' ℓ ℓ' := LinearMap.ext fun x => Subtype.ext (add_mul (ℓ : L) ℓ' x)
  map_smul' k ℓ := LinearMap.ext fun x => Subtype.ext (smul_mul_assoc k (ℓ : L) x)

/-- The pairing `η : Lα × L_{α⁻¹} → K`, `η (a, b) = Tr (μ_{ab} | L₁)`, of formula (7.1.b).
See more: turaev-hqft-dimension-2-group-algebras, §7.1, unnumbered
(conditions (i)-(ii), formulas (7.1.a)-(7.1.b)).
Catalogue: qt-def-biangular-algebra. -/
def traceForm (h : IsGroupGradedAlgebra 𝒜) (α : π) : 𝒜 α →ₗ[K] 𝒜 α⁻¹ →ₗ[K] K :=
  (LinearMap.mk₂ K (fun (a : 𝒜 α) (b : 𝒜 α⁻¹) =>
      (⟨(a : L) * b, mul_inv_cancel α ▸ h.mul_mem a.2 b.2⟩ : 𝒜 1))
    (fun a a' b => Subtype.ext (add_mul _ _ _)) (fun k a b => Subtype.ext (smul_mul_assoc _ _ _))
    (fun a b b' => Subtype.ext (mul_add _ _ _))
    (fun k a b => Subtype.ext (mul_smul_comm _ _ _))).compr₂
    (h.pieceTrace 1 ∘ₗ h.mulLeftOn 1)

/-- The value of `η`: the trace of left multiplication by `a b` on `L₁`. -/
@[simp]
theorem traceForm_apply (h : IsGroupGradedAlgebra 𝒜) (α : π) (a : 𝒜 α) (b : 𝒜 α⁻¹) :
    h.traceForm α a b =
      h.pieceTrace 1 (h.mulLeftOn 1 ⟨(a : L) * b, mul_inv_cancel α ▸ h.mul_mem a.2 b.2⟩) :=
  rfl

end IsGroupGradedAlgebra

/-- A biangular π-algebra (Turaev): a π-algebra `(L, 𝒜)` such that (7.1.a) for every `ℓ ∈ L₁`
and `α ∈ π`, `Tr (μ_ℓ | Lα) = Tr (μ_ℓ | L₁)`, and (7.1.b) for every `α`, the pairing
`η (a, b) = Tr (μ_{ab} | L₁)` of `Lα` with `L_{α⁻¹}` is non-degenerate (both adjoints
`Lα → (L_{α⁻¹})*`, `L_{α⁻¹} → (Lα)*` are isomorphisms).
See more: turaev-hqft-dimension-2-group-algebras, §7.1, unnumbered
(conditions (i)-(ii), formulas (7.1.a)-(7.1.b)).
Catalogue: qt-def-biangular-algebra. -/
structure IsBiangularAlgebra (𝒜 : π → Submodule K L) : Prop where
  /-- The underlying π-algebra. -/
  toIsGroupGradedAlgebra : IsGroupGradedAlgebra 𝒜
  /-- (7.1.a) `Tr (μ_ℓ | Lα) = Tr (μ_ℓ | L₁)` for `ℓ ∈ L₁`. -/
  trace_eq : ∀ (ℓ : 𝒜 1) (α : π),
    toIsGroupGradedAlgebra.pieceTrace α (toIsGroupGradedAlgebra.mulLeftOn α ℓ) =
      toIsGroupGradedAlgebra.pieceTrace 1 (toIsGroupGradedAlgebra.mulLeftOn 1 ℓ)
  /-- (7.1.b) The pairing `η` of `Lα` with `L_{α⁻¹}` is non-degenerate. -/
  isPerfPair : ∀ α : π, (toIsGroupGradedAlgebra.traceForm α).IsPerfPair

namespace IsBiangularAlgebra

/-- The canonical element `bα = Σᵢ pᵢ ⊗ qᵢ ∈ Lα ⊗ L_{α⁻¹}` of a biangular π-algebra: the copairing
of the non-degenerate form `η`, characterised by `p = Σᵢ η (p, qᵢ) pᵢ` for every `p ∈ Lα`. It is
the image of `id ∈ End Lα ≅ Lα* ⊗ Lα` under `Lα* ≅ L_{α⁻¹}` (`q ↦ η (·, q)` inverted), factors
swapped.
See more: turaev-hqft-dimension-2-group-algebras, §7.1, prose (formula (7.1.c)).
Catalogue: qt-con-canonical-element-b-of-a-biangular-algebra. -/
def canonicalElement (h : IsBiangularAlgebra 𝒜) (α : π) : 𝒜 α ⊗[K] 𝒜 α⁻¹ :=
  haveI := h.toIsGroupGradedAlgebra.finite α
  haveI := h.toIsGroupGradedAlgebra.projective α
  haveI := h.isPerfPair α
  TensorProduct.comm K _ _
    (TensorProduct.map
      ((h.toIsGroupGradedAlgebra.traceForm α).flip.toPerfPair.symm.toLinearMap) LinearMap.id
      ((dualTensorHomEquiv K (𝒜 α) (𝒜 α)).symm LinearMap.id))

/-- The conjugation homomorphism `ψα : L → L`, `ψα (a) = Σᵢ pᵢ a qᵢ` for the canonical element
`bα = Σᵢ pᵢ ⊗ qᵢ`: the image of `bα` under `L ⊗ L → End L`, `p ⊗ q ↦ (a ↦ p a q)`.
See more: turaev-hqft-dimension-2-group-algebras, §7.1, prose.
Catalogue: qt-con-the-conjugation-homomorphism. -/
def conjHom (h : IsBiangularAlgebra 𝒜) (α : π) : L →ₗ[K] L :=
  TensorProduct.lift
    ((LinearMap.llcomp K L L L).compl₁₂ (LinearMap.mul K L) (LinearMap.mul K L).flip)
    (TensorProduct.map (𝒜 α).subtype (𝒜 α⁻¹).subtype (h.canonicalElement α))

/-- The piece `Cα = ψ₁ (Lα) ⊆ L` of the π-center `C = ⊕α Cα` of a biangular π-algebra. The
π-center is the π-algebra `GroupGrading.restrict h.centerPiece` on the subalgebra
`GroupGrading.carrier h.centerPiece`, with the restriction of `η` and the action `α ↦ ψα|_C`;
that these make `C` a crossed π-algebra, the underlying crossed π-algebra of the HQFT of `L`
(§§7.3-7.4), is a theorem, not part of the definition.
See more: turaev-hqft-dimension-2-group-algebras, §7.1, prose.
Catalogue: qt-def-center-of-a-biangular-algebra. -/
def centerPiece (h : IsBiangularAlgebra 𝒜) (α : π) : Submodule K L :=
  (𝒜 α).map (h.conjHom 1)

end IsBiangularAlgebra

namespace GroupGrading

/-- The bracket `[b, b'] = Σᵢⱼ pᵢ p'ⱼ qᵢ q'ⱼ ∈ L` of `b = Σᵢ pᵢ ⊗ qᵢ ∈ Lα ⊗ L_{α⁻¹}` and
`b' = Σⱼ p'ⱼ ⊗ q'ⱼ ∈ Lβ ⊗ L_{β⁻¹}`: multiply `b b'` in the algebra `L ⊗ L` and then the two
factors, `(p p') ⊗ (q q') ↦ p p' q q'`. For a π-algebra it lies in `L_{αβα⁻¹β⁻¹}`.
See more: turaev-hqft-dimension-2-group-algebras, §7.3, prose.
Catalogue: qt-con-the-bracket-b-b-of-two-canonical-tensors. -/
def canonicalBracket (𝒜 : π → Submodule K L) (α β : π) :
    𝒜 α ⊗[K] 𝒜 α⁻¹ →ₗ[K] 𝒜 β ⊗[K] 𝒜 β⁻¹ →ₗ[K] L :=
  ((LinearMap.mul K (L ⊗[K] L)).compr₂ (LinearMap.mul' K L)).compl₁₂
    (TensorProduct.map (𝒜 α).subtype (𝒜 α⁻¹).subtype)
    (TensorProduct.map (𝒜 β).subtype (𝒜 β⁻¹).subtype)

end GroupGrading
