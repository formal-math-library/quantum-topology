import Canon.RingTheory.Coalgebra.Yoneda

open CategoryTheory Coalgebra WithConv

universe u v

namespace AlgHom

variable {R : Type*} [CommSemiring R] (C : Type*) [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {D₁ D₂ : Type*} [Semiring D₁] [Algebra R D₁] [Semiring D₂] [Algebra R D₂]

/-- The map of convolution algebras `Hom_R(C, D₁) → Hom_R(C, D₂)`, `α ↦ γ ∘ α`, induced by an
`R`-algebra map `γ : D₁ → D₂`; it preserves the convolution product and the unit `e ∘ ε`.
See more: Hazewinkel, Formal groups and applications, (37.1.3), The convolution product, p. 487.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Grinberg–Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356, Definition 1.4.1;
Proposition 1.4.3; May, Hopf algebra notes, Construction 3.5.
Catalogue: ht-def-convolution-algebra-hom-c-d-of-a-coalgebra-and-an-algebra. -/
noncomputable def convMap (γ : D₁ →ₐ[R] D₂) :
    WithConv (C →ₗ[R] D₁) →ₐ[R] WithConv (C →ₗ[R] D₂) :=
  AlgHom.ofLinearMap
    { toFun := fun α => toConv (γ.toLinearMap ∘ₗ α.ofConv)
      map_add' := fun α β => WithConv.ext <| LinearMap.ext fun c => by
        simp only [ofConv_add, LinearMap.coe_comp, coe_toLinearMap, Function.comp_apply,
          LinearMap.add_apply, map_add]
      map_smul' := fun r α => WithConv.ext <| LinearMap.ext fun c => by
        simp only [ofConv_smul, LinearMap.coe_comp, coe_toLinearMap, LinearMap.coe_smul,
          Function.comp_apply, Pi.smul_apply, map_smul, RingHom.id_apply, LinearMap.smul_apply] }
    (WithConv.ext <| LinearMap.ext fun c => by
      simp only [LinearMap.convOne_def, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
        coe_toLinearMap, Function.comp_apply, Algebra.linearMap_apply, commutes])
    (fun α β => WithConv.ext (LinearMap.algHom_comp_convMul_distrib γ α β))

/-- Evaluation of `convMap`: `(γ ∘ α) c = γ (α c)`.
See more: Hazewinkel, Formal groups and applications, (37.1.3), The convolution product, p. 487.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Grinberg–Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356, Definition 1.4.1;
Proposition 1.4.3; May, Hopf algebra notes, Construction 3.5.
Catalogue: ht-def-convolution-algebra-hom-c-d-of-a-coalgebra-and-an-algebra. -/
@[simp]
lemma convMap_apply (γ : D₁ →ₐ[R] D₂) (α : WithConv (C →ₗ[R] D₁)) (c : C) :
    convMap C γ α c = γ (α c) := rfl

end AlgHom

namespace CoalgHom

variable {R : Type*} [CommSemiring R] (D : Type*) [Semiring D] [Algebra R D]
  {C₁ C₂ : Type*} [AddCommMonoid C₁] [Module R C₁] [Coalgebra R C₁]
  [AddCommMonoid C₂] [Module R C₂] [Coalgebra R C₂]

/-- The map of convolution algebras `Hom_R(C₂, D) → Hom_R(C₁, D)`, `α ↦ α ∘ δ`, induced by an
`R`-coalgebra map `δ : C₁ → C₂`; it preserves the convolution product and the unit `e ∘ ε`.
See more: Hazewinkel, Formal groups and applications, (37.1.3), The convolution product, p. 487.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Grinberg–Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356, Definition 1.4.1;
Proposition 1.4.3; May, Hopf algebra notes, Construction 3.5.
Catalogue: ht-def-convolution-algebra-hom-c-d-of-a-coalgebra-and-an-algebra. -/
noncomputable def convComap (δ : C₁ →ₗc[R] C₂) :
    WithConv (C₂ →ₗ[R] D) →ₐ[R] WithConv (C₁ →ₗ[R] D) :=
  AlgHom.ofLinearMap
    { toFun := fun α => toConv (α.ofConv ∘ₗ δ.toLinearMap)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (WithConv.ext <| LinearMap.ext fun c => by
      simp only [toLinearMap_eq_coe, LinearMap.convOne_def, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.coe_comp, LinearMap.coe_coe, Function.comp_apply,
        CoalgHomClass.counit_comp_apply, Algebra.linearMap_apply])
    (fun α β => WithConv.ext (LinearMap.convMul_comp_coalgHom_distrib α β δ))

/-- Evaluation of `convComap`: `(α ∘ δ) c = α (δ c)`.
See more: Hazewinkel, Formal groups and applications, (37.1.3), The convolution product, p. 487.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Grinberg–Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356, Definition 1.4.1;
Proposition 1.4.3; May, Hopf algebra notes, Construction 3.5.
Catalogue: ht-def-convolution-algebra-hom-c-d-of-a-coalgebra-and-an-algebra. -/
@[simp]
lemma convComap_apply (δ : C₁ →ₗc[R] C₂) (α : WithConv (C₂ →ₗ[R] D)) (c : C₁) :
    convComap D δ α c = α (δ c) := rfl

end CoalgHom

namespace Coalgebra

variable (K : Type u) [Field K] (C : Type v) [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- The formal spectrum `Spf C^∨` of a `K`-coalgebra `C`, as a functor on finite-dimensional
commutative `K`-algebras: `A` goes to the set of `K`-algebra maps `φ : C^∨ → A` out of the
convolution algebra `C^∨ = Hom_K(C, K)` that are continuous for the linearly compact topology
(some finite-dimensional `V ⊆ C` has `φ` vanishing on every `ψ` with `ψ|_V = 0`), and a map
`A → B` acts by composition.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1.1, unnumbered
(page 7).
Catalogue: ht-con-formal-spectrum-3. -/
noncomputable def formalSpectrum : FDCommAlgCat K ⥤ Type (max u v) where
  obj A := {φ : WithConv (C →ₗ[K] K) →ₐ[K] A.obj //
    ∃ V : Submodule K C, V.FG ∧ ∀ ψ : WithConv (C →ₗ[K] K), (∀ c ∈ V, ψ c = 0) → φ ψ = 0}
  map g := TypeCat.ofHom fun φ => ⟨g.hom.hom.comp φ.1, φ.2.imp fun _ hV =>
    ⟨hV.1, fun ψ hψ => by
      simp only [AlgHom.coe_comp, Function.comp_apply, hV.2 ψ hψ, map_zero]⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Coalgebra
