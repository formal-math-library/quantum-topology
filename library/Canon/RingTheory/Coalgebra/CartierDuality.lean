import Canon.RingTheory.Bialgebra.Basic
import Mathlib.Algebra.Category.CoalgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
import Mathlib.Topology.Algebra.Algebra

open CategoryTheory Coalgebra TensorProduct WithConv

universe u v

variable (A : Type u) [CommRing A]

namespace Module

/-- A *pseudobasis* of a topological `A`-module `M` indexed by `I`: an isomorphism
`M ≅ ∏_{i∈I} A·mᵢ`, recorded by its coordinates, such that the topology of `M` is the product
topology of the discrete ring `A` (basic opens: preimages of points of `∏_{i∈K} A·mᵢ`, `K` finite).
See more: Hazewinkel, *Formal groups and applications*, (37.2.1), The category Mod^T_A, p. 490.
Catalogue: ht-def-the-category-mod-t-a-of-topological-a-modules-and-pseudobase. -/
structure Pseudobasis (I : Type*) (M : Type*) [AddCommGroup M] [Module A M]
    [TopologicalSpace M] where
  /-- The coordinates `m ↦ (aᵢ)ᵢ` of `m = Σᵢ aᵢ mᵢ`. -/
  equivFun : M ≃ₗ[A] (I → A)
  /-- The topology of `M` is the product topology of the discrete `A`. -/
  eq_induced : ‹TopologicalSpace M› =
    .induced equivFun (@Pi.topologicalSpace I (fun _ ↦ A) fun _ ↦ ⊥)

variable {A} {I M : Type*} [AddCommGroup M] [Module A M] [TopologicalSpace M]

/-- The pseudobasis vector `mᵢ`, whose coordinates are `1` at `i` and `0` elsewhere.
See more: Hazewinkel, *Formal groups and applications*, (37.2.1), The category Mod^T_A, p. 490.
Catalogue: ht-def-the-category-mod-t-a-of-topological-a-modules-and-pseudobase. -/
def Pseudobasis.vec [DecidableEq I] (b : Pseudobasis A I M) (i : I) : M :=
  b.equivFun.symm (Pi.single i 1)

/-- The truncation `I_K = {Σᵢ aᵢ mᵢ | aᵢ = 0 for all i ∈ K}` of a pseudobasis.
See more: Hazewinkel, *Formal groups and applications*, (37.2.4), The category AIT_A, p. 490.
Catalogue: ht-def-the-category-ait-a-of-topological-a-algebras-with-pseudobasi. -/
def Pseudobasis.truncation (b : Pseudobasis A I M) (K : Set I) : Submodule A M :=
  (Submodule.pi K fun _ ↦ ⊥).comap b.equivFun.toLinearMap

end Module

/-- A topological `A`-algebra `R` is an object of `AIT_A`: it has a pseudobasis `{rᵢ}` and a
directed set `𝒦` of finite subsets of `I` such that (i) every `I_K`, `K ∈ 𝒦`, is an ideal and
(ii) the `I_K`, `K ∈ 𝒦`, form a basis of neighbourhoods of `0`.
See more: Hazewinkel, *Formal groups and applications*, (37.2.4), The category AIT_A, p. 490.
Catalogue: ht-def-the-category-ait-a-of-topological-a-algebras-with-pseudobasi. -/
def Algebra.HasPseudobasisIdeals (R : Type v) [CommRing R] [Algebra A R] [TopologicalSpace R] :
    Prop :=
  ∃ (I : Type v) (b : Module.Pseudobasis A I R) (𝒦 : Set (Set I)), (∀ K ∈ 𝒦, K.Finite) ∧
    DirectedOn (· ⊆ ·) 𝒦 ∧ (∀ K ∈ 𝒦, ∀ r s : R, s ∈ b.truncation K → r * s ∈ b.truncation K) ∧
    (nhds (0 : R)).HasBasis (· ∈ 𝒦) fun K ↦ (b.truncation K : Set R)

/-- The category `AIT_A`: commutative topological `A`-algebras satisfying (37.2.4).
See more: Hazewinkel, *Formal groups and applications*, (37.2.4), The category AIT_A, p. 490.
Catalogue: ht-def-the-category-ait-a-of-topological-a-algebras-with-pseudobasi. -/
structure PseudobasisAlgCat where
  /-- The underlying type. -/
  carrier : Type v
  [commRing : CommRing carrier]
  [algebra : Algebra A carrier]
  [topologicalSpace : TopologicalSpace carrier]
  [isTopologicalRing : IsTopologicalRing carrier]
  hasPseudobasisIdeals : Algebra.HasPseudobasisIdeals A carrier

namespace PseudobasisAlgCat

attribute [instance] commRing algebra topologicalSpace isTopologicalRing

/-- An object of `AIT_A` as a type.
See more: Hazewinkel, *Formal groups and applications*, (37.2.4), The category AIT_A, p. 490.
Catalogue: ht-def-the-category-ait-a-of-topological-a-algebras-with-pseudobasi. -/
instance : CoeSort (PseudobasisAlgCat.{u, v} A) (Type v) := ⟨carrier⟩

/-- Morphisms of `AIT_A` are continuous `A`-algebra homomorphisms.
See more: Hazewinkel, *Formal groups and applications*, (37.2.4), The category AIT_A, p. 490.
Catalogue: ht-def-the-category-ait-a-of-topological-a-algebras-with-pseudobasi. -/
instance : Category (PseudobasisAlgCat.{u, v} A) where
  Hom R S := R →A[A] S
  id R := ContinuousAlgHom.id A R
  comp f g := g.comp f
  id_comp := ContinuousAlgHom.comp_id
  comp_id := ContinuousAlgHom.id_comp
  assoc _ _ _ := rfl

end PseudobasisAlgCat

/-- A coalgebra `U` is an object of `Clg_A`: it is cocommutative, free on a basis `{uᵢ}`, and a
directed set `𝒦` of finite subsets covering `I` has every `Σ_{i∈K} A·uᵢ` a subcoalgebra.
See more: Hazewinkel, *Formal groups and applications*, (37.2.5), The category Clg_A, p. 491.
Catalogue: ht-def-the-category-clg-a-of-cocommutative-coalgebras-with-a-direct. -/
def Coalgebra.HasFiniteSubcoalgebraBasis (U : Type v) [AddCommGroup U] [Module A U]
    [Coalgebra A U] : Prop :=
  IsCocomm A U ∧ ∃ (I : Type v) (u : Module.Basis I A U) (𝒦 : Set (Set I)),
    (∀ K ∈ 𝒦, K.Finite) ∧ DirectedOn (· ⊆ ·) 𝒦 ∧ ⋃₀ 𝒦 = Set.univ ∧ ∀ K ∈ 𝒦,
      (Submodule.span A (u '' K)).map (comul (R := A)) ≤ LinearMap.range
        (_root_.TensorProduct.map (Submodule.span A (u '' K)).subtype
          (Submodule.span A (u '' K)).subtype)

/-- The category `Clg_A`: the full subcategory of coalgebras satisfying (37.2.5), with all
coalgebra morphisms.
See more: Hazewinkel, *Formal groups and applications*, (37.2.5), The category Clg_A, p. 491.
Catalogue: ht-def-the-category-clg-a-of-cocommutative-coalgebras-with-a-direct. -/
abbrev FiniteSubcoalgebraCoalgCat : Type _ :=
  ObjectProperty.FullSubcategory fun U : CoalgCat.{v} A ↦ Coalgebra.HasFiniteSubcoalgebraBasis A U

namespace Coalgebra

variable {A} (U : Type v) [AddCommGroup U] [Module A U] [Coalgebra A U]

/-- The topology of `D(U) = Mod_A(U, A)`: pointwise convergence into the discrete `A`, whose
basic neighbourhoods of `0` are the `M_κ = {f | f(uᵢ) = 0, i ∈ κ}`, `κ` finite.
See more: Hazewinkel, *Formal groups and applications*, (37.2.6), Cartier duality, p. 491.
Catalogue: ht-con-cartier-duality. -/
@[instance_reducible]
def cartierDualTopology : TopologicalSpace (WithConv (U →ₗ[A] A)) :=
  .induced (fun f u ↦ f u) (@Pi.topologicalSpace U (fun _ ↦ A) fun _ ↦ ⊥)

variable {U} {V : Type*} [AddCommGroup V] [Module A V] [Coalgebra A V]

/-- `D(ψ) : D(V) → D(U)`, `f ↦ f ∘ ψ`, for a coalgebra morphism `ψ : U → V`, an algebra map of
convolution algebras.
See more: Hazewinkel, *Formal groups and applications*, (37.2.6), Cartier duality, p. 491.
Catalogue: ht-con-cartier-duality. -/
noncomputable def cartierDualMap (ψ : U →ₗc[A] V) :
    WithConv (V →ₗ[A] A) →ₐ[A] WithConv (U →ₗ[A] A) :=
  AlgHom.ofLinearMap ((WithConv.linearEquiv A _).symm.toLinearMap ∘ₗ
      LinearMap.lcomp A A ψ.toLinearMap ∘ₗ (WithConv.linearEquiv A _).toLinearMap)
    (WithConv.ext <| LinearMap.ext fun u ↦ by
      simp only [CoalgHom.toLinearMap_eq_coe, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, linearEquiv_apply, symm_linearEquiv_apply, LinearMap.lcomp_apply,
        LinearMap.coe_coe, LinearMap.convOne_apply, Algebra.algebraMap_self,
        CoalgHomClass.counit_comp_apply, RingHom.id_apply])
    fun f g ↦ congrArg toConv (LinearMap.convMul_comp_coalgHom_distrib f g ψ)

end Coalgebra

/-- The category `Mod^T_A`: topological `A`-modules admitting a pseudobasis, with continuous
`A`-linear maps (the full subcategory of `TopModuleCat A`, `A` discrete).
See more: Hazewinkel, *Formal groups and applications*, (37.2.1), The category Mod^T_A, p. 490.
Catalogue: ht-def-the-category-mod-t-a-of-topological-a-modules-and-pseudobase. -/
abbrev PseudobasisModuleCat (A : Type u) [CommRing A] [TopologicalSpace A] [DiscreteTopology A] :
    Type _ :=
  ObjectProperty.FullSubcategory fun M : TopModuleCat.{v} A ↦
    ∃ I : Type v, Nonempty (Module.Pseudobasis A I M)

section Dual

variable {A} [TopologicalSpace A] [DiscreteTopology A]

namespace ContinuousLinearMap

variable {R S : Type*} [CommRing R] [Algebra A R] [TopologicalSpace R]
  [CommRing S] [Algebra A S] [TopologicalSpace S]

/-- The pairing `⟨f ⊗ g, r ⊗ s⟩ = f(r) g(s)` of `D^T(R) ⊗ D^T(R)` with `R ⊗ R`.
See more: Hazewinkel, *Formal groups and applications*, (37.2.6), Cartier duality, p. 491.
Catalogue: ht-con-cartier-duality. -/
noncomputable def cartierPairing (r s : R) : (R →L[A] A) ⊗[A] (R →L[A] A) →ₗ[A] A :=
  TensorProduct.lift ((LinearMap.mul A A).compl₁₂ (LinearMap.applyₗ r ∘ₗ coeLM A)
    (LinearMap.applyₗ s ∘ₗ coeLM A))

/-- The counit `ε : D^T(R) → A`, `f ↦ f(1)`, the transpose of the unit `A → R`.
See more: Hazewinkel, *Formal groups and applications*, (37.2.6), Cartier duality, p. 491.
Catalogue: ht-con-cartier-duality. -/
noncomputable def cartierDualCounit : (R →L[A] A) →ₗ[A] A := LinearMap.applyₗ 1 ∘ₗ coeLM A

variable (A R) in
/-- A comultiplication `μ : D^T(R) → D^T(R) ⊗ D^T(R)` of the topological dual `D^T(R)`, the
transpose of the multiplication: `⟨μ f, r ⊗ s⟩ = f(r s)`.
See more: Hazewinkel, *Formal groups and applications*, (37.2.6), Cartier duality, p. 491.
Catalogue: ht-con-cartier-duality. -/
structure CartierDualComul where
  /-- The comultiplication `μ`. -/
  comul : (R →L[A] A) →ₗ[A] (R →L[A] A) ⊗[A] (R →L[A] A)
  /-- `μ` is the transpose of the multiplication of `R`. -/
  cartierPairing_comul : ∀ (f : R →L[A] A) (r s : R), cartierPairing r s (comul f) = f (r * s)

/-- `D^T(φ) : D^T(S) → D^T(R)`, `f ↦ f ∘ φ`, for a continuous algebra map `φ : R → S`.
See more: Hazewinkel, *Formal groups and applications*, (37.2.6), Cartier duality, p. 491.
Catalogue: ht-con-cartier-duality. -/
def cartierDualMap (φ : R →A[A] S) : (S →L[A] A) →ₗ[A] (R →L[A] A) where
  toFun f := f.comp φ.toContinuousLinearMap
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

end ContinuousLinearMap

end Dual
