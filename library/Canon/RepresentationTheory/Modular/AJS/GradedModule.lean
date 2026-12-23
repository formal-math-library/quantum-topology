import Canon.RepresentationTheory.Modular.GradedForm.GradedAlgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

universe w
open CategoryTheory

namespace GradedModule

/-- The shift `M(ν)` of a `Y`-graded module in the convention of AJS: `M(ν)_μ = M_{μ-ν}`, so that
`Hom_A(M,N)_μ = Hom^0_A(M(μ),N) = Hom^0_A(M,N(-μ))`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §E.1, formulas (1)-(3).
Catalogue: rt-def-graded-hom-module. -/
def weightShift {Y M σ : Type*} [AddCommGroup Y] [SetLike σ M] (ℳ : Y → σ) (ν : Y) : Y → σ :=
  fun μ => ℳ (μ - ν)

section Hom

variable {Y R A M N : Type*} [AddCommGroup Y] [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- `Hom_A(M,N)_μ`: the `A`-linear maps `φ` with `φ(M_ν) ⊆ N_{ν+μ}` for all `ν`, an `R`-submodule;
`μ = 0` gives `Hom^0_A(M,N)`, the morphisms of `Y`-graded modules.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §E.1, formulas (1)-(3).
Catalogue: rt-def-graded-hom-module. -/
def homWeight (ℳ : Y → Submodule R M) (𝒩 : Y → Submodule R N) (μ : Y) :
    Submodule R (M →ₗ[A] N) where
  carrier := {f | ∀ ν, ∀ m ∈ ℳ ν, f m ∈ 𝒩 (ν + μ)}
  add_mem' hf hg ν m hm := add_mem (hf ν m hm) (hg ν m hm)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' c _ hf ν m hm := Submodule.smul_mem _ c (hf ν m hm)

/-- `Hom^•_A(M,N) = Σ_μ Hom_A(M,N)_μ ⊆ Hom_A(M,N)`, the sum of the homogeneous maps; it embeds in
`∏_μ Hom^0_A(M,N(-μ))` and is all of `Hom_A(M,N)` when `M` is finitely generated.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §E.1, formulas (1)-(3).
Catalogue: rt-def-graded-hom-module. -/
def gradedHom (ℳ : Y → Submodule R M) (𝒩 : Y → Submodule R N) : Submodule R (M →ₗ[A] N) :=
  ⨆ μ, homWeight ℳ 𝒩 μ

end Hom

section Completion

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (ℳ : ℤ → Submodule R M)

/-- The filtration piece `∏_{i≥j} M_i ⊆ ∏_{i∈ℤ} M_i` defining the topology of a `ℤ`-graded module.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §E.7.
Catalogue: rt-con-completion-z-graded-module-respect-grading-filtration. -/
def completionFiltration (j : ℤ) : Submodule R ((i : ℤ) → ℳ i) where
  carrier := {m | ∀ i < j, m i = 0}
  add_mem' ha hb i hi := by rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c _ hm i hi := by rw [Pi.smul_apply, hm i hi, smul_zero]

/-- The completion `M̂ = ⋃_j ∏_{i≥j} M_i ⊆ ∏_i M_i` (the filtration decreases, so the union is the
supremum): the families `Σ m_i` with `m_i = 0` for `i ≪ 0`; for `M = ⊕_{i≥r} M_i`, `∏_{i≥r} M_i`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §E.7.
Catalogue: rt-con-completion-z-graded-module-respect-grading-filtration. -/
def completion : Submodule R ((i : ℤ) → ℳ i) :=
  ⨆ j, completionFiltration ℳ j

end Completion

end GradedModule

/-- `mod^{C,fg}(U)`: finitely generated `U`-modules `M` with a `C`-action, i.e. an `X`-grading
`M = ⊕_ν M_ν`, such that `U → End(M)` is `C`-equivariant: `U_α M_ν ⊆ M_{α+ν}` for the weight
spaces `𝒰 α` of `C` on `U` (condition (i) only).
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §1.6.6, unnumbered, p. 22.
Catalogue: rt-def-weakly-equivariant-categories-mod-c-fg. -/
structure WeaklyEquivariantModuleCat {k U X : Type*} [CommRing k] [Ring U] [Algebra k U]
    [AddCommGroup X] [DecidableEq X] (𝒰 : X → Submodule k U) where
  /-- The underlying type of `M`. -/
  carrier : Type w
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module U carrier]
  [isModuleBase : Module k carrier]
  [isScalarTower : IsScalarTower k U carrier]
  /-- The weight spaces `M_ν` of the `C`-action. -/
  grading : X → Submodule k carrier
  [decomposition : DirectSum.Decomposition grading]
  /-- Condition (i): `U_α M_ν ⊆ M_{α+ν}`. -/
  [gradedSMul : SetLike.GradedSMul 𝒰 grading]
  [finite : Module.Finite U carrier]

namespace WeaklyEquivariantModuleCat

attribute [instance] isAddCommGroup isModule isModuleBase isScalarTower decomposition gradedSMul
  finite

variable {k U X c : Type*} [CommRing k] [Ring U] [Algebra k U] [AddCommGroup X] [DecidableEq X]
  [AddCommGroup c] [Module k c] {𝒰 : X → Submodule k U}

/-- A morphism: a `U`-linear map with `f(M_ν) ⊆ N_ν` (a `C`-equivariant map).
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §1.6.6, unnumbered, p. 22.
Catalogue: rt-def-weakly-equivariant-categories-mod-c-fg. -/
@[ext] structure Hom (M N : WeaklyEquivariantModuleCat.{w} 𝒰) where
  /-- The underlying `U`-linear map. -/
  hom : M.carrier →ₗ[U] N.carrier
  /-- It commutes with `C`: `f(M_ν) ⊆ N_ν`. -/
  map_grading : ∀ ν, ∀ x ∈ M.grading ν, hom x ∈ N.grading ν

/-- `mod^{C,fg}(U)` is a category.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §1.6.6, unnumbered, p. 22.
Catalogue: rt-def-weakly-equivariant-categories-mod-c-fg. -/
instance category : Category (WeaklyEquivariantModuleCat.{w} 𝒰) where
  Hom M N := Hom M N
  id _ := ⟨LinearMap.id, fun _ _ hx => hx⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun ν x hx => g.map_grading ν _ (f.map_grading ν x hx)⟩

/-- `α_C(x)`: the derivative of the `C`-action, `dν(x)` on `M_ν` (`d` the differential).
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §1.6.6, unnumbered, p. 22.
Catalogue: rt-def-enlarged-equivariant-module-categories-mod-fg. -/
noncomputable def torusDerivative (d : X →+ Module.Dual k c) (M : WeaklyEquivariantModuleCat.{w} 𝒰)
    (x : c) : Module.End k M.carrier :=
  DirectSum.toModule k X M.carrier (fun ν => d ν x • (M.grading ν).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv M.grading).toLinearMap

/-- Condition (ii): `α_g(x) - α_C(x)` is nilpotent for every `x ∈ c`, where `α_g(x) = φ(x) • ·` is
the action through `c → g → U`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §1.6.6, unnumbered, p. 22.
Catalogue: rt-def-enlarged-equivariant-module-categories-mod-fg. -/
def IsNilpotentTwist (φ : c →ₗ[k] U) (d : X →+ Module.Dual k c) :
    ObjectProperty (WeaklyEquivariantModuleCat.{w} 𝒰) := fun M =>
  ∀ x, IsNilpotent (DistribSMul.toLinearMap k M.carrier (φ x) - torusDerivative d M x)

/-- The `X`-grading refines the canonical `X/p`-grading: `c` acts on `M_ν` by `dν` (`α_g = α_C`).
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §1.6.6, unnumbered, p. 22.
Catalogue: rt-def-graded-enhancement-mod-gr. -/
def IsTorusCompatible (φ : c →ₗ[k] U) (d : X →+ Module.Dual k c) :
    ObjectProperty (WeaklyEquivariantModuleCat.{w} 𝒰) := fun M =>
  ∀ ν, ∀ m ∈ M.grading ν, ∀ x, φ x • m = d ν x • m

/-- `mod^{fg}(U, C)`: the objects of `mod^{C,fg}(U)` with `α_g(x) - α_C(x)` nilpotent for all `x`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §1.6.6, unnumbered, p. 22.
Catalogue: rt-def-enlarged-equivariant-module-categories-mod-fg. -/
abbrev _root_.EnlargedEquivariantModuleCat (𝒰 : X → Submodule k U) (φ : c →ₗ[k] U)
    (d : X →+ Module.Dual k c) :=
  (IsNilpotentTwist.{w} (𝒰 := 𝒰) φ d).FullSubcategory

/-- `mod^gr(U)`: finitely generated `U`-modules with an `X`-grading compatible with that of `U`
whose induced `X/p`-grading is the canonical one (`c` acts on `M_ν` by `dν`).
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §1.6.6, unnumbered, p. 22.
Catalogue: rt-def-graded-enhancement-mod-gr. -/
abbrev _root_.GradedEnhancementModuleCat (𝒰 : X → Submodule k U) (φ : c →ₗ[k] U)
    (d : X →+ Module.Dual k c) :=
  (IsTorusCompatible.{w} (𝒰 := 𝒰) φ d).FullSubcategory

end WeaklyEquivariantModuleCat

/-- A `g_k`-`T_k`-module (`(G_1)T`-module) structure on a `g`-module `M`: an `X`-grading (the
`T`-action) with `M` restricted (`x^p` acts as `x^{[p]}`, `p = char k`), root spaces `g_α` mapping
`M_ν` into `M_{α+ν}`, and `h ∈ t = g_0` acting on `M_ν` by `dν(h)`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, Introduction, unnumbered, p. 5.
Catalogue: rt-def-t-module-g-t-module. -/
structure LieModule.RestrictedTorusModule (k g M X : Type*) [CommRing k] [LieRing g]
    [LieAlgebra k g] [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    [AddCommGroup X] [DecidableEq X] (pMap : g → g) (𝔤 : X → Submodule k g)
    (d : X →+ Module.Dual k (𝔤 0)) where
  /-- The weight spaces `M_ν` of the `T`-action. -/
  grading : X → Submodule k M
  /-- `M = ⊕_ν M_ν`. -/
  decomposition : DirectSum.Decomposition grading
  /-- `M` is restricted: `x^p = x^{[p]}` on `M`. -/
  restricted : ∀ x : g, LieModule.toEnd k g M x ^ ringChar k = LieModule.toEnd k g M (pMap x)
  /-- `g_α M_ν ⊆ M_{α+ν}`. -/
  root_mem : ∀ α ν, ∀ x ∈ 𝔤 α, ∀ m ∈ grading ν, ⁅x, m⁆ ∈ grading (α + ν)
  /-- `h ∈ t` acts on `M_ν` by `dν(h)`. -/
  weight : ∀ ν, ∀ m ∈ grading ν, ∀ h : 𝔤 0, ⁅(h : g), m⁆ = d ν h • m
