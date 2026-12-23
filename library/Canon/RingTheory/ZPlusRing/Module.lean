import Canon.RingTheory.ZPlusRing.FrobeniusPerron
import Mathlib.LinearAlgebra.Basis.Prod

noncomputable section

universe u v w v' w'

/-- A Z₊-module over a Z₊-ring `R` with basis `{bᵢ}`: an `A`-module `M` with a fixed `ℤ`-basis
`{m_l}_{l ∈ L}` such that all structure constants `a^k_{il}`, defined by
`bᵢ m_l = ∑ₖ a^k_{il} m_k`, are non-negative integers.
See more: egno-tensor-categories, Definition 3.4.1.
Catalogue: qt-def-z-module. -/
structure ZPlusModule {ι : Type u} {A : Type*} [Ring A] (R : ZPlusRing ι A) (L : Type v)
    (M : Type w) [AddCommGroup M] [Module A M] where
  /-- The Z₊-basis `{m_l}` of `M`. -/
  basis : Module.Basis L ℤ M
  smul_nonneg : ∀ i l k, 0 ≤ basis.repr (R.basis i • basis l) k

namespace ZPlusModule

variable {ι : Type u} {A : Type*} [Ring A] {R : ZPlusRing ι A}
  {L : Type v} {M : Type w} [AddCommGroup M] [Module A M]
  {L' : Type v'} {N : Type w'} [AddCommGroup N] [Module A N]

/-- The direct sum `M ⊕ N` of two Z₊-modules over the same Z₊-ring: the `A`-module `M × N` with
basis the disjoint union `{(m_l, 0)}_{l ∈ L} ∪ {(0, n_k)}_{k ∈ L'}` of the two bases.
See more: egno-tensor-categories, §3.4, unnumbered (following Definition 3.4.1).
Catalogue: qt-con-direct-sum-of-z-modules. -/
def prod (P : ZPlusModule R L M) (Q : ZPlusModule R L' N) : ZPlusModule R (L ⊕ L') (M × N) where
  basis := P.basis.prod Q.basis
  smul_nonneg i l k := by
    rcases l with l | l <;> rcases k with k | k <;>
      simp only [Module.Basis.prod_apply, LinearMap.coe_inl, LinearMap.coe_inr, Sum.elim_inl,
        Sum.elim_inr, Function.comp_apply, Prod.smul_mk, smul_zero, Module.Basis.prod_repr_inl,
        Module.Basis.prod_repr_inr, map_zero, Finsupp.coe_zero, Pi.zero_apply, le_refl,
        P.smul_nonneg, Q.smul_nonneg]

/-- An isomorphism of Z₊-modules `P ≅ Q`: an `A`-linear isomorphism `M ≃ N` together with a
bijection of the index sets `L ≃ L'` such that the isomorphism sends `m_l` to `n_{σ l}`.
See more: egno-tensor-categories, §3.4, unnumbered (following Definition 3.4.1).
Catalogue: qt-def-indecomposable-z-module. -/
structure Equiv (P : ZPlusModule R L M) (Q : ZPlusModule R L' N) where
  /-- The underlying `A`-linear isomorphism. -/
  toLinearEquiv : M ≃ₗ[A] N
  /-- The bijection of the bases. -/
  indexEquiv : L ≃ L'
  map_basis : ∀ l, toLinearEquiv (P.basis l) = Q.basis (indexEquiv l)

/-- A Z₊-module is indecomposable if its basis is nonempty and it is not a nontrivial direct sum
of Z₊-modules: whenever `P ≅ P₁ ⊕ P₂`, one of `P₁`, `P₂` has empty basis.
See more: egno-tensor-categories, §3.4, unnumbered (following Definition 3.4.1).
Catalogue: qt-def-indecomposable-z-module. -/
def IsIndecomposable (P : ZPlusModule R L M) : Prop :=
  Nonempty L ∧ ∀ (L₁ L₂ : Type v) (M₁ M₂ : Type w) [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] (P₁ : ZPlusModule R L₁ M₁) (P₂ : ZPlusModule R L₂ M₂),
    P.Equiv (P₁.prod P₂) → IsEmpty L₁ ∨ IsEmpty L₂

/-- A set `S` of basis indices spans a Z₊-submodule: the `ℤ`-span of `{m_l}_{l ∈ S}` is closed
under the action of `A`, hence is an `A`-submodule.
See more: egno-tensor-categories, Definition 3.4.2.
Catalogue: qt-def-irreducible-z-module. -/
def IsZPlusSubmodule (P : ZPlusModule R L M) (S : Set L) : Prop :=
  ∀ (a : A) (x : M), x ∈ Submodule.span ℤ (P.basis '' S) →
    a • x ∈ Submodule.span ℤ (P.basis '' S)

/-- A Z₊-module is irreducible if its basis is nonempty and it has no nontrivial proper
Z₊-submodules: the `ℤ`-span of a nonempty proper subset of the basis is never an
`A`-submodule.
See more: egno-tensor-categories, Definition 3.4.2.
Catalogue: qt-def-irreducible-z-module. -/
def IsIrreducible (P : ZPlusModule R L M) : Prop :=
  Nonempty L ∧ ∀ S : Set L, P.IsZPlusSubmodule S → S = ∅ ∨ S = Set.univ

end ZPlusModule

end
