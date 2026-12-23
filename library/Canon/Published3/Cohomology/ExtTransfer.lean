import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# The transfer between Ext groups

Let `P` be a subgroup of finite index in a group `G`. Every representation `N` of `G` receives a map
from the representation coinduced from `P`, which sends `φ` to the sum of the `s φ(s⁻¹)` over
representatives `s` of the left cosets of `P`. With Shapiro's lemma this gives the transfer
`Ext_P(M, N) → Ext_G(M, N)`. The same construction works for every functor `F` with an exact right
adjoint `G` and a natural map `G F N → N`, for instance for the restriction of modules to a
subalgebra with a relative trace.

## Main definition

* `Published3.extTransfer`: the transfer `Ext^n(F M, F N) → Ext^n(M, N)`.
-/

open CategoryTheory Abelian Limits

namespace Published3

universe w w' v v' u u'

variable (k : Type*) [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [HasExt.{w'} D]
  {F : C ⥤ D} {G : D ⥤ C} [G.Additive] [G.Linear k] [PreservesFiniteColimits G]

/-- The **transfer** or **corestriction** `Ext^n(F M, F N) → Ext^n(M, N)` for a functor `F` with an
exact right adjoint `G` and a natural map `τ : G F N → N`. A class is mapped to
`Ext^n(M, G F N)`, by `G` and the unit `M → G F M`, and from there to `Ext^n(M, N)` by `τ`.

When `F` is exact the first step is the isomorphism of Shapiro's lemma. The transfer of a subgroup
of finite index is the case where `F` is the restriction to the subgroup, `G` the coinduction, and
`τ` the map `φ ↦ ∑ s φ(s⁻¹)`, the sum being over representatives of the left cosets.

Original citation: Milne (2020), Class Field Theory, p.79.
See more: Snowden, Math 776: Group cohomology, §6; Löh, Group Cohomology & Bounded Cohomology
Convention: `M` is arbitrary, where a standard treatment has the trivial module and so the cohomology groups of `N`, and `τ` is any natural map in place of the sum over the cosets; there are no signs. -/
noncomputable def extTransfer (adj : F ⊣ G) (τ : F ⋙ G ⟶ 𝟭 C) (M N : C) (n : ℕ) :
    Ext.{w'} (F.obj M) (F.obj N) n →ₗ[k] Ext.{w} M N n :=
  have := adj.rightAdjoint_preservesLimits
  (Ext.mk₀ (τ.app N)).postcompOfLinear k M (add_zero n) ∘ₗ
    (Ext.mk₀ (adj.unit.app M)).precompOfLinear k _ (zero_add n) ∘ₗ G.mapExtLinearMap k _ _ n

end Published3
