import Canon.RepresentationTheory.Smooth.Admissible
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.Topology.Algebra.ContinuousMonoidHom

open CategoryTheory MonoidalCategory TensorProduct

/-- An l-group (locally profinite group): a Hausdorff topological group in which every
neighbourhood of the identity contains a compact open subgroup.
See more: bernstein-zelevinsky-induced, 1.1.
See more: clay-harmonic-analysis-trace-formula, §2.2, unnumbered.
Catalogue: nt-def-locally-profinite-group. -/
class IsLocallyProfiniteGroup (G : Type*) [Group G] [TopologicalSpace G] : Prop
    extends IsTopologicalGroup G, T2Space G where
  /-- Every neighbourhood of `1` contains a compact open subgroup. -/
  exists_compact_open_subgroup_subset : ∀ U ∈ nhds (1 : G), ∃ K : Subgroup G,
    IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧ (K : Set G) ⊆ U

namespace Representation

section Smooth

variable {k G V : Type*} [CommSemiring k] [Group G] [TopologicalSpace G] [AddCommMonoid V]
  [Module k V] (ρ : Representation k G V)

/-- `E_alg`: the vectors of `E` whose stabiliser is open, i.e. fixed by some open subgroup.
See more: bernstein-zelevinsky-induced, 1.2.
Catalogue: nt-def-space-of-smooth-vectors. -/
def smoothSubmodule : Submodule k V where
  carrier := {v | ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ g ∈ K, ρ g v = v}
  zero_mem' := ⟨⊤, isOpen_univ, fun _ _ => map_zero _⟩
  add_mem' := fun ⟨K, hK, hv⟩ ⟨L, hL, hw⟩ =>
    ⟨K ⊓ L, hK.inter hL, fun g hg => by rw [map_add, hv g hg.1, hw g hg.2]⟩
  smul_mem' c _ := fun ⟨K, hK, hv⟩ => ⟨K, hK, fun g hg => by rw [map_smul, hv g hg]⟩

/-- The algebraic part `π_alg = (π|_{E_alg}, G, E_alg)`: `E_alg` is `G`-stable because `π(h)v` is
fixed by the open subgroup `hKh⁻¹` when `v` is fixed by `K`.
See more: bernstein-zelevinsky-induced, 1.2.
Catalogue: nt-def-space-of-smooth-vectors. -/
def smoothPart [ContinuousMul G] : Representation k G ρ.smoothSubmodule :=
  Representation.subrepresentation ρ ρ.smoothSubmodule fun h v ⟨K, hK, hv⟩ =>
    ⟨K.comap (MulAut.conj h⁻¹).toMonoidHom,
      hK.preimage (show Continuous fun g : G => h⁻¹ * g * h⁻¹⁻¹ by fun_prop),
      fun g hg => by
        have hg' : h⁻¹ * g * h⁻¹⁻¹ ∈ K := hg
        have e : g * h = h * (h⁻¹ * g * h⁻¹⁻¹) := by group
        rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hv _ hg']⟩

/-- The contragredient `π̃ = (π*)_alg`: the smooth part of the dual `⟨π*(g)ξ*, ξ⟩ = ⟨ξ*, π(g⁻¹)ξ⟩`
on all linear forms, acting on `Ẽ = (E*)_alg`.
See more: bernstein-zelevinsky-induced, 1.4.
See more: casselman-admissible-representations, §2.1, unnumbered, pp. 21-22.
See more: getz-hahn, Definition 8.1.
Catalogue: nt-def-contragredient-smooth-dual-representation. -/
def smoothContragredient [ContinuousMul G] : Representation k G (dual ρ).smoothSubmodule :=
  smoothPart (dual ρ)

end Smooth

/-- The external tensor product `ρ₁ ⊠ ρ₂ : (g₁, g₂) ↦ ρ₁(g₁) ⊗ ρ₂(g₂)` of representations of `G₁`
and `G₂`, a representation of `G₁ × G₂` on `V₁ ⊗ V₂`.
See more: bernstein-zelevinsky-induced, 1.6.
See more: webb-finite-group-rep-theory, §4.1, unnumbered (construction preceding Theorem 4.1.2).
Catalogue: nt-def-external-tensor-product-of-representations. -/
noncomputable def extTensor {k G₁ G₂ V₁ V₂ : Type*} [CommSemiring k] [Monoid G₁] [Monoid G₂]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    (ρ₁ : Representation k G₁ V₁) (ρ₂ : Representation k G₂ V₂) :
    Representation k (G₁ × G₂) (V₁ ⊗[k] V₂) :=
  Representation.tprod (ρ₁.comp (MonoidHom.fst G₁ G₂)) (ρ₂.comp (MonoidHom.snd G₁ G₂))

end Representation

/-- `Alg G`: the category of smooth (algebraic) complex representations of `G`, the full
subcategory of `Rep ℂ G` on the objects with every stabiliser open.
See more: bernstein-zelevinsky-induced, 1.2.
Catalogue: nt-def-category-alg-g-of-algebraic-representations-irr-g. -/
abbrev SmoothRep (G : Type*) [Group G] [TopologicalSpace G] :=
  ObjectProperty.FullSubcategory fun X : Rep.{0} ℂ G => X.ρ.IsSmooth

namespace SmoothRep

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- `Irr G`: the full subcategory of `Alg G` on the irreducible representations.
See more: bernstein-zelevinsky-induced, 1.2.
Catalogue: nt-def-category-alg-g-of-algebraic-representations-irr-g. -/
abbrev Irr :=
  ObjectProperty.FullSubcategory fun X : SmoothRep G => X.obj.ρ.IsIrreducible

/-- `Irr G` as a set: the isomorphism classes of irreducible smooth representations.
See more: bernstein-zelevinsky-induced, 1.2.
Catalogue: nt-def-category-alg-g-of-algebraic-representations-irr-g. -/
def IrrClasses :=
  Quotient (isIsomorphicSetoid (Irr G))

/-- The transport functor `α : Alg M ⥤ Alg N` of an isomorphism of topological groups
`α : M ≃ₜ* N`, `(αρ)(n) = ρ(α⁻¹(n))`; a vector fixed by `K` is fixed by the open `α(K)`.
See more: bernstein-zelevinsky-induced, 1.7.
Catalogue: nt-def-transport-of-representations-along-an-isomorphism-of-l-group. -/
def transport {M N : Type*} [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
    (α : M ≃ₜ* N) : SmoothRep M ⥤ SmoothRep N :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Rep.resFunctor α.symm.toMulEquiv.toMonoidHom)
    fun X v => by
      obtain ⟨K, hK, hv⟩ := X.property v
      exact ⟨K.comap α.symm.toMulEquiv.toMonoidHom, hK.preimage α.symm.toHomeomorph.continuous,
        fun n hn => hv _ hn⟩

/-- The external tensor product bifunctor `⊠ : Alg G₁ × Alg G₂ ⥤ Alg (G₁ × G₂)`, the tensor
product in `Rep ℂ (G₁ × G₂)` of the restrictions along the projections (`Representation.extTensor`
on objects); a tensor `a ⊗ b` is fixed by the open `K₁ × K₂` when `K_i` fixes each factor.
See more: bernstein-zelevinsky-induced, 1.6.
See more: webb-finite-group-rep-theory, §4.1, unnumbered (construction preceding Theorem 4.1.2).
Catalogue: nt-def-external-tensor-product-of-representations. -/
noncomputable def extTensor (G₁ G₂ : Type*) [Group G₁] [TopologicalSpace G₁] [Group G₂]
    [TopologicalSpace G₂] : SmoothRep G₁ × SmoothRep G₂ ⥤ SmoothRep (G₁ × G₂) :=
  ObjectProperty.lift _ ((ObjectProperty.ι _).prod (ObjectProperty.ι _) ⋙
      (Rep.resFunctor (MonoidHom.fst G₁ G₂)).prod (Rep.resFunctor (MonoidHom.snd G₁ G₂)) ⋙
      tensor (Rep.{0} ℂ (G₁ × G₂)))
    fun X w => by
      induction w using TensorProduct.induction_on with
      | zero => exact ⟨⊤, isOpen_univ, fun _ _ => map_zero _⟩
      | tmul a b =>
        obtain ⟨K, hK, ha⟩ := X.1.property a
        obtain ⟨L, hL, hb⟩ := X.2.property b
        refine ⟨K.prod L, by rw [Subgroup.coe_prod]; exact hK.prod hL, fun g hg => ?_⟩
        change TensorProduct.map (X.1.obj.ρ g.1) (X.2.obj.ρ g.2) (a ⊗ₜ b) = a ⊗ₜ b
        rw [TensorProduct.map_tmul, ha _ hg.1, hb _ hg.2]
      | add x y hx hy =>
        obtain ⟨K, hK, hx⟩ := hx
        obtain ⟨L, hL, hy⟩ := hy
        exact ⟨K ⊓ L, hK.inter hL, fun g hg => by rw [map_add, hx g hg.1, hy g hg.2]⟩

end SmoothRep
