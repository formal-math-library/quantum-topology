/-
Unital factorization algebras on a set of points.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.Bicategory.LocallyDiscreteSymMon
import Mathlib.CategoryTheory.Monoidal.Widesubcategory

/-!
# Factorization algebras on a set of points

The local data of a unital factorization algebra at distinct points, valued in a symmetric
monoidal bicategory `C`, attach to every finite set `I ⊆ P` of points an object `Z_I` of `C`, to
disjoint `I`, `J` an equivalence `Z_I ⊗ Z_J ≃ Z_{I ∪ J}` and to `I ⊆ J` the insertion of units
`Z_I → Z_J`. All their coherences are those of a symmetric monoidal homomorphism from the category
of finite families of finite subsets of `P`. What happens when points collide is not part of them.

## Main definitions

* `ComplementaryLemmas.FinsetFamily P`: finite families of finite subsets of `P` and disjoint
  inclusions, a symmetric monoidal category; `FinsetFamily.exact`: the disjoint unions.
* `CategoryTheory.Bicategory.UnitalFactorizationAlgebra C P`: a symmetric monoidal homomorphism
  from it to `C` that takes disjoint unions to equivalences.
-/

universe w v u u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

section Families

open MonoidalCategory

/-- A finite family `(I_k)` of finite subsets of `P`. -/
structure FinsetFamily (P : Type u₁) where
  /-- The type of indices. -/
  index : Type
  /-- There are finitely many indices. -/
  [fintype : Fintype index]
  /-- The member `I_k`. -/
  set : index → Finset P

namespace FinsetFamily

variable {P : Type u₁}

instance (F : FinsetFamily P) : Fintype F.index := F.fintype

/-- A *disjoint inclusion* `(I_k) → (J_l)` of finite families: a map `f` of the indices with
`I_k ⊆ J_{f(k)}`, such that the members `I_k` that go into the same `J_l` are pairwise disjoint. -/
@[ext]
structure Hom (F G : FinsetFamily P) where
  /-- The map of the indices. -/
  toFun : F.index → G.index
  subset (k : F.index) : F.set k ⊆ G.set (toFun k)
  disjoint {k l : F.index} (h : toFun k = toFun l) (hkl : k ≠ l) : Disjoint (F.set k) (F.set l)

instance : Category (FinsetFamily P) where
  Hom := Hom
  id _ := ⟨id, fun _ => Finset.Subset.refl _, fun h hkl => absurd h hkl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun k => (f.subset k).trans (g.subset _), fun {k l} h hkl =>
    (em (f.toFun k = f.toFun l)).elim (fun h' => f.disjoint h' hkl) fun h' =>
      (g.disjoint h h').mono (f.subset k) (f.subset l)⟩

@[ext]
theorem hom_ext {F G : FinsetFamily P} {f g : F ⟶ G} (h : ∀ k, f.toFun k = g.toFun k) : f = g :=
  Hom.ext (funext h)

/-- The isomorphism of a bijection of the indices that keeps the members. -/
def isoMk {F G : FinsetFamily P} (e : F.index ≃ G.index) (h : ∀ k, F.set k = G.set (e k)) :
    F ≅ G where
  hom := ⟨e, fun k => (h k).subset, fun h' hkl => absurd (e.injective h') hkl⟩
  inv := ⟨e.symm, fun k => by rw [h, e.apply_symm_apply], fun h' hkl =>
    absurd (e.symm.injective h') hkl⟩
  hom_inv_id := hom_ext e.symm_apply_apply
  inv_hom_id := hom_ext e.apply_symm_apply

variable (P) in
/-- The empty family. -/
abbrev empty : FinsetFamily P := ⟨Empty, Empty.elim⟩

/-- The family with the one member `I`. -/
abbrev single (I : Finset P) : FinsetFamily P := ⟨Unit, fun _ => I⟩

/-- The juxtaposition of two families. -/
abbrev sum (F G : FinsetFamily P) : FinsetFamily P := ⟨F.index ⊕ G.index, Sum.elim F.set G.set⟩

/-- The juxtaposition of two disjoint inclusions. -/
def sumHom {F F' G G' : FinsetFamily P} (f : F ⟶ F') (g : G ⟶ G') : F.sum G ⟶ F'.sum G' where
  toFun := Sum.map f.toFun g.toFun
  subset := by
    rintro (k | k)
    exacts [f.subset k, g.subset k]
  disjoint := by
    rintro (k | k) (l | l) h hkl
    · exact f.disjoint (Sum.inl_injective h) fun h' => hkl (congrArg Sum.inl h')
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact g.disjoint (Sum.inr_injective h) fun h' => hkl (congrArg Sum.inr h')

instance : MonoidalCategoryStruct (FinsetFamily P) where
  tensorObj := sum
  tensorHom := sumHom
  whiskerLeft F _ _ g := sumHom (𝟙 F) g
  whiskerRight f G := sumHom f (𝟙 G)
  tensorUnit := empty P
  associator _ _ _ := isoMk (Equiv.sumAssoc _ _ _) (by rintro ((k | k) | k) <;> rfl)
  leftUnitor _ := isoMk (Equiv.emptySum _ _) (by rintro (k | k); exacts [k.elim, rfl])
  rightUnitor _ := isoMk (Equiv.sumEmpty _ _) (by rintro (k | k); exacts [rfl, k.elim])

/-- Finite families are a monoidal category under juxtaposition, with the empty family as unit. -/
instance : MonoidalCategory (FinsetFamily P) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => by ext (k | k) <;> rfl)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => by ext (k | k) <;> rfl)
    (associator_naturality := fun _ _ _ => by ext ((k | k) | k) <;> rfl)
    (leftUnitor_naturality := fun _ => by ext (k | k); exacts [k.elim, rfl])
    (rightUnitor_naturality := fun _ => by ext (k | k); exacts [rfl, k.elim])
    (pentagon := fun _ _ _ _ => by ext (((k | k) | k) | k) <;> rfl)
    (triangle := fun _ _ => by ext ((k | k) | k); exacts [rfl, k.elim, rfl])

instance : SymmetricCategory (FinsetFamily P) where
  braiding _ _ := isoMk (Equiv.sumComm _ _) (by rintro (k | k) <;> rfl)
  braiding_naturality_right _ _ _ _ := by ext (k | k) <;> rfl
  braiding_naturality_left _ _ := by ext (k | k) <;> rfl
  hexagon_forward _ _ _ := by ext ((k | k) | k) <;> rfl
  hexagon_reverse _ _ _ := by ext (k | (k | k)) <;> rfl
  symmetry _ _ := by ext (k | k) <;> rfl

/-- A disjoint inclusion `(I_k) → (J_l)` is *exact* if every `J_l` is the union of the members
`I_k` that go into it: `J_l = ⊔_{f(k) = l} I_k`, no point is new. -/
def exact (P : Type u₁) : MorphismProperty (FinsetFamily P) := fun F G f =>
  ∀ l, ∀ x ∈ G.set l, ∃ k, f.toFun k = l ∧ x ∈ F.set k

theorem exact_hom {F G : FinsetFamily P} (e : F ≅ G) : exact P e.hom := fun l _ hx =>
  ⟨e.inv.toFun l, congrFun (congrArg Hom.toFun e.inv_hom_id) l, e.inv.subset l hx⟩

instance : (exact P).IsMultiplicative where
  id_mem F := exact_hom (Iso.refl F)
  comp_mem f g hf hg l x hx := by
    obtain ⟨k, rfl, hk⟩ := hg l x hx
    obtain ⟨j, rfl, hj⟩ := hf k x hk
    exact ⟨j, rfl, hj⟩

instance : (exact P).IsStableUnderBraiding where
  toIsMonoidal := .mk' _ fun f g hf hg => by
    rintro (l | l) x hx
    · obtain ⟨k, rfl, hk⟩ := hf l x hx
      exact ⟨Sum.inl k, rfl, hk⟩
    · obtain ⟨k, rfl, hk⟩ := hg l x hx
      exact ⟨Sum.inr k, rfl, hk⟩
  associator_hom_mem _ _ _ := exact_hom (MonoidalCategory.associator _ _ _)
  associator_inv_mem _ _ _ := exact_hom (MonoidalCategory.associator _ _ _).symm
  leftUnitor_hom_mem _ := exact_hom (MonoidalCategory.leftUnitor _)
  leftUnitor_inv_mem _ := exact_hom (MonoidalCategory.leftUnitor _).symm
  rightUnitor_hom_mem _ := exact_hom (MonoidalCategory.rightUnitor _)
  rightUnitor_inv_mem _ := exact_hom (MonoidalCategory.rightUnitor _).symm
  braiding_hom_mem _ _ := exact_hom (β_ _ _)
  braiding_inv_mem _ _ := exact_hom (β_ _ _).symm

instance : (wideSubcategoryInclusion (exact P)).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _ }
  braided _ _ := by ext (k | k) <;> rfl

variable (P) in
/-- The constant functor at the empty family, on finite families and exact maps. -/
def constEmpty : WideSubcategory (exact P) ⥤ FinsetFamily P := (Functor.const _).obj (empty P)

instance : (constEmpty P).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := MonoidalCategory.rightUnitor (empty P)
      μIso_hom_natural_left _ _ := by ext (k | k) <;> exact k.elim
      μIso_hom_natural_right _ _ := by ext (k | k) <;> exact k.elim
      associativity _ _ _ := by ext ((k | k) | k) <;> exact k.elim
      left_unitality _ := by ext (k | k) <;> exact k.elim
      right_unitality _ := by ext (k | k) <;> exact k.elim }
  braided _ _ := by ext (k | k) <;> exact k.elim

variable (P) in
/-- The disjoint inclusions of the empty family, at which every point is new. -/
def fromEmpty : constEmpty P ⟶ wideSubcategoryInclusion (exact P) where
  app _ := ⟨Empty.elim, fun k => k.elim, fun {k} => k.elim⟩
  naturality _ _ _ := by ext k; exact k.elim

instance : NatTrans.IsMonoidal (fromEmpty P) where
  unit := by ext k; exact k.elim
  tensor _ _ := by ext (k | k) <;> exact k.elim

end FinsetFamily

end Families

end ComplementaryLemmas

namespace CategoryTheory.Bicategory

open ComplementaryLemmas LocallyDiscrete

/-- The local data, at finite sets of distinct points, of a *unital factorization algebra* `Z` on a
set `P` of points, valued in the symmetric monoidal bicategory `C`: an algebra in `C` over the
coloured operad of finite subsets of `P` and disjoint inclusions, which takes disjoint unions to
equivalences. In detail, `Z` is a symmetric monoidal homomorphism from the category of finite
families `(I_k)` of finite subsets of `P`, with disjoint inclusions as maps and juxtaposition as
tensor product, to `C`. On families with one member it gives the objects `Z_I` and, for `I ⊆ J`,
the insertion of units `Z_I → Z_J`; the maps `(I, J) → (I ∪ J)` for disjoint `I`, `J` and
`() → (∅)` give the equivalences `Z_I ⊗ Z_J ≃ Z_{I ∪ J}` and `1 ≃ Z_∅`. Their associativity, unit
and symmetry constraints and the coherence between these (the pentagon for four disjoint sets
among them) are those of a symmetric monoidal homomorphism.

See more: ben-zvi-sakellaridis-venkatesh-relative p.433
See more: ben-zvi-sakellaridis-venkatesh-relative p.427
Convention: only finite sets of distinct points of the curve are considered (not how `Z_I` varies with the points, nor what happens when points collide), so `P` is a mere set; `C` is a bicategory where the source has a symmetric monoidal ∞-category. -/
structure UnitalFactorizationAlgebra (C : SymMonBicat.{w, v, u}) (P : Type u₁) where
  /-- The symmetric monoidal homomorphism `(I_k) ↦ ⊗_k Z_{I_k}`. -/
  toHomomorphism : SymmetricMonoidalHomomorphism (symMonBicat (FinsetFamily P)) C
  /-- Disjoint unions go to equivalences. -/
  isEquivalence_map {F G : FinsetFamily P} (f : F ⟶ G) (hf : FinsetFamily.exact P f) :
    Bicategory.IsEquivalence (toHomomorphism.map f.toLoc)

namespace UnitalFactorizationAlgebra

variable {C : SymMonBicat.{w, v, u}} {P : Type u₁} (Z : UnitalFactorizationAlgebra C P)

/-- The objects `Z_F` with the maps `Z_F → Z_G` of disjoint inclusions. -/
def values : LocallyDiscrete (FinsetFamily P) ⥤ᵖ C.carrier := Z.toHomomorphism.toPseudofunctor

/-- The factorization equivalences `Z_F ⊗ Z_G ≃ Z_{F,G}`. -/
def factor : Bicategory.Equivalence ((Z.values.prod Z.values).comp C.monoidal.tensor)
    ((symMonBicat (FinsetFamily P)).monoidal.tensor.comp Z.values) :=
  Z.toHomomorphism.χ

/-- Joining three families first to the left or first to the right gives isomorphic maps
`(Z_F ⊗ Z_G) ⊗ Z_K → Z_{F,G,K}`. -/
def factorAssoc (F G K : LocallyDiscrete (FinsetFamily P)) :
    TensorComparison.AssocCell Z.factor.hom F G K :=
  Z.toHomomorphism.ω F G K

end UnitalFactorizationAlgebra

end CategoryTheory.Bicategory
