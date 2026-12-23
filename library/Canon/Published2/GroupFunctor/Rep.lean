/-
The linear category of the representations of a group functor over a commutative ring.
-/
import Canon.Lemmas.Links2.GroupFunctor.PointAction
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Representations of a group functor

Let `k` be a commutative ring and `G` a group functor over `k`, a functor from commutative
`k`-algebras to groups, for instance an affine group scheme.  A representation of `G`, or
`G`-module, is a `k`-module `V` with an action of the group `G(R)` on `R ⊗ V` by `R`-linear maps,
for every `k`-algebra `R` and natural in `R`.  A morphism of representations is a `k`-linear map
whose base changes commute with these actions.

## Main definitions

* `Published2.GroupFunctor.Rep G`: the representations of `G`, a `k`-linear category.
* `Published2.GroupFunctor.Rep.act V R g`: the action of `g` in `G(R)` on `R ⊗ V`.
* `Published2.GroupFunctor.Rep.forget G`: the functor that forgets the action.
-/

universe u

open CategoryTheory TensorProduct AlgebraicGeometry

noncomputable section

namespace Published2.GroupFunctor

variable {k : Type u} [CommRing k]

/-- A **representation of a group functor** `G` over the commutative ring `k`, or `G`-module: a
`k`-module `carrier` with a morphism `ρ` from `G` to its general linear group, that is, with an
action of the group `G(R)` on `R ⊗ carrier` by `R`-linear automorphisms for every commutative
`k`-algebra `R`, natural in `R`.

See more: getz-hahn p.8
Convention: any `k`-module and any group functor, as in Jantzen, Representations of Algebraic Groups, I.2.7; the source has `G` affine and the module free of finite rank. -/
structure Rep (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) where
  /-- The underlying module. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  /-- The morphism to the general linear group of the module. -/
  ρ : AffineGroupScheme.Representation G carrier

namespace Rep

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

instance instCoeSort : CoeSort (Rep G) (Type u) := ⟨Rep.carrier⟩

instance instAddCommGroup (V : Rep G) : AddCommGroup V.carrier := V.addCommGroup

instance instModule (V : Rep G) : Module k V.carrier := V.module

/-- The **action of the points**: the homomorphism by which the group `G(R)` acts on `R ⊗ V`. -/
def act (V : Rep G) (R : CommAlgCat.{u} k) : G.obj R →* Module.End R (R ⊗[k] V) :=
  (Units.coeHom (Module.End R (R ⊗[k] V))).comp (V.ρ.app R).hom

/-- The action of the points is natural in the algebra. -/
theorem act_map (V : Rep G) {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : G.obj R) (v : V) :
    V.act S ((G.map φ).hom g) (1 ⊗ₜ v) = φ.hom.toLinearMap.rTensor V (V.act R g (1 ⊗ₜ v)) :=
  (LinearMap.congr_fun (congrArg Units.val (ConcreteCategory.congr_hom (V.ρ.naturality φ) g))
    (1 ⊗ₜ v)).trans ((baseChangeAlgHom_tmul φ.hom (V.act R g) 1 v).trans (one_smul _ _))

/-- The morphisms of representations from `V` to `W`, as a submodule of the linear maps: the
linear maps `f` such that `g ∘ (R ⊗ f) = (R ⊗ f) ∘ g` for every `k`-algebra `R` and every `g` in
`G(R)`. -/
def homSubmodule (V W : Rep G) : Submodule k (V →ₗ[k] W) where
  carrier := {f | ∀ (R : CommAlgCat.{u} k) (g : G.obj R),
    W.act R g ∘ₗ f.baseChange R = f.baseChange R ∘ₗ V.act R g}
  add_mem' hf hf' R g := by
    rw [LinearMap.baseChange_add, LinearMap.comp_add, hf R g, hf' R g, LinearMap.add_comp]
  zero_mem' R g := by rw [LinearMap.baseChange_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  smul_mem' c f hf R g := by
    rw [LinearMap.baseChange_smul, LinearMap.comp_smul, hf R g, LinearMap.smul_comp]

/-- The **category of the representations of a group functor** `G`: a morphism from `V` to `W` is
a `k`-linear map `f` whose base change `R ⊗ f` commutes with the actions of `G(R)`, for every
`k`-algebra `R`; identities and composition are those of linear maps.

See more: Ciappara, Williamson, Lectures on the geometry and modular representation theory of algebraic
groups, arXiv:2004.14791, Definition 2.2; Conrad, Reductive group schemes -/
instance instCategory : Category (Rep G) where
  Hom V W := homSubmodule V W
  id V := ⟨LinearMap.id, fun R g => by
    rw [LinearMap.baseChange_id, LinearMap.comp_id, LinearMap.id_comp]⟩
  comp f f' := ⟨f'.1 ∘ₗ f.1, fun R g => by
    rw [LinearMap.baseChange_comp, ← LinearMap.comp_assoc, f'.2 R g, LinearMap.comp_assoc, f.2 R g,
      LinearMap.comp_assoc]⟩

/-- The linear map of a morphism of representations. -/
def Hom.toLinearMap {V W : Rep G} (f : V ⟶ W) : V →ₗ[k] W := f.1

theorem hom_ext {V W : Rep G} {f f' : V ⟶ W} (h : Hom.toLinearMap f = Hom.toLinearMap f') :
    f = f' :=
  Subtype.ext h

/-- A linear equivalence that commutes with the actions is an isomorphism of representations. -/
def isoOfLinearEquiv {V W : Rep G} (e : V ≃ₗ[k] W) (he : e.toLinearMap ∈ homSubmodule V W) :
    V ≅ W where
  hom := ⟨e.toLinearMap, he⟩
  inv := ⟨e.symm.toLinearMap, fun R g => LinearMap.ext fun y => by
    have h := LinearMap.congr_fun (he R g) ((e.baseChange k _ V W).symm y)
    exact ((LinearEquiv.symm_apply_eq (e.baseChange k _ V W)).2 ((congrArg (W.act _ g)
      ((e.baseChange k _ V W).apply_symm_apply y)).symm.trans h)).symm⟩
  hom_inv_id := Subtype.ext e.symm_comp
  inv_hom_id := Subtype.ext e.comp_symm

/-- Morphisms of representations are added as linear maps. -/
instance instPreadditive : Preadditive (Rep G) where
  homGroup V W := inferInstanceAs (AddCommGroup (homSubmodule V W))
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)

/-- Morphisms of representations are multiplied by scalars as linear maps. -/
instance instLinear : Linear k (Rep G) where
  homModule V W := inferInstanceAs (Module k (homSubmodule V W))
  smul_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (LinearMap.smul_comp _ _ _)

variable (G) in
/-- The **forgetful functor** from the representations of `G` to the `k`-modules: it sends a
representation to its module and a morphism to its linear map.

See more: Jantzen, Representations of Algebraic Groups, I.2.7 -/
def forget : Rep G ⥤ ModuleCat.{u} k where
  obj V := ModuleCat.of k V
  map f := ModuleCat.ofHom (Hom.toLinearMap f)

end Rep

end Published2.GroupFunctor
