/-
Tests for the 2-category of centered bimodule categories and compact-preserving functors.
-/
import Canon.Lemmas.PrTensor.TensorHom
import Canon.PrTensor.CompactCentered
import Canon.PrTensor.Fusion.Sanity
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Tests for the 2-category `Hom(C, D)`

* Objects, 1-morphisms and 2-morphisms: the objects are the centered bimodule categories, the
  1-morphisms from `M` to `N` are the centered bimodule functors that preserve compact
  objects, and the 2-morphisms are the bimodule transformations, composed as such. The
  inclusion in the bicategory of all centered bimodule functors is a pseudofunctor, bijective
  on 2-morphisms, whose image on 1-morphisms is the compact-preserving functors.
* Examples, in the setting of the source: over the rationals, and over every field, the
  vector spaces are a braided fusion category and a fusion category centered over
  themselves; the vector spaces as the regular centered bimodule category are an object,
  and its identity 1-morphism is the identity functor.
* What fails: tensoring with a vector space `V`, a centered bimodule functor of the vector
  spaces, is a 1-morphism exactly when `V` is finite-dimensional; tensoring with the free
  vector space on the natural numbers is not, and tensoring with the zero space is.
-/

namespace PrTensor

namespace CompactCenteredBimod

open CategoryTheory Bicategory

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

/-! ### Objects, 1-morphisms, 2-morphisms -/

/-- The objects of `Hom(C, D)` are the centered bimodule categories between `C` and `D`. -/
def equivCenteredBimod : CompactCenteredBimod C D ≃ CenteredBimod C D where
  toFun M := M.as
  invFun M := of M
  left_inv _ := rfl
  right_inv _ := rfl

/-- The 1-morphisms from `M` to `N` are the centered bimodule functors from `M` to `N` that
preserve compact objects. -/
def homEquiv (M N : CompactCenteredBimod C D) :
    (M ⟶ N) ≃ {F : M.as ⟶ N.as //
      PreservesCompactObjects F.toHom.toBimoduleFunctor.toFunctor} where
  toFun F := ⟨F.obj, F.property⟩
  invFun F := ⟨F.1, F.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identity 1-morphism is the identity centered bimodule functor. -/
theorem id_obj (M : CompactCenteredBimod C D) : (𝟙 M : M ⟶ M).obj = 𝟙 M.as :=
  rfl

/-- 1-morphisms are composed as centered bimodule functors, so as functors. -/
theorem comp_obj {M N P : CompactCenteredBimod C D} (F : M ⟶ N) (G : N ⟶ P) :
    (F ≫ G).obj = F.obj ≫ G.obj ∧
      (F ≫ G).obj.toHom.toBimoduleFunctor.toFunctor =
        F.obj.toHom.toBimoduleFunctor.toFunctor ⋙ G.obj.toHom.toBimoduleFunctor.toFunctor :=
  ⟨rfl, rfl⟩

/-- The 2-morphisms from `F` to `G` are the bimodule transformations from the bimodule
functor under `F` to the one under `G`. -/
def hom₂Equiv {M N : CompactCenteredBimod C D} (F G : M ⟶ N) :
    (F ⟶ G) ≃ (F.obj.toHom.toBimoduleFunctor ⟶ G.obj.toHom.toBimoduleFunctor) where
  toFun η := η.hom
  invFun η := ObjectProperty.homMk η
  left_inv _ := rfl
  right_inv _ := rfl

/-- 2-morphisms are composed as bimodule transformations, componentwise, and the identity
2-morphism has identity components. -/
theorem hom₂Equiv_comp_app {M N : CompactCenteredBimod C D} {F G H : M ⟶ N} (η : F ⟶ G)
    (θ : G ⟶ H) (m : M.as.carrier) :
    (hom₂Equiv F H (η ≫ θ)).1.app m = (hom₂Equiv F G η).1.app m ≫ (hom₂Equiv G H θ).1.app m ∧
      (hom₂Equiv F F (𝟙 F)).1.app m = 𝟙 (F.obj.toHom.toBimoduleFunctor.toFunctor.obj m) :=
  ⟨rfl, rfl⟩

/-- Whiskering a 2-morphism with a 1-morphism is whiskering of bimodule transformations with
functors: on the left the component at `m` is the component at the image of `m`, on the right
it is the image of the component. -/
theorem whisker_app {M N P : CompactCenteredBimod C D} (F : M ⟶ N) {G H : N ⟶ P} (η : G ⟶ H)
    {F' : M ⟶ N} (θ : F ⟶ F') (m : M.as.carrier) :
    (hom₂Equiv _ _ (F ◁ η)).1.app m =
        (hom₂Equiv G H η).1.app (F.obj.toHom.toBimoduleFunctor.toFunctor.obj m) ∧
      (hom₂Equiv _ _ (θ ▷ G)).1.app m =
        G.obj.toHom.toBimoduleFunctor.toFunctor.map ((hom₂Equiv F F' θ).1.app m) :=
  ⟨rfl, rfl⟩

/-- The associators and unitors have identity components. -/
theorem associator_unitor_app {M N P Q : CompactCenteredBimod C D} (F : M ⟶ N) (G : N ⟶ P)
    (H : P ⟶ Q) (m : M.as.carrier) :
    (hom₂Equiv _ _ (α_ F G H).hom).1.app m = 𝟙 _ ∧
      (hom₂Equiv _ _ (λ_ F).hom).1.app m = 𝟙 _ ∧ (hom₂Equiv _ _ (ρ_ F).hom).1.app m = 𝟙 _ :=
  ⟨rfl, rfl, rfl⟩

/-- The inclusion of `Hom(C, D)` in the bicategory of centered bimodule categories and all
centered bimodule functors: a pseudofunctor that is the identity on objects and on
2-morphisms and forgets that a 1-morphism preserves compact objects. -/
def inclusion (C D : CentralAlg A B) :
    Pseudofunctor (CompactCenteredBimod C D) (CenteredBimod C D) where
  obj M := M.as
  map F := F.obj
  map₂ η := η.hom
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by
    intro _ _ _ F _ _ η
    change F.obj ◁ η.hom = 𝟙 _ ≫ F.obj ◁ η.hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  map₂_whisker_right := by
    intro _ _ _ _ _ η H
    change η.hom ▷ H.obj = 𝟙 _ ≫ η.hom ▷ H.obj ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  map₂_associator := by
    intro _ _ _ _ F G H
    change (α_ F.obj G.obj H.obj).hom = 𝟙 _ ≫ 𝟙 (F.obj ≫ G.obj) ▷ H.obj ≫
      (α_ F.obj G.obj H.obj).hom ≫ F.obj ◁ 𝟙 (G.obj ≫ H.obj) ≫ 𝟙 _
    simp
  map₂_left_unitor := by
    intro _ _ F
    change (λ_ F.obj).hom = 𝟙 _ ≫ 𝟙 (𝟙 _) ▷ F.obj ≫ (λ_ F.obj).hom
    simp
  map₂_right_unitor := by
    intro _ _ F
    change (ρ_ F.obj).hom = 𝟙 _ ≫ F.obj ◁ 𝟙 (𝟙 _) ≫ (ρ_ F.obj).hom
    simp

/-- The inclusion is bijective on 2-morphisms. -/
theorem inclusion_map₂_bijective {M N : CompactCenteredBimod C D} (F G : M ⟶ N) :
    Function.Bijective fun η : F ⟶ G => (inclusion C D).map₂ η :=
  (hom₂Equiv F G).bijective

/-- The inclusion is injective on 1-morphisms, and a centered bimodule functor is the image
of a 1-morphism exactly when it preserves compact objects. -/
theorem inclusion_map_injective_and_exists_iff {M N : CompactCenteredBimod C D} :
    Function.Injective (fun F : M ⟶ N => (inclusion C D).map F) ∧
      ∀ F : M.as ⟶ N.as, (∃ G : M ⟶ N, (inclusion C D).map G = F) ↔
        PreservesCompactObjects F.toHom.toBimoduleFunctor.toFunctor :=
  ⟨fun F G h => by
    cases F
    cases G
    cases h
    rfl, fun F => ⟨fun ⟨G, h⟩ => h ▸ G.property, fun h => ⟨⟨F, h⟩, rfl⟩⟩⟩

/-! ### The vector spaces -/

variable (k) in
/-- The vector spaces are a braided fusion category and, as the regular central algebra, a
fusion category centered over themselves: the setting of the source. -/
theorem isPrFusion_vect :
    IsPrFusion k (BrTensCat.vect k).carrier ∧
      IsPrFusion k (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)).toTensCat.carrier :=
  ⟨isPrFusion_moduleCat k, isPrFusion_moduleCat k⟩

/-- The vector spaces, as the regular centered bimodule category of the regular central
algebra of the vector spaces, are an object of `Hom(Vect, Vect)`, whose identity 1-morphism
is the identity functor of the category of vector spaces. -/
theorem id_regular_vect_toFunctor :
    (ObjectProperty.FullSubcategory.obj (𝟙 (of (CenteredBimod.regular
      (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)))))).toHom.toBimoduleFunctor.toFunctor
        = 𝟭 (ModuleCat.{u} k) :=
  rfl

/-- The same over the rationals: the identity 1-morphism of the vector spaces over `ℚ` sends
every vector space to itself. -/
theorem id_regular_vect_rat_obj (V : ModuleCat.{0} ℚ) :
    (ObjectProperty.FullSubcategory.obj (𝟙 (of (CenteredBimod.regular
      (PrTensorLemmas.regularCentralAlg
        (BrTensCat.vect ℚ)))))).toHom.toBimoduleFunctor.toFunctor.obj V = V :=
  rfl

/-- Tensoring with a vector space `V`, a centered bimodule functor from the vector spaces to
themselves, is a 1-morphism of `Hom(Vect, Vect)` exactly when `V` is finite-dimensional. -/
theorem exists_obj_eq_tensorCenteredHom_iff (V : ModuleCat.{u} k) :
    (∃ F : of (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))) ⟶
        of (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))),
      F.obj = PrTensorLemmas.tensorCenteredHom V) ↔ Module.Finite k V :=
  ⟨fun ⟨F, h⟩ => (PrTensorLemmas.preservesCompactObjects_tensorCenteredHom_iff V).1
      (h ▸ F.property),
    fun h => ⟨⟨PrTensorLemmas.tensorCenteredHom V,
      (PrTensorLemmas.preservesCompactObjects_tensorCenteredHom_iff V).2 h⟩, rfl⟩⟩

variable (k) in
/-- Tensoring with the free vector space on the natural numbers is a centered bimodule
functor that is not a 1-morphism of `Hom(Vect, Vect)`. -/
theorem not_exists_obj_eq_tensorCenteredHom_finsupp :
    ¬ ∃ F : of (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))) ⟶
        of (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))),
      F.obj = PrTensorLemmas.tensorCenteredHom (ModuleCat.of k (ℕ →₀ k)) := fun h => by
  have hfin : Module.Finite k (ℕ →₀ k) := (exists_obj_eq_tensorCenteredHom_iff _).1 h
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ))
  exact not_finite ℕ

variable (k) in
/-- Tensoring with the zero vector space, the zero functor, is a 1-morphism of
`Hom(Vect, Vect)`: a 1-morphism need not reflect compact objects. -/
theorem exists_obj_eq_tensorCenteredHom_zero :
    ∃ F : of (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))) ⟶
        of (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))),
      F.obj = PrTensorLemmas.tensorCenteredHom (ModuleCat.of k PUnit.{u + 1}) :=
  (exists_obj_eq_tensorCenteredHom_iff _).2 inferInstance

end CompactCenteredBimod

end PrTensor
