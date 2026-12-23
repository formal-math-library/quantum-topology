/-
Centered bimodule categories between central algebras, centered bimodule functors and their
transformations: the 2-, 3- and 4-morphisms of the Morita theory of braided tensor
categories.
-/
import Canon.PrTensor.Central

/-!
# Centered bimodules

For `A`–`B`-central algebras `C` and `D`, a 2-morphism of the Morita theory of braided
tensor categories of Brochier, Jordan and Snyder is a `C`–`D`-bimodule category with a
centered structure: isomorphisms `F_C (p) ⊙ₗ m ≅ m ⊙ᵣ F_D (p)` that identify the two
actions of `A ⊠ Bᵇᵒᵖ`, through `C` on the left and through `D` on the right.

* `PrTensor.CenteredBimod C D`: a centered bimodule category.
* `PrTensor.CenteredBimod.regular C`: the central algebra `C` as a centered bimodule over
  itself, the identity 2-morphism of `C`.
* `PrTensor.CenteredBimod.Hom M N`: centered bimodule functors.
* `PrTensor.CenteredBimod.bicategory`: the bicategory of centered bimodule categories,
  centered bimodule functors `M ⟶ N` and bimodule transformations.

Their composition is in `Canon.PrTensor.CenteredComposite`.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- A centered bimodule category between `A`–`B`-central algebras `C` and `D`: a
`C`–`D`-bimodule category `M` in the presentable setting with a centered structure,
isomorphisms `η_{p,m} : F_C (p) ⊙ₗ m ≅ m ⊙ᵣ F_D (p)` natural in `m` and in the pair
`p = (a, b)`, where `F_C` and `F_D` are the central functors, such that
1. `η_{p, c ⊙ₗ m}` is the half-braiding of `F_C (p)` with `c` followed by `c ⊙ₗ η_{p,m}`;
2. `η_{p, m ⊙ᵣ d}` is `η_{p,m} ⊙ᵣ d` followed by the half-braiding of `F_D (p)` with `d`;
3. `η_{p ⊗ q, m}` is `F_C (p) ⊙ₗ η_{q,m}` followed by `η_{p,m} ⊙ᵣ F_D (q)`;

all three up to the associators of the actions, the middle associator and the monoidal
structures of the central functors. These are the 2-morphisms of the Morita theory of
braided tensor categories.

Convention: the centered structure for `A ⊠ Bᵇᵒᵖ` is given on the pairs `(a, b)`, on which the central functors are given; axiom (3) is taken in the form `η_{p ⊗ q, m} = (η_{p,m} ⊙ᵣ F_D (q)) ∘ (F_C (p) ⊙ₗ η_{q,m})`, which the identity bimodule of a central algebra satisfies.

See more: brochier-jordan-snyder-dualizability p.38
See more: brochier-jordan-snyder-dualizability p.39
See more: brochier-jordan-snyder-dualizability p.40 -/
structure CenteredBimod (C D : CentralAlg A B) where
  /-- The underlying bimodule category. -/
  toBimodCatB : BimodCatB C.toTensCat D.toTensCat
  /-- The centered structure `η_{p,m} : F_C (p) ⊙ₗ m ≅ m ⊙ᵣ F_D (p)`. -/
  centering (p : A.carrier × B.bop.carrier) (m : toBimodCatB.carrier) :
    (C.functor.obj p).1 ⊙ₗ m ≅ m ⊙ᵣ (D.functor.obj p).1
  /-- The centered structure is natural in both variables. -/
  centering_naturality {p p' : A.carrier × B.bop.carrier} {m m' : toBimodCatB.carrier}
      (f : p ⟶ p') (g : m ⟶ m') :
    ((C.functor.map f).f ⊙ₗₘ g) ≫ (centering p' m').hom =
      (centering p m).hom ≫ (g ⊙ᵣₘ (D.functor.map f).f)
  /-- Axiom (1): compatibility with the left action and the half-braiding of `C`. -/
  centering_left (p : A.carrier × B.bop.carrier) (c : C.carrier) (m : toBimodCatB.carrier) :
    (centering p (c ⊙ₗ m)).hom =
      (αₗ (C.functor.obj p).1 c m).inv ≫ (((C.functor.obj p).2.β c).hom ⊵ₗ m) ≫
        (αₗ c (C.functor.obj p).1 m).hom ≫ (c ⊴ₗ (centering p m).hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso c m (D.functor.obj p).1).inv
  /-- Axiom (2): compatibility with the right action and the half-braiding of `D`. -/
  centering_right (p : A.carrier × B.bop.carrier) (m : toBimodCatB.carrier) (d : D.carrier) :
    (centering p (m ⊙ᵣ d)).hom =
      (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m d).inv ≫
        ((centering p m).hom ⊵ᵣ d) ≫ (αᵣ m (D.functor.obj p).1 d).inv ≫
          (m ⊴ᵣ ((D.functor.obj p).2.β d).hom) ≫ (αᵣ m d (D.functor.obj p).1).hom
  /-- Axiom (3): compatibility with the tensor product of the acting pairs. -/
  centering_tensor (p q : A.carrier × B.bop.carrier) (m : toBimodCatB.carrier) :
    (centering (p ⊗ q) m).hom =
      ((δ C.functor p q).f ⊵ₗ m) ≫ (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
        ((C.functor.obj p).1 ⊴ₗ (centering q m).hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m
            (D.functor.obj q).1).inv ≫
            ((centering p m).hom ⊵ᵣ (D.functor.obj q).1) ≫
              (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫
                (m ⊴ᵣ (μ D.functor p q).f)

namespace CenteredBimod

variable {C D E : CentralAlg A B}

/-- The type of objects of the underlying bimodule category of a centered bimodule. -/
abbrev carrier (M : CenteredBimod C D) : Type (u + 1) :=
  M.toBimodCatB.carrier

/-- The identity centered bimodule category of an `A`–`B`-central algebra `C`: the category
`C` itself as a bimodule category over `C`, with the half-braidings
`F_C (p) ⊗ m ≅ m ⊗ F_C (p)` of its central structure as centered structure. It is the
identity 2-morphism of `C`.

See more: brochier-jordan-snyder-dualizability p.41 -/
def regular (C : CentralAlg A B) : CenteredBimod C C where
  toBimodCatB := BimodCatB.regular C.toTensCat
  centering p (m : C.carrier) := (C.functor.obj p).2.β m
  centering_naturality {p p'} (m m' : C.carrier) f g := by
    have h1 := (C.functor.map f).comm m'
    have h2 := (C.functor.obj p).2.naturality g
    calc ((C.functor.map f).f ⊗ₘ g) ≫ ((C.functor.obj p').2.β m').hom
        = ((C.functor.obj p).1 ◁ g) ≫ ((C.functor.map f).f ▷ m') ≫
            ((C.functor.obj p').2.β m').hom := by rw [tensorHom_def', Category.assoc]
      _ = ((C.functor.obj p).1 ◁ g) ≫ ((C.functor.obj p).2.β m').hom ≫
            (m' ◁ (C.functor.map f).f) := by rw [h1]
      _ = ((C.functor.obj p).2.β m).hom ≫ (g ▷ (C.functor.obj p).1) ≫
            (m' ◁ (C.functor.map f).f) := by rw [← Category.assoc, h2, Category.assoc]
      _ = ((C.functor.obj p).2.β m).hom ≫ (g ⊗ₘ (C.functor.map f).f) := by rw [tensorHom_def]
  centering_left p c (m : C.carrier) := (C.functor.obj p).2.monoidal c m
  centering_right p (m : C.carrier) d := (C.functor.obj p).2.monoidal m d
  centering_tensor p q (m : C.carrier) := by
    have h := (δ C.functor p q).comm m
    have hμ : (δ C.functor p q).f ≫ (μ C.functor p q).f = 𝟙 _ := by
      rw [← Center.comp_f, Functor.Monoidal.δ_μ]
      rfl
    calc ((C.functor.obj (p ⊗ q)).2.β m).hom
        = ((C.functor.obj (p ⊗ q)).2.β m).hom ≫ (m ◁ (δ C.functor p q).f) ≫
            (m ◁ (μ C.functor p q).f) := by
          rw [← MonoidalCategory.whiskerLeft_comp, hμ]
          simp
      _ = ((δ C.functor p q).f ▷ m) ≫ ((C.functor.obj p ⊗ C.functor.obj q).2.β m).hom ≫
            (m ◁ (μ C.functor p q).f) := by
          rw [← Category.assoc, ← h, Category.assoc]
      _ = _ := by
          simp [Center.tensor_β]
          rfl

/-- A morphism of centered bimodule categories: a cocontinuous bimodule functor `F` that
commutes with the centered structures, `F (η_{p,m})` followed by the right lineator of `F`
being the left lineator of `F` followed by `η_{p, F m}`. These are the 3-morphisms of the
Morita theory of braided tensor categories.

See more: brochier-jordan-snyder-dualizability p.43 -/
structure Hom (M N : CenteredBimod C D) where
  /-- The underlying cocontinuous bimodule functor. -/
  toHom : M.toBimodCatB ⟶ N.toBimodCatB
  /-- The functor commutes with the centered structures. -/
  centering_comm (p : A.carrier × B.bop.carrier) (m : M.carrier) :
    toHom.toBimoduleFunctor.toFunctor.map (M.centering p m).hom ≫
        δᵣ toHom.toBimoduleFunctor.toFunctor m (D.functor.obj p).1 =
      δₗ toHom.toBimoduleFunctor.toFunctor (C.functor.obj p).1 m ≫
        (N.centering p (toHom.toBimoduleFunctor.toFunctor.obj m)).hom

/-- Centered bimodule functors from `M` to `N` form a category whose morphisms are the
bimodule transformations of the underlying bimodule functors. -/
instance homCategory (M N : CenteredBimod C D) : Category (Hom M N) where
  Hom F G := F.toHom.toBimoduleFunctor ⟶ G.toHom.toBimoduleFunctor
  id F := 𝟙 F.toHom.toBimoduleFunctor
  comp η θ := η ≫ θ

@[simp]
theorem Hom.id_val_app {M N : CenteredBimod C D} (F : Hom M N) (m : M.carrier) :
    (𝟙 F : F ⟶ F).1.app m = 𝟙 (F.toHom.toBimoduleFunctor.toFunctor.obj m) :=
  rfl

@[simp]
theorem Hom.comp_val_app {M N : CenteredBimod C D} {F G H : Hom M N} (η : F ⟶ G)
    (θ : G ⟶ H) (m : M.carrier) : (η ≫ θ).1.app m = η.1.app m ≫ θ.1.app m :=
  rfl

/-- The bicategory whose objects are the centered bimodule categories between the
`A`–`B`-central algebras `C` and `D`, whose 1-morphisms are the centered bimodule functors
and whose 2-morphisms are the bimodule transformations of the underlying bimodule functors.
Composition of 1-morphisms is composition of functors, in diagrammatic order; the
associators and unitors have identity components. These are the 2-, 3- and 4-morphisms of
the Morita theory of braided tensor categories between two of its 1-morphisms.

See more: brochier-jordan-snyder-dualizability p.40
See more: brochier-jordan-snyder-dualizability p.43 -/
instance bicategory : Bicategory (CenteredBimod C D) where
  Hom := Hom
  id M :=
    ⟨𝟙 M.toBimodCatB, fun p m => by
      change (M.centering p m).hom ≫ 𝟙 _ = 𝟙 _ ≫ (M.centering p m).hom
      simp⟩
  comp {M N P} F G :=
    ⟨F.toHom ≫ G.toHom, fun p m => by
      have hF := F.centering_comm p m
      have hG := G.centering_comm p (F.toHom.toBimoduleFunctor.toFunctor.obj m)
      change G.toHom.toBimoduleFunctor.toFunctor.map
            (F.toHom.toBimoduleFunctor.toFunctor.map (M.centering p m).hom) ≫
          (G.toHom.toBimoduleFunctor.toFunctor.map
              (δᵣ F.toHom.toBimoduleFunctor.toFunctor m (D.functor.obj p).1) ≫
            δᵣ G.toHom.toBimoduleFunctor.toFunctor
              (F.toHom.toBimoduleFunctor.toFunctor.obj m) (D.functor.obj p).1) =
        (G.toHom.toBimoduleFunctor.toFunctor.map
              (δₗ F.toHom.toBimoduleFunctor.toFunctor (C.functor.obj p).1 m) ≫
            δₗ G.toHom.toBimoduleFunctor.toFunctor (C.functor.obj p).1
              (F.toHom.toBimoduleFunctor.toFunctor.obj m)) ≫
          (P.centering p _).hom
      rw [← Functor.map_comp_assoc, hF, Functor.map_comp, Category.assoc, hG, Category.assoc]⟩
  homCategory M N := homCategory M N
  whiskerLeft F _ _ η :=
    TensorCat.BimoduleFunctor.whiskerLeft F.toHom.toBimoduleFunctor η
  whiskerRight η H :=
    TensorCat.BimoduleFunctor.whiskerRight η H.toHom.toBimoduleFunctor
  associator F G H :=
    { hom := (TensorCat.BimoduleFunctor.associator F.toHom.toBimoduleFunctor
        G.toHom.toBimoduleFunctor H.toHom.toBimoduleFunctor).hom
      inv := (TensorCat.BimoduleFunctor.associator F.toHom.toBimoduleFunctor
        G.toHom.toBimoduleFunctor H.toHom.toBimoduleFunctor).inv
      hom_inv_id := (TensorCat.BimoduleFunctor.associator F.toHom.toBimoduleFunctor
        G.toHom.toBimoduleFunctor H.toHom.toBimoduleFunctor).hom_inv_id
      inv_hom_id := (TensorCat.BimoduleFunctor.associator F.toHom.toBimoduleFunctor
        G.toHom.toBimoduleFunctor H.toHom.toBimoduleFunctor).inv_hom_id }
  leftUnitor F :=
    { hom := (TensorCat.BimoduleFunctor.leftUnitor F.toHom.toBimoduleFunctor).hom
      inv := (TensorCat.BimoduleFunctor.leftUnitor F.toHom.toBimoduleFunctor).inv
      hom_inv_id := (TensorCat.BimoduleFunctor.leftUnitor F.toHom.toBimoduleFunctor).hom_inv_id
      inv_hom_id := (TensorCat.BimoduleFunctor.leftUnitor F.toHom.toBimoduleFunctor).inv_hom_id }
  rightUnitor F :=
    { hom := (TensorCat.BimoduleFunctor.rightUnitor F.toHom.toBimoduleFunctor).hom
      inv := (TensorCat.BimoduleFunctor.rightUnitor F.toHom.toBimoduleFunctor).inv
      hom_inv_id :=
        (TensorCat.BimoduleFunctor.rightUnitor F.toHom.toBimoduleFunctor).hom_inv_id
      inv_hom_id :=
        (TensorCat.BimoduleFunctor.rightUnitor F.toHom.toBimoduleFunctor).inv_hom_id }
  whiskerLeft_id F G := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  whiskerLeft_comp F _ _ _ η θ := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  id_whiskerLeft η := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  comp_whiskerLeft F G _ _ η := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  id_whiskerRight F G := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  comp_whiskerRight η θ H := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  whiskerRight_id η := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  whiskerRight_comp η G H := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  whisker_assoc F _ _ η H := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  whisker_exchange η θ := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  pentagon F G H I := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  triangle F G := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp

end CenteredBimod

end PrTensor
