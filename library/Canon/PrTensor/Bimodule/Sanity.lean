/-
Tests for bimodule categories in the presentable setting, their functors and
transformations, and the relative Deligne–Kelly tensor product.
-/
import Canon.Lemmas.SharedLemmasB.BimoduleCells.FiniteCompact
import Canon.Lemmas.FurtherNotions.KellyProduct.Composite
import Canon.Lemmas.FurtherNotions.PrTensor.CentreHom
import Canon.Lemmas.PrTensor.Basic
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.BimoduleCompositeExistence
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.PrTensor.ModuleFunctorCocontinuous
import Canon.Lemmas.PrTensor.Tensor
import Canon.Lemmas.PrTensor.TensorAdjoint
import Canon.Lemmas.PrTensor.TensorLimits
import Canon.Lemmas.PrTensor.TwistedRep
import Canon.Lemmas.TensorCat.VecFusion
import Canon.PrTensor.Bimodule
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Tests for `Canon.PrTensor.Bimodule`

* Bimodule categories: the regular bimodule category, in particular vector spaces over
  vector spaces; both actions are additive, linear and cocontinuous in each variable; the
  underlying category has coproducts, so finite-dimensional vector spaces underlie no
  bimodule category.
* 2-morphisms and 3-morphisms, the bicategory of bimodule categories: identities and composites with
  their lineators; whiskering, horizontal composition, associator and unitors on components; every
  bimodule functor underlies a 2-morphism; 3-morphisms are the bimodule transformations; scalars are
  3-endomorphisms of every identity 2-morphism, and on the regular bimodule category of vector
  spaces they are all of them; the 3-endomorphisms of the identity 2-morphism of a regular bimodule
  category embed in the endomorphisms of the unit object; on the representations of the group with
  two elements the action of the non-trivial element is a natural transformation and no 3-morphism;
  the internal Hom out of an infinite-dimensional space underlies no 2-morphism; tensoring with an
  object of the Drinfeld centre is a 2-morphism, with the half-braiding in its right lineator, and
  these are all the 2-morphisms from a regular bimodule category to itself; in particular tensoring
  with an object of a braided tensor category is a 2-morphism, the 3-morphisms between two of these
  are the morphisms between the objects, and on vector spaces such a 2-morphism need not preserve
  limits.
* The relative Deligne–Kelly tensor product: it exists for all module categories over a tensor
  category; the action functors are universal (unit laws), in particular the tensor product of
  vector spaces; factorization, uniqueness of the factorization, uniqueness of the product up
  to equivalence; the zero functor is not universal; on vector spaces the universal property
  holds together with the one of the relative Deligne tensor product of abelian categories.
* Composites of bimodule categories: any two composable ones have a composite; the regular
  bimodule category is a two-sided unit; composites are unique up to equivalence; a composite
  with the regular bimodule category is equivalent to the other factor as a bimodule category,
  by `m ↦ m ⊠ 𝟙` with the lineators of the composite; the universal functor commutes with the
  outer actions and is not zero; a balanced functor is that of a composite for some outer
  actions exactly when it is a relative Deligne–Kelly tensor product, and these outer actions
  are unique up to equivalence of bimodule categories.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe u

section BimodCatB

variable {k : Type u} [Field k] {C D : TensCat k}

/-- The regular bimodule category of a tensor category `C` is `C` itself: both actions are
the tensor product, and the middle associator is the associator. -/
theorem BimodCatB.regular_actions (C : TensCat k) (x y z : C.carrier) :
    (BimodCatB.regular C).carrier = C.carrier ∧
      (x ⊙ₗ (y : (BimodCatB.regular C).carrier) : (BimodCatB.regular C).carrier) = x ⊗ y ∧
      ((y : (BimodCatB.regular C).carrier) ⊙ᵣ z : (BimodCatB.regular C).carrier) = y ⊗ z ∧
      BimoduleCategory.middleAssocIso x (y : (BimodCatB.regular C).carrier) z = α_ x y z :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Vector spaces form a bimodule category over the tensor category of vector spaces: the
regular bimodule category of `Vect` has the category of all vector spaces as underlying
category. -/
theorem BimodCatB.regular_vect_carrier :
    (BimodCatB.regular (BrTensCat.vect k).toTensCat).carrier = ModuleCat.{u} k :=
  rfl

/-- The left action of a bimodule category is additive and `k`-linear in the module
variable. -/
theorem BimodCatB.actionHomRight_smul_add (M : BimodCatB C D) (c : C.carrier) {m m' : M.carrier}
    (a : k) (f g : m ⟶ m') : c ⊴ₗ (a • f + g) = a • c ⊴ₗ f + c ⊴ₗ g := by
  obtain ⟨h₁, h₂, -⟩ := M.leftAction_bilinear.1 c
  have e₁ := ((MonoidalLeftAction.curriedAction C.carrier M.carrier).obj c).map_add
    (f := a • f) (g := g)
  have e₂ := ((MonoidalLeftAction.curriedAction C.carrier M.carrier).obj c).map_smul a f
  exact e₁.trans (congrArg (· + c ⊴ₗ g) e₂)

/-- The left action of a bimodule category is additive and `k`-linear in the acting
variable. -/
theorem BimodCatB.actionHomLeft_smul_add (M : BimodCatB C D) {c c' : C.carrier} (m : M.carrier)
    (a : k) (f g : c ⟶ c') : (a • f + g) ⊵ₗ m = a • f ⊵ₗ m + g ⊵ₗ m := by
  obtain ⟨h₁, h₂, -⟩ := M.leftAction_bilinear.2 m
  have e₁ := ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).map_add
    (f := a • f) (g := g)
  have e₂ := ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).map_smul a f
  exact e₁.trans (congrArg (· + g ⊵ₗ m) e₂)

/-- The right action of a bimodule category is additive and `k`-linear in the module
variable. -/
theorem BimodCatB.smul_add_actionHomLeft (M : BimodCatB C D) {m m' : M.carrier} (d : D.carrier)
    (a : k) (f g : m ⟶ m') : (a • f + g) ⊵ᵣ d = a • f ⊵ᵣ d + g ⊵ᵣ d := by
  obtain ⟨h₁, h₂, -⟩ := M.rightAction_bilinear.1 d
  have e₁ := ((MonoidalRightAction.curriedAction D.carrier M.carrier).obj d).map_add
    (f := a • f) (g := g)
  have e₂ := ((MonoidalRightAction.curriedAction D.carrier M.carrier).obj d).map_smul a f
  exact e₁.trans (congrArg (· + g ⊵ᵣ d) e₂)

/-- The right action of a bimodule category is additive and `k`-linear in the acting
variable. -/
theorem BimodCatB.smul_add_actionHomRight (M : BimodCatB C D) (m : M.carrier) {d d' : D.carrier}
    (a : k) (f g : d ⟶ d') : m ⊴ᵣ (a • f + g) = a • m ⊴ᵣ f + m ⊴ᵣ g := by
  obtain ⟨h₁, h₂, -⟩ := M.rightAction_bilinear.2 m
  have e₁ := ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).map_add
    (f := a • f) (g := g)
  have e₂ := ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).map_smul a f
  exact e₁.trans (congrArg (· + m ⊴ᵣ g) e₂)

/-- Acting on the left by a fixed object of `C` sends a colimit cocone of a bimodule
category to a colimit cocone. -/
theorem BimodCatB.nonempty_isColimit_actionLeft_mapCocone (M : BimodCatB C D) (c : C.carrier)
    {J : Type u} [Category.{u} J] {K : J ⥤ M.carrier} (t : Cocone K) (ht : IsColimit t) :
    Nonempty (IsColimit ((MonoidalLeftAction.actionLeft M.carrier c).mapCocone t)) := by
  obtain ⟨-, -, h₃⟩ := M.leftAction_bilinear.1 c
  exact ⟨isColimitOfPreserves (MonoidalLeftAction.actionLeft M.carrier c) ht⟩

/-- Acting on the right by a fixed object of `D` sends a colimit cocone of a bimodule
category to a colimit cocone. -/
theorem BimodCatB.nonempty_isColimit_actionRight_mapCocone (M : BimodCatB C D) (d : D.carrier)
    {J : Type u} [Category.{u} J] {K : J ⥤ M.carrier} (t : Cocone K) (ht : IsColimit t) :
    Nonempty (IsColimit ((MonoidalRightAction.actionRight M.carrier d).mapCocone t)) := by
  obtain ⟨-, -, h₃⟩ := M.rightAction_bilinear.1 d
  exact ⟨isColimitOfPreserves (MonoidalRightAction.actionRight M.carrier d) ht⟩

/-- Acting on a fixed object of a bimodule category sends a colimit cocone of the tensor
category acting on the left to a colimit cocone. -/
theorem BimodCatB.nonempty_isColimit_actionRight_left_mapCocone (M : BimodCatB C D)
    (m : M.carrier) {J : Type u} [Category.{u} J] {K : J ⥤ C.carrier} (t : Cocone K)
    (ht : IsColimit t) :
    Nonempty (IsColimit ((MonoidalLeftAction.actionRight C.carrier m).mapCocone t)) := by
  obtain ⟨-, -, h₃⟩ := M.leftAction_bilinear.2 m
  exact ⟨isColimitOfPreserves (MonoidalLeftAction.actionRight C.carrier m) ht⟩

/-- Acting on a fixed object of a bimodule category sends a colimit cocone of the tensor
category acting on the right to a colimit cocone. -/
theorem BimodCatB.nonempty_isColimit_actionLeft_right_mapCocone (M : BimodCatB C D)
    (m : M.carrier) {J : Type u} [Category.{u} J] {K : J ⥤ D.carrier} (t : Cocone K)
    (ht : IsColimit t) :
    Nonempty (IsColimit ((MonoidalRightAction.actionLeft D.carrier m).mapCocone t)) := by
  obtain ⟨-, -, h₃⟩ := M.rightAction_bilinear.2 m
  exact ⟨isColimitOfPreserves (MonoidalRightAction.actionLeft D.carrier m) ht⟩

/-- The underlying category of a bimodule category has all small coproducts. -/
theorem BimodCatB.hasCoproducts (M : BimodCatB C D) : HasCoproducts.{u} M.carrier := by
  have := M.isLocallyPresentable
  obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal.{u} M.carrier
  have hcolim : HasColimitsOfSize.{u, u} M.carrier := inferInstance
  infer_instance

/-- Finite-dimensional vector spaces are not the underlying category of a bimodule category
in the presentable setting, whatever the tensor categories and the actions: no bimodule
category has an underlying category equivalent to them. -/
theorem BimodCatB.isEmpty_equivalence_fgModuleCat (M : BimodCatB C D) :
    IsEmpty (M.carrier ≌ FGModuleCat.{u} k) := by
  refine ⟨fun e => PrTensorLemmas.not_hasCoproducts_fgModuleCat k ?_⟩
  have := M.hasCoproducts
  exact fun J => Adjunction.hasColimitsOfShape_of_equivalence e.inverse

end BimodCatB

section Hom

variable {k : Type u} [Field k] {C D : TensCat k}

/-- The identity 2-morphism of a bimodule category is the identity functor, and 2-morphisms
are composed as functors, in diagrammatic order. -/
theorem BimodCatB.id_comp_toFunctor {M N P : BimodCatB C D} (F : M ⟶ N) (G : N ⟶ P) :
    (𝟙 M : M ⟶ M).toBimoduleFunctor.toFunctor = 𝟭 M.carrier ∧
      (F ≫ G).toBimoduleFunctor.toFunctor =
        F.toBimoduleFunctor.toFunctor ⋙ G.toBimoduleFunctor.toFunctor :=
  ⟨rfl, rfl⟩

/-- The lineators of the identity 2-morphism are identities. -/
theorem BimodCatB.lineators_id (M : BimodCatB C D) (c : C.carrier) (m : M.carrier)
    (d : D.carrier) :
    δₗ (𝟙 M : M ⟶ M).toBimoduleFunctor.toFunctor c m = 𝟙 (c ⊙ₗ m) ∧
      δᵣ (𝟙 M : M ⟶ M).toBimoduleFunctor.toFunctor m d = 𝟙 (m ⊙ᵣ d) :=
  ⟨rfl, rfl⟩

/-- The lineators of a composite are the composites of the lineators. -/
theorem BimodCatB.lineators_comp {M N P : BimodCatB C D} (F : M ⟶ N) (G : N ⟶ P)
    (c : C.carrier) (m : M.carrier) (d : D.carrier) :
    δₗ (F ≫ G).toBimoduleFunctor.toFunctor c m =
        G.toBimoduleFunctor.toFunctor.map (δₗ F.toBimoduleFunctor.toFunctor c m) ≫
          δₗ G.toBimoduleFunctor.toFunctor c (F.toBimoduleFunctor.toFunctor.obj m) ∧
      δᵣ (F ≫ G).toBimoduleFunctor.toFunctor m d =
        G.toBimoduleFunctor.toFunctor.map (δᵣ F.toBimoduleFunctor.toFunctor m d) ≫
          δᵣ G.toBimoduleFunctor.toFunctor (F.toBimoduleFunctor.toFunctor.obj m) d :=
  ⟨rfl, rfl⟩

/-- Tensoring on the right with an object `w` of a braided tensor category is a 2-morphism
from the regular bimodule category to itself: its left lineator is the associator, and its
right lineator moves the acting object past `w` by the braiding. -/
theorem BimodCatB.tensorRightHom_apply (A : BrTensCat k) (w c m d : A.carrier) :
    (BimodCatB.tensorRightHom A w).toBimoduleFunctor.toFunctor = tensorRight w ∧
      δₗ (C := A.toTensCat.carrier) (BimodCatB.tensorRightHom A w).toBimoduleFunctor.toFunctor
        c m = (α_ c m w).hom ∧
      δᵣ (C := A.toTensCat.carrier) (BimodCatB.tensorRightHom A w).toBimoduleFunctor.toFunctor
        m d = (α_ m d w).hom ≫ m ◁ (β_ d w).hom ≫ (α_ m w d).inv :=
  ⟨rfl, rfl, rfl⟩

/-- Tensoring on the right with an object `z` of the Drinfeld centre of a tensor category is a
2-morphism from the regular bimodule category to itself: its left lineator is the associator, and
its right lineator moves the acting object past `z` by the inverse of the half-braiding of `z`. -/
theorem BimodCatB.tensorRightHom_center_apply (A : TensCat k) (z : DrinfeldCenter A.carrier)
    (c m d : A.carrier) :
    (FurtherNotions.CentreHom.tensorRightHom A z).toBimoduleFunctor.toFunctor =
        tensorRight ((DrinfeldCenter.forget A.carrier).obj z) ∧
      δₗ (C := A.carrier) (FurtherNotions.CentreHom.tensorRightHom A z).toBimoduleFunctor.toFunctor
        c m = (α_ c m ((DrinfeldCenter.forget A.carrier).obj z)).hom ∧
      δᵣ (C := A.carrier) (FurtherNotions.CentreHom.tensorRightHom A z).toBimoduleFunctor.toFunctor
        m d = (α_ m d ((DrinfeldCenter.forget A.carrier).obj z)).hom ≫
          m ◁ (DrinfeldCenter.halfBraiding z d).inv ≫
            (α_ m ((DrinfeldCenter.forget A.carrier).obj z) d).inv :=
  FurtherNotions.CentreHom.tensorRightHom_apply A z c m d

/-- The 2-morphisms from a regular bimodule category to itself are equivalent to the objects of the
Drinfeld centre: the equivalence sends `z` to tensoring on the right with `z`. -/
theorem BimodCatB.exists_equivalence_center (A : TensCat k) :
    ∃ E : DrinfeldCenter A.carrier ≌ (BimodCatB.regular A ⟶ BimodCatB.regular A),
      ∀ z, E.functor.obj z = FurtherNotions.CentreHom.tensorRightHom A z :=
  ⟨FurtherNotions.CentreHom.equivalence A, fun _ => rfl⟩

/-- Tensoring on the right with an object `x` of a tensor category underlies a 2-morphism from the
regular bimodule category to itself exactly when `x` underlies an object of the Drinfeld centre. -/
theorem BimodCatB.exists_hom_iso_tensorRight_iff (A : TensCat k) (x : A.carrier) :
    (∃ F : BimodCatB.regular A ⟶ BimodCatB.regular A,
        Nonempty (F.toBimoduleFunctor.toFunctor ≅ tensorRight x)) ↔
      ∃ z : DrinfeldCenter A.carrier,
        Nonempty ((DrinfeldCenter.forget A.carrier).obj z ≅ x) :=
  FurtherNotions.CentreHom.exists_hom_iff A x

/-- A morphism `f : w ⟶ w'` of a braided tensor category gives a 3-morphism between the
2-morphisms that tensor on the right with `w` and with `w'`: its components are `m ◁ f`, and
identities and composites go to identities and composites. -/
theorem BimodCatB.tensorRightHomMap_app (A : BrTensCat k) {w w' w'' : A.carrier} (f : w ⟶ w')
    (g : w' ⟶ w'') (m : A.carrier) :
    (BimodCatB.tensorRightHomMap f).1.app m = m ◁ f ∧
      BimodCatB.tensorRightHomMap (𝟙 w) = 𝟙 (BimodCatB.tensorRightHom A w) ∧
      BimodCatB.tensorRightHomMap (f ≫ g) =
        BimodCatB.tensorRightHomMap f ≫ BimodCatB.tensorRightHomMap g := by
  refine ⟨rfl, ?_, ?_⟩
  · apply TensorCat.BimoduleFunctor.hom_ext
    ext x
    exact MonoidalCategory.whiskerLeft_id x w
  · apply TensorCat.BimoduleFunctor.hom_ext
    ext x
    exact MonoidalCategory.whiskerLeft_comp x f g

/-- The 3-morphisms between the 2-morphisms that tensor on the right with `w` and with `w'`
are the morphisms from `w` to `w'`: every 3-morphism has components `m ◁ f` for exactly one
`f`. -/
theorem BimodCatB.existsUnique_tensorRightHom_app (A : BrTensCat k) {w w' : A.carrier}
    (η : BimodCatB.tensorRightHom A w ⟶ BimodCatB.tensorRightHom A w') :
    ∃! f : w ⟶ w', ∀ m : A.carrier, η.1.app m = m ◁ f := by
  refine ⟨(λ_ w).inv ≫ η.1.app (𝟙_ A.carrier) ≫ (λ_ w').hom, fun m => ?_, fun g hg => ?_⟩
  · exact tensorRight_app_eq_whiskerLeft_of_associator (C := A.carrier) (w := w) (w' := w')
      η.1 η.2.1 m
  · have h : η.1.app (𝟙_ A.carrier) = 𝟙_ A.carrier ◁ g := hg (𝟙_ A.carrier)
    have h' : (λ_ w).inv ≫ (𝟙_ A.carrier ◁ g) ≫ (λ_ w').hom = g := by monoidal
    exact h'.symm.trans (congrArg (fun t => (λ_ w).inv ≫ t ≫ (λ_ w').hom) h.symm)

/-- The functor underlying a 2-morphism is additive, `k`-linear and preserves small
colimits: it is a 1-morphism of `Pr`. -/
theorem BimodCatB.Hom.isCocontinuousLinear {M N : BimodCatB C D} (F : M ⟶ N) :
    IsCocontinuousLinear k F.toBimoduleFunctor.toFunctor :=
  ⟨F.toBimoduleFunctor.isRightExactLinear.1, F.toBimoduleFunctor.isRightExactLinear.2.1,
    F.preservesColimits⟩

/-- Every bimodule functor between the underlying bimodule categories underlies a 2-morphism: a
right exact linear functor that commutes with the actions preserves all small colimits. -/
theorem BimodCatB.exists_hom_toBimoduleFunctor_eq {M N : BimodCatB C D}
    (F : TensorCat.BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) :
    ∃ G : M ⟶ N, G.toBimoduleFunctor = F := by
  have := C.isPrTensor.locallyPresentable
  have := M.isLocallyPresentable
  exact ⟨⟨F, (PrTensorLemmas.isCocontinuousLinear_of_leftLinear M.leftAction_bilinear
    N.leftAction_bilinear F.toFunctor F.isRightExactLinear).2.2⟩, rfl⟩

/-- A 2-morphism sends a colimit cocone to a colimit cocone. -/
theorem BimodCatB.Hom.nonempty_isColimit_mapCocone {M N : BimodCatB C D} (F : M ⟶ N)
    {J : Type u} [Category.{u} J] {K : J ⥤ M.carrier} (t : Cocone K) (ht : IsColimit t) :
    Nonempty (IsColimit (F.toBimoduleFunctor.toFunctor.mapCocone t)) := by
  have := F.preservesColimits
  exact ⟨isColimitOfPreserves F.toBimoduleFunctor.toFunctor ht⟩

/-- Whiskering in the bicategory of bimodule categories is whiskering of natural
transformations: `F ◁ η` has the components of `η` at the values of `F`, and `θ ▷ G` has the
images under `G` of the components of `θ`. -/
theorem BimodCatB.whisker_app {M N P : BimodCatB C D} {F F' : M ⟶ N} {G G' : N ⟶ P}
    (θ : F ⟶ F') (η : G ⟶ G') (m : M.carrier) :
    (Bicategory.whiskerLeft F η).1.app m = η.1.app (F.toBimoduleFunctor.toFunctor.obj m) ∧
      (Bicategory.whiskerRight θ G).1.app m =
        G.toBimoduleFunctor.toFunctor.map (θ.1.app m) :=
  ⟨rfl, rfl⟩

/-- The horizontal composite of two 3-morphisms `θ : F ⟶ F'` and `η : G ⟶ G'` has the
components `G (θ m) ≫ η (F' m)`. -/
theorem BimodCatB.whiskerRight_comp_whiskerLeft_app {M N P : BimodCatB C D} {F F' : M ⟶ N}
    {G G' : N ⟶ P} (θ : F ⟶ F') (η : G ⟶ G') (m : M.carrier) :
    (Bicategory.whiskerRight θ G ≫ Bicategory.whiskerLeft F' η).1.app m =
      G.toBimoduleFunctor.toFunctor.map (θ.1.app m) ≫
        η.1.app (F'.toBimoduleFunctor.toFunctor.obj m) :=
  rfl

/-- The associator and the unitors of the bicategory of bimodule categories have identity
components: composition of 2-morphisms is strictly associative and unital on the underlying
functors. -/
theorem BimodCatB.associator_unitor_app {M N P Q : BimodCatB C D} (F : M ⟶ N) (G : N ⟶ P)
    (H : P ⟶ Q) (m : M.carrier) :
    (Bicategory.associator F G H).hom.1.app m =
        𝟙 (H.toBimoduleFunctor.toFunctor.obj
          (G.toBimoduleFunctor.toFunctor.obj (F.toBimoduleFunctor.toFunctor.obj m))) ∧
      (Bicategory.leftUnitor F).hom.1.app m = 𝟙 (F.toBimoduleFunctor.toFunctor.obj m) ∧
      (Bicategory.rightUnitor F).hom.1.app m = 𝟙 (F.toBimoduleFunctor.toFunctor.obj m) :=
  ⟨rfl, rfl, rfl⟩

/-- An isomorphism of 2-morphisms is a natural isomorphism of the underlying functors: its
components are isomorphisms. -/
theorem BimodCatB.isIso_app_of_iso {M N : BimodCatB C D} {F G : M ⟶ N} (e : F ≅ G)
    (m : M.carrier) : IsIso (e.hom.1.app m) :=
  ⟨⟨e.inv.1.app m, (BimodCatB.Hom.comp_val_app e.hom e.inv m).symm.trans
      ((congrArg (fun η : F ⟶ F => η.1.app m) e.hom_inv_id).trans
        (BimodCatB.Hom.id_val_app F m)),
    (BimodCatB.Hom.comp_val_app e.inv e.hom m).symm.trans
      ((congrArg (fun η : G ⟶ G => η.1.app m) e.inv_hom_id).trans
        (BimodCatB.Hom.id_val_app G m))⟩⟩

/-- The 3-morphisms between two 2-morphisms are the natural transformations of the
underlying functors that commute with the lineators of both actions: a 3-morphism is
determined by its natural transformation, and the natural transformations that occur are
the bimodule transformations. -/
theorem BimodCatB.hom_injective_range {M N : BimodCatB C D} (F G : M ⟶ N) :
    Function.Injective (fun η : F ⟶ G => η.1) ∧
      Set.range (fun η : F ⟶ G => η.1) =
        {η | IsBimoduleTransformation C.carrier D.carrier η} :=
  ⟨fun _ _ h => Subtype.ext h, Set.ext fun η => ⟨fun ⟨θ, hθ⟩ => hθ ▸ θ.2, fun h => ⟨⟨η, h⟩, rfl⟩⟩⟩

/-- Identities and composites of 3-morphisms are those of natural transformations. -/
theorem BimodCatB.hom_id_comp_app {M N : BimodCatB C D} {F G H : M ⟶ N} (η : F ⟶ G) (θ : G ⟶ H)
    (m : M.carrier) :
    (𝟙 F : F ⟶ F).1.app m = 𝟙 (F.toBimoduleFunctor.toFunctor.obj m) ∧
      (η ≫ θ).1.app m = η.1.app m ≫ θ.1.app m :=
  ⟨rfl, rfl⟩

/-- A 3-endomorphism of the identity 2-morphism of a regular bimodule category is determined
by its component at the unit object: its component at `x` is `x ⊗ -` applied to that
component, up to the right unitor. So not every natural transformation of the identity
functor is a 3-morphism. -/
theorem BimodCatB.end_id_regular_app (C : TensCat k)
    (η : (𝟙 (BimodCatB.regular C) : BimodCatB.regular C ⟶ BimodCatB.regular C) ⟶
      𝟙 (BimodCatB.regular C)) (x : C.carrier) :
    η.1.app x = (ρ_ x).inv ≫ x ◁ η.1.app (𝟙_ C.carrier) ≫ (ρ_ x).hom := by
  have h₁ : x ◁ η.1.app (𝟙_ C.carrier) = η.1.app (x ⊗ 𝟙_ C.carrier) := by
    have h := η.2.1 x (𝟙_ C.carrier)
    change 𝟙 _ ≫ x ◁ η.1.app (𝟙_ C.carrier) = η.1.app (x ⊗ 𝟙_ C.carrier) ≫ 𝟙 _ at h
    rwa [Category.id_comp, Category.comp_id] at h
  have h₂ : (ρ_ x).hom ≫ η.1.app x = η.1.app (x ⊗ 𝟙_ C.carrier) ≫ (ρ_ x).hom :=
    η.1.naturality (ρ_ x).hom
  exact ((Iso.eq_inv_comp (ρ_ x)).2 h₂).trans
    (congrArg (fun f => (ρ_ x).inv ≫ f ≫ (ρ_ x).hom) h₁.symm)

/-- The 3-endomorphisms of the identity 2-morphism of a regular bimodule category embed in
the endomorphisms of the unit object, compatibly with identities and composition: the
component at the unit object determines such a 3-endomorphism. -/
theorem BimodCatB.exists_injective_end_id_regular (C : TensCat k) :
    ∃ φ : ((𝟙 (BimodCatB.regular C) : BimodCatB.regular C ⟶ BimodCatB.regular C) ⟶
        𝟙 (BimodCatB.regular C)) → (𝟙_ C.carrier ⟶ 𝟙_ C.carrier),
      Function.Injective φ ∧ φ (𝟙 _) = 𝟙 _ ∧ ∀ η θ, φ (η ≫ θ) = φ η ≫ φ θ := by
  refine ⟨fun η => η.1.app (𝟙_ C.carrier), fun η θ h => ?_, rfl, fun η θ => rfl⟩
  apply TensorCat.BimoduleFunctor.hom_ext
  ext x
  rw [BimodCatB.end_id_regular_app C η x, BimodCatB.end_id_regular_app C θ x]
  exact congrArg (fun f => (ρ_ x).inv ≫ x ◁ f ≫ (ρ_ x).hom) h

/-- Every scalar is a 3-endomorphism of the identity 2-morphism of every bimodule category:
multiplication by the scalar on each object. -/
theorem BimodCatB.exists_end_id_app_smul (M : BimodCatB C D) (a : k) :
    ∃ η : (𝟙 M : M ⟶ M) ⟶ 𝟙 M, ∀ m : M.carrier, η.1.app m = a • 𝟙 m :=
  ⟨BimodCatB.scalar M a, fun _ => rfl⟩

/-- Not every natural transformation between the functors underlying two 2-morphisms is a
3-morphism. On the representations of the group with two elements, the action of the
non-trivial element is a natural transformation of the identity functor; it is the identity
on the unit object and not on the representation on functions, so it is no 3-endomorphism
of the identity 2-morphism of the regular bimodule category. -/
theorem BimodCatB.exists_natTrans_ne_hom (k : Type u) [Field k] :
    ∃ (C : TensCat k) (θ : 𝟭 C.carrier ⟶ 𝟭 C.carrier),
      ∀ η : (𝟙 (BimodCatB.regular C) : BimodCatB.regular C ⟶ BimodCatB.regular C) ⟶
        𝟙 (BimodCatB.regular C), η.1 ≠ θ := by
  classical
  let C : TensCat k :=
    { carrier := Action (ModuleCat.{u} k) ℤˣ
      isPrTensor := PrTensorLemmas.isPrTensor_action k ℤˣ }
  let θ : 𝟭 (Action (ModuleCat.{u} k) ℤˣ) ⟶ 𝟭 (Action (ModuleCat.{u} k) ℤˣ) :=
    { app := fun X => ⟨X.ρ (-1), fun h => by
        have h₁ := X.ρ.map_mul h (-1)
        have h₂ := X.ρ.map_mul (-1) h
        rw [mul_comm (-1) h] at h₂
        exact (h₁.symm.trans h₂).symm⟩
      naturality := fun X Y f => by
        ext : 1
        exact (f.comm (-1)).symm }
  refine ⟨C, θ, fun η hη => ?_⟩
  have h := BimodCatB.end_id_regular_app C η (PrTensorLemmas.functionRep k ℤˣ)
  rw [hη] at h
  have h1 : θ.app (𝟙_ (Action (ModuleCat.{u} k) ℤˣ)) =
      𝟙 (𝟙_ (Action (ModuleCat.{u} k) ℤˣ)) := by
    ext : 1
    rfl
  have h2 : θ.app (PrTensorLemmas.functionRep k ℤˣ) =
      𝟙 (PrTensorLemmas.functionRep k ℤˣ) := by
    refine h.trans ?_
    change (ρ_ _).inv ≫ _ ◁ θ.app (𝟙_ (Action (ModuleCat.{u} k) ℤˣ)) ≫ (ρ_ _).hom = _
    rw [h1, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  have h3 := congrArg
    (fun f : PrTensorLemmas.functionRep k ℤˣ ⟶ PrTensorLemmas.functionRep k ℤˣ =>
      f.hom.hom (Pi.single (1 : ℤˣ) (1 : k)) 1) h2
  change ((PrTensorLemmas.functionRep k ℤˣ).ρ (-1)).hom (Pi.single (1 : ℤˣ) (1 : k)) 1 =
    (Pi.single (1 : ℤˣ) (1 : k) : ℤˣ → k) 1 at h3
  rw [PrTensorLemmas.functionRep_ρ_apply, one_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide)] at h3
  exact zero_ne_one h3

end Hom

section VectHom

variable (k : Type u) [Field k]

/-- The 3-endomorphisms of the identity 2-morphism of the regular bimodule category of
vector spaces are the scalars: each of them is multiplication by exactly one scalar. -/
theorem BimodCatB.existsUnique_scalar_end_id_regular_vect
    (η : (𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat) :
      BimodCatB.regular (BrTensCat.vect k).toTensCat ⟶ _) ⟶ 𝟙 _) :
    ∃! a : k, ∀ V : ModuleCat.{u} k, η.1.app V = a • 𝟙 V := by
  obtain ⟨a, ha⟩ := exists_smul_eq_of_natTrans_id_moduleCat (k := k) η.1
  refine ⟨a, ha, fun b hb => ?_⟩
  have h := congrArg (fun f => ModuleCat.Hom.hom f (1 : k))
    ((hb (𝟙_ (ModuleCat.{u} k))).symm.trans (ha (𝟙_ (ModuleCat.{u} k))))
  simpa using h

/-- The internal Hom functor out of the space of finitely supported sequences does not
preserve colimits, and it underlies no 2-morphism of the regular bimodule category of vector
spaces. -/
theorem BimodCatB.Hom.isEmpty_iso_ihom_finsupp
    (F : BimodCatB.regular (BrTensCat.vect k).toTensCat ⟶
      BimodCatB.regular (BrTensCat.vect k).toTensCat) :
    IsEmpty (F.toBimoduleFunctor.toFunctor ≅
      (ihom (ModuleCat.of k (ℕ →₀ k)) : ModuleCat.{u} k ⥤ ModuleCat.{u} k)) := by
  refine ⟨fun e => PrTensorLemmas.not_exists_adjunction_tensorLeft_finsupp k
    ⟨ihom (ModuleCat.of k (ℕ →₀ k)), ihom.adjunction _, ?_⟩⟩
  exact @preservesColimits_of_natIso (ModuleCat.{u} k) _ (ModuleCat.{u} k) _ _ _ e
    F.preservesColimits

/-- A 2-morphism need not preserve limits: tensoring with the space of finitely supported
sequences is a 2-morphism of the regular bimodule category of vector spaces, and it does not
preserve infinite products. -/
theorem BimodCatB.Hom.exists_not_preservesLimitsOfSize :
    ∃ F : BimodCatB.regular (BrTensCat.vect k).toTensCat ⟶
        BimodCatB.regular (BrTensCat.vect k).toTensCat,
      ¬ PreservesLimitsOfSize.{u, u} F.toBimoduleFunctor.toFunctor :=
  ⟨BimodCatB.tensorRightHom (BrTensCat.vect k) (ModuleCat.of k (ℕ →₀ k)),
    PrTensorLemmas.not_preservesLimitsOfSize_tensorRight_finsupp k⟩

end VectHom

section FiniteSetting

open SharedLemmasB

/-- The compact objects of the tensor category of vector spaces are the finite-dimensional ones,
and they form a finite tensor category. -/
theorem isCompactlyFinite_vect (k : Type u) [Field k] :
    IsCompactlyFinite (BrTensCat.vect k).toTensCat := by
  have h : ObjectProperty.isFinitelyPresentable.{u} (ModuleCat.{u} k) = ModuleCat.isFG k := by
    ext V
    exact ⟨PrTensorLemmas.finite_of_isFinitelyPresentable k V,
      fun h => haveI : Module.Finite k V := h
        PrTensorLemmas.isFinitelyPresentable_of_finite k V⟩
  have h₁ : (ObjectProperty.isFinitelyPresentable.{u} (ModuleCat.{u} k)).IsMonoidal := by
    rw [h]
    infer_instance
  refine ⟨⟨PrTensorLemmas.isLocallyFinitelyPresentable_moduleCat k, h₁.prop_unit,
    h₁.prop_tensor⟩, ?_, ?_⟩
  · change IsFiniteAbelian k
      (ObjectProperty.isFinitelyPresentable.{u} (ModuleCat.{u} k)).FullSubcategory
    rw [h]
    exact fgModuleCat_isFiniteAbelian
  · change Nonempty (RigidCategory
      (ObjectProperty.isFinitelyPresentable.{u} (ModuleCat.{u} k)).FullSubcategory)
    revert h₁
    rw [h]
    intro h₁
    exact fgModuleCat_nonempty_rigidCategory

/-- Link with `TensorCat.FinBimodCat.bicategory`, the bicategory of finite bimodule categories.
Let the compact objects of `C` and `D` form finite tensor categories, as for vector spaces, and
those of `M`, `N` and `P` finite bimodule categories over them. Restriction to compact objects is
an equivalence from the 2-morphisms `M ⟶ N` that preserve compact objects to the 2-morphisms
between the finite bimodule categories, and it takes identities to identities and composites to
composites. -/
theorem BimodCatB.isEquivalence_finiteRestriction {k : Type u} [Field k] {C D : TensCat k}
    {hC : IsCompactlyFinite C} {hD : IsCompactlyFinite D} {M N P : BimodCatB C D}
    (hM : IsCompactlyFiniteBimod hC hD M) (hN : IsCompactlyFiniteBimod hC hD N)
    (hP : IsCompactlyFiniteBimod hC hD P) :
    (finiteRestriction hM hN).IsEquivalence ∧
      (finiteRestriction hM hM).obj ⟨𝟙 M, fun _ h => h⟩ = 𝟙 (finiteCompactBimod hM) ∧
      ∀ (F : (preservesCompact M N).FullSubcategory) (G : (preservesCompact N P).FullSubcategory),
        (finiteRestriction hM hP).obj ⟨F.obj ≫ G.obj, fun X h => G.property _ (F.property X h)⟩ =
          (finiteRestriction hM hN).obj F ≫ (finiteRestriction hN hP).obj G :=
  ⟨SharedLemmasB.isEquivalence_finiteRestriction hM hN, rfl, fun _ _ => rfl⟩

end FiniteSetting

section RelativeProductTests

open scoped ZeroObject

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction C M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
variable {Q' : Type (u + 1)} [Category.{u} Q'] [Preadditive Q'] [Linear k Q']

/-- A relative Deligne–Kelly tensor product is a locally presentable category and its
universal functor is cocontinuous and linear in each variable. -/
theorem relativeProduct_isLocallyPresentable {B : BalancedFunctor k C M N Q}
    (h : IsRelativeDeligneKellyProduct k B) :
    IsLocallyPresentable.{u} Q ∧ IsCocontinuousBilinear k B.functor :=
  ⟨h.isLocallyPresentable, h.isCocontinuousBilinear⟩

/-- The target of a relative Deligne–Kelly tensor product has all small colimits. -/
theorem relativeProduct_hasColimits {B : BalancedFunctor k C M N Q}
    (h : IsRelativeDeligneKellyProduct k B) : HasColimitsOfSize.{u, u} Q := by
  obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal (C := Q)
    (self := h.isLocallyPresentable)
  infer_instance

/-- A right and a left module category over a tensor category have a relative Deligne–Kelly tensor
product, whenever the two actions are cocontinuous and linear in each variable. -/
theorem exists_isRelativeDeligneKellyProduct (A : TensCat k) [MonoidalRightAction A.carrier M]
    [IsLocallyPresentable.{u} M] [MonoidalLeftAction A.carrier N] [IsLocallyPresentable.{u} N]
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction A.carrier M))
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A.carrier N)) :
    ∃ (P : Type (u + 1)) (_ : Category.{u} P) (_ : Preadditive P) (_ : Linear k P)
      (B : BalancedFunctor k A.carrier M N P), IsRelativeDeligneKellyProduct k B :=
  have := A.isPrTensor.locallyPresentable
  FurtherNotions.KellyProduct.exists_isRelativeDeligneKellyProduct hM hN

/-- The factorization property: every cocontinuous balanced functor from `M × N` to a
locally presentable category is isomorphic, as a balanced functor, to the universal one
followed by a cocontinuous linear functor. -/
theorem relativeProduct_exists_factorization {B : BalancedFunctor k C M N Q}
    (h : IsRelativeDeligneKellyProduct k B) {L : Type (u + 1)} [Category.{u} L]
    [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
    (F : BalancedFunctor k C M N L) (hF : IsCocontinuousBilinear k F.functor) :
    ∃ (G : Q ⥤ L) (hG : IsCocontinuousLinear k G),
      Nonempty (B.postcomp G hG.isRightExactLinear ≅ F) :=
  h.exists_factorization F hF

/-- The objects `B (m, n)` detect natural transformations between cocontinuous linear
functors on a relative Deligne–Kelly tensor product. -/
theorem relativeProduct_natTrans_ext {B : BalancedFunctor k C M N Q}
    (h : IsRelativeDeligneKellyProduct k B) {L : Type (u + 1)} [Category.{u} L]
    [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L] {G G' : Q ⥤ L}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G') (θ θ' : G ⟶ G')
    (hθ : ∀ (m : M) (n : N),
      θ.app ((B.functor.obj m).obj n) = θ'.app ((B.functor.obj m).obj n)) : θ = θ' :=
  h.natTrans_ext hG hG' θ θ' hθ

/-- The factorization is unique up to isomorphism. -/
theorem relativeProduct_factorization_unique {B : BalancedFunctor k C M N Q}
    (h : IsRelativeDeligneKellyProduct k B) {L : Type (u + 1)} [Category.{u} L]
    [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L] {G G' : Q ⥤ L}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (e : B.postcomp G hG.isRightExactLinear ≅ B.postcomp G' hG'.isRightExactLinear) :
    Nonempty (G ≅ G') :=
  h.factorization_unique hG hG' e

/-- Every balanced transformation between two composites of a universal balanced functor
with cocontinuous linear functors is induced by exactly one natural transformation of these
functors. -/
theorem relativeProduct_existsUnique_natTrans {B : BalancedFunctor k C M N Q}
    (h : IsRelativeDeligneKellyProduct k B) {L : Type (u + 1)} [Category.{u} L]
    [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L] {G G' : Q ⥤ L}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (β : B.postcomp G hG.isRightExactLinear ⟶ B.postcomp G' hG'.isRightExactLinear) :
    ∃! θ : G ⟶ G', ∀ (m : M) (n : N),
      θ.app ((B.functor.obj m).obj n) = (β.natTrans.app m).app n :=
  h.existsUnique_natTrans hG hG' β

/-- The relative Deligne–Kelly tensor product is unique up to equivalence: two universal
cocontinuous balanced functors out of `M × N` differ by a cocontinuous linear equivalence of
their targets. -/
theorem relativeProduct_exists_equivalence {B : BalancedFunctor k C M N Q}
    {B' : BalancedFunctor k C M N Q'} (h : IsRelativeDeligneKellyProduct k B)
    (h' : IsRelativeDeligneKellyProduct k B') :
    ∃ (e : Q ≌ Q') (he : IsCocontinuousLinear k e.functor),
      Nonempty (B.postcomp e.functor he.isRightExactLinear ≅ B') :=
  h.exists_equivalence h'

/-- A universal cocontinuous balanced functor vanishes at no pair of objects at which some
cocontinuous balanced functor to a locally presentable category does not vanish. -/
theorem relativeProduct_not_isZero_obj {B : BalancedFunctor k C M N Q}
    (h : IsRelativeDeligneKellyProduct k B) {L : Type (u + 1)} [Category.{u} L]
    [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
    (F : BalancedFunctor k C M N L) (hF : IsCocontinuousBilinear k F.functor) {m : M} {n : N}
    (hFmn : ¬ IsZero ((F.functor.obj m).obj n)) : ¬ IsZero ((B.functor.obj m).obj n) := by
  intro hB
  obtain ⟨G, hG, ⟨e⟩⟩ := h.exists_factorization F hF
  have := hG.1
  exact hFmn ((G.map_isZero hB).of_iso
    (((BalancedFunctor.functorIso e).app m).app n).symm)

end RelativeProductTests

section VectTests

open scoped ZeroObject

variable (k : Type u) [Field k]

/-- The tensor product `Vect × Vect → Vect` of all vector spaces, balanced by the associator,
is a relative Deligne–Kelly tensor product of `Vect` with itself over `Vect`. -/
theorem isRelativeDeligneKellyProduct_tensor_vect :
    ∃ (B : BalancedFunctor k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k)
        (ModuleCat.{u} k)) (e : B.functor ≅ curriedTensor (ModuleCat.{u} k)),
      (∀ X Y Z : ModuleCat.{u} k,
        (B.balancing X Y Z).hom ≫ (e.hom.app X).app (Y ⊗ Z) =
          (e.hom.app (X ⊗ Y)).app Z ≫ (α_ X Y Z).hom) ∧
        IsRelativeDeligneKellyProduct k B := by
  refine ⟨BalancedFunctor.ofLeftAction k (ModuleCat.{u} k) (ModuleCat.{u} k)
      (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor.isRightExactBilinear,
    Iso.refl _, fun X Y Z => ?_,
    isRelativeDeligneKellyProduct_ofLeftAction
      (PrTensorLemmas.isLocallyPresentable_moduleCat k)
      (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor⟩
  change (α_ X Y Z).hom ≫ 𝟙 _ = 𝟙 _ ≫ (α_ X Y Z).hom
  rw [Category.comp_id, Category.id_comp]

/-- The same balanced functor is a relative Deligne tensor product in the sense of abelian
categories and right exact functors: on this example the universal property among
cocontinuous functors to locally presentable categories and the one among right exact
functors to abelian categories hold together. -/
theorem isRelativeDeligneProduct_tensor_vect_all :
    ∃ (B : BalancedFunctor k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k)
        (ModuleCat.{u} k)) (_ : B.functor ≅ curriedTensor (ModuleCat.{u} k)),
      IsRelativeDeligneKellyProduct k B ∧ IsRelativeDeligneProduct k B :=
  ⟨BalancedFunctor.ofLeftAction k (ModuleCat.{u} k) (ModuleCat.{u} k)
      (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor.isRightExactBilinear,
    Iso.refl _,
    isRelativeDeligneKellyProduct_ofLeftAction
      (PrTensorLemmas.isLocallyPresentable_moduleCat k)
      (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor,
    isRelativeDeligneProduct_ofLeftAction _ ⟨inferInstance, rfl⟩⟩

/-- A cocontinuous balanced functor `Vect × Vect → Vect` that vanishes at the pair of
one-dimensional spaces is not a relative Deligne–Kelly tensor product of `Vect` with itself
over `Vect`. -/
theorem not_isRelativeDeligneKellyProduct_of_isZero_vect
    (B : BalancedFunctor k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k)
      (ModuleCat.{u} k))
    (hB : IsZero ((B.functor.obj (𝟙_ (ModuleCat.{u} k))).obj (𝟙_ (ModuleCat.{u} k)))) :
    ¬ IsRelativeDeligneKellyProduct k B := by
  intro h
  obtain ⟨T, e, -, hT'⟩ := isRelativeDeligneKellyProduct_tensor_vect k
  have := PrTensorLemmas.isLocallyPresentable_moduleCat k
  refine relativeProduct_not_isZero_obj h T hT'.isCocontinuousBilinear (fun hz => ?_) hB
  have h0 : IsZero (𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ (ModuleCat.{u} k)) :=
    hz.of_iso ((e.app _).app _).symm
  have h1 : IsZero (𝟙_ (ModuleCat.{u} k)) := h0.of_iso (λ_ (𝟙_ (ModuleCat.{u} k))).symm
  have h2 := congrArg (fun f => f.hom (1 : k)) (h1.eq_of_src (𝟙 _) 0)
  simp at h2

/-- There is a balanced functor `Vect × Vect → Vect` that is not a relative Deligne–Kelly
tensor product: the one that sends every pair of spaces to the zero space. -/
theorem exists_not_isRelativeDeligneKellyProduct_vect :
    ∃ B : BalancedFunctor k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k)
        (ModuleCat.{u} k),
      (∀ X Y : ModuleCat.{u} k, IsZero ((B.functor.obj X).obj Y)) ∧
        ¬ IsRelativeDeligneKellyProduct k B := by
  obtain ⟨T, -, -, -⟩ := isRelativeDeligneKellyProduct_tensor_vect k
  refine ⟨T.postcomp ((Functor.const _).obj (0 : ModuleCat.{u} k))
    (isRightExactLinear_const_of_isZero (isZero_zero _)), fun X Y => isZero_zero _, ?_⟩
  exact not_isRelativeDeligneKellyProduct_of_isZero_vect k _ (isZero_zero _)

end VectTests

section CompositeTests

variable {k : Type u} [Field k]

/-- Any bimodule categories `M`, from `A` to `B`, and `N`, from `B` to `C`, have a composite. -/
theorem BimodCatB.exists_composite {A B C : TensCat k} (M : BimodCatB A B) (N : BimodCatB B C) :
    ∃ Q : BimodCatB A C, Nonempty (BimodCatB.Composite M N Q) :=
  FurtherNotions.KellyProduct.exists_composite M N

/-- The right unit law of the composition of bimodule categories: the right action
`M × D → M`, balanced by the inverse associator of the action and with the middle associator
and the associator of the action as lineators, presents `M` as the composite of `M` and the
regular bimodule category of `D`. -/
theorem BimodCatB.Composite.ofRightAction_apply {C D : TensCat k} (M : BimodCatB C D)
    (c : C.carrier) (m : M.carrier) (d d' : (BimodCatB.regular D).carrier) :
    ((BimodCatB.Composite.ofRightAction M).functor.functor.obj m).obj d = m ⊙ᵣ d ∧
      (BimodCatB.Composite.ofRightAction M).functor.balancing m d d' = (αᵣ m d d').symm ∧
      δₗ ((BimodCatB.Composite.ofRightAction M).functor.functor.flip.obj d) c m =
        (BimoduleCategory.middleAssocIso c m d).hom ∧
      δᵣ ((BimodCatB.Composite.ofRightAction M).functor.functor.obj m) d d' =
        (αᵣ m d d').hom :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The left unit law of the composition of bimodule categories: the left action
`C × M → M`, balanced by the associator of the action and with the associator of the action
and the inverse middle associator as lineators, presents `M` as the composite of the regular
bimodule category of `C` and `M`. -/
theorem BimodCatB.Composite.ofLeftAction_apply {C D : TensCat k} (M : BimodCatB C D)
    (c c' : (BimodCatB.regular C).carrier) (m : M.carrier) (d : D.carrier) :
    ((BimodCatB.Composite.ofLeftAction M).functor.functor.obj c).obj m = c ⊙ₗ m ∧
      (BimodCatB.Composite.ofLeftAction M).functor.balancing c c' m = αₗ c c' m ∧
      δₗ ((BimodCatB.Composite.ofLeftAction M).functor.functor.flip.obj m) c c' =
        (αₗ c c' m).hom ∧
      δᵣ ((BimodCatB.Composite.ofLeftAction M).functor.functor.obj c) m d =
        (BimoduleCategory.middleAssocIso c m d).inv :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The regular bimodule category is a two-sided unit for the composition of bimodule
categories. -/
theorem BimodCatB.nonempty_composite_regular {C D : TensCat k} (M : BimodCatB C D) :
    Nonempty (BimodCatB.Composite (BimodCatB.regular C) M M) ∧
      Nonempty (BimodCatB.Composite M (BimodCatB.regular D) M) :=
  ⟨⟨BimodCatB.Composite.ofLeftAction M⟩, ⟨BimodCatB.Composite.ofRightAction M⟩⟩

/-- The composite of two bimodule categories is unique up to equivalence: two presentations
of composites of the same pair differ by a cocontinuous linear equivalence of the underlying
categories that carries one universal balanced functor to the other. -/
theorem BimodCatB.Composite.exists_equivalence {A B C : TensCat k} {M : BimodCatB A B}
    {N : BimodCatB B C} {Q Q' : BimodCatB A C} (T : BimodCatB.Composite M N Q)
    (T' : BimodCatB.Composite M N Q') :
    ∃ (e : Q.carrier ≌ Q'.carrier) (he : IsCocontinuousLinear k e.functor),
      Nonempty (T.functor.postcomp e.functor he.isRightExactLinear ≅ T'.functor) :=
  T.isRelativeDeligneKellyProduct.exists_equivalence T'.isRelativeDeligneKellyProduct

/-- A composite of a bimodule category `M` with a regular bimodule category has underlying
category equivalent to that of `M`. -/
theorem BimodCatB.Composite.nonempty_equivalence_of_regular {C D : TensCat k}
    {M Q : BimodCatB C D} (T : BimodCatB.Composite M (BimodCatB.regular D) Q) :
    Nonempty (Q.carrier ≌ M.carrier) := by
  obtain ⟨e, -, -⟩ := T.exists_equivalence (BimodCatB.Composite.ofRightAction M)
  exact ⟨e⟩

/-- The universal functor of a composite commutes with the outer actions: the action of `A`
on the first variable and the action of `C` on the second variable pass to the composite. -/
theorem BimodCatB.Composite.nonempty_lineators {A B C : TensCat k} {M : BimodCatB A B}
    {N : BimodCatB B C} {Q : BimodCatB A C} (T : BimodCatB.Composite M N Q) (a : A.carrier)
    (m : M.carrier) (n : N.carrier) (c : C.carrier) :
    Nonempty ((T.functor.functor.obj (a ⊙ₗ m)).obj n ≅ a ⊙ₗ (T.functor.functor.obj m).obj n) ∧
      Nonempty ((T.functor.functor.obj m).obj (n ⊙ᵣ c) ≅ (T.functor.functor.obj m).obj n ⊙ᵣ c) :=
  ⟨⟨(Functor.LeftLinear.μₗIso (T.functor.functor.flip.obj n) a m).symm⟩,
    ⟨(Functor.RightLinear.μᵣIso (T.functor.functor.obj m) n c).symm⟩⟩

/-- A composite `Q` of a bimodule category `M` with a regular bimodule category is equivalent
to `M` as a bimodule category: there is a 1-morphism `G` from `M` to `Q` whose underlying
functor is an equivalence and is isomorphic to `m ↦ m ⊠ 𝟙`, in such a way that the left
lineators of `G` become the left lineators of the composite and its right lineators become
the balancing `(m ⊙ᵣ d) ⊠ 𝟙 ≅ m ⊠ (d ⊗ 𝟙)` followed by the unitors of `D` and the right
lineator `m ⊠ (𝟙 ⊗ d) ≅ (m ⊠ 𝟙) ⊙ᵣ d` of the composite. -/
theorem BimodCatB.Composite.exists_hom_tensorUnit {C D : TensCat k} {M Q : BimodCatB C D}
    (T : BimodCatB.Composite M (BimodCatB.regular D) Q) :
    ∃ (G : M ⟶ Q)
      (e : G.toBimoduleFunctor.toFunctor ≅ T.functor.functor.flip.obj (𝟙_ D.carrier)),
      (∀ (a : C.carrier) (m : M.carrier),
        δₗ G.toBimoduleFunctor.toFunctor a m ≫ a ⊴ₗ e.hom.app m =
          e.hom.app (a ⊙ₗ m) ≫ δₗ (T.functor.functor.flip.obj (𝟙_ D.carrier)) a m) ∧
      (∀ (m : M.carrier) (d : D.carrier),
        δᵣ G.toBimoduleFunctor.toFunctor m d ≫ e.hom.app m ⊵ᵣ d =
          e.hom.app (m ⊙ᵣ d) ≫ (T.functor.balancing m d (𝟙_ D.carrier)).hom ≫
            (T.functor.functor.obj m).map ((ρ_ d).hom ≫ (λ_ d).inv) ≫
              δᵣ (T.functor.functor.obj m) (𝟙_ D.carrier) d) ∧
      G.toBimoduleFunctor.toFunctor.IsEquivalence := by
  refine ⟨T.tensorUnitHom, Iso.refl _, fun a m => ?_, fun m d => ?_, T.isEquivalence_tensorUnit⟩
  · change δₗ (T.functor.functor.flip.obj (𝟙_ D.carrier)) a m ≫
        a ⊴ₗ 𝟙 ((T.functor.functor.obj m).obj (𝟙_ D.carrier)) =
      𝟙 _ ≫ δₗ (T.functor.functor.flip.obj (𝟙_ D.carrier)) a m
    exact (congrArg (δₗ (T.functor.functor.flip.obj (𝟙_ D.carrier)) a m ≫ ·)
      (MonoidalLeftAction.actionHomRight_id a _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)
  · change ((T.functor.balancing m d (𝟙_ D.carrier)).hom ≫
          (T.functor.functor.obj m).map ((ρ_ d).hom ≫ (λ_ d).inv) ≫
            δᵣ (T.functor.functor.obj m) (𝟙_ D.carrier) d) ≫
        𝟙 ((T.functor.functor.obj m).obj (𝟙_ D.carrier)) ⊵ᵣ d =
      𝟙 _ ≫ (T.functor.balancing m d (𝟙_ D.carrier)).hom ≫
        (T.functor.functor.obj m).map ((ρ_ d).hom ≫ (λ_ d).inv) ≫
          δᵣ (T.functor.functor.obj m) (𝟙_ D.carrier) d
    exact (congrArg (_ ≫ ·) (MonoidalRightAction.id_actionHomLeft d _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- So a composite with a regular bimodule category is equivalent to the other factor, by
`m ↦ m ⊠ 𝟙`. -/
theorem BimodCatB.Composite.exists_isEquivalence_tensorUnit {C D : TensCat k}
    {M Q : BimodCatB C D} (T : BimodCatB.Composite M (BimodCatB.regular D) Q) :
    ∃ G : M ⟶ Q, G.toBimoduleFunctor.toFunctor.IsEquivalence ∧
      Nonempty (G.toBimoduleFunctor.toFunctor ≅ T.functor.functor.flip.obj (𝟙_ D.carrier)) :=
  let ⟨G, e, _, _, h⟩ := T.exists_hom_tensorUnit
  ⟨G, h, ⟨e⟩⟩

/-- In a presentation of vector spaces as the composite of vector spaces with vector spaces,
the universal functor does not vanish at the pair of one-dimensional spaces: the zero functor
presents no composite. -/
theorem BimodCatB.Composite.not_isZero_obj_unit_vect (k : Type u) [Field k]
    (T : BimodCatB.Composite (BimodCatB.regular (BrTensCat.vect k).toTensCat)
      (BimodCatB.regular (BrTensCat.vect k).toTensCat)
      (BimodCatB.regular (BrTensCat.vect k).toTensCat)) :
    ¬ IsZero ((T.functor.functor.obj (𝟙_ (ModuleCat.{u} k))).obj (𝟙_ (ModuleCat.{u} k))) :=
  fun hz => not_isRelativeDeligneKellyProduct_of_isZero_vect k T.functor hz
    T.isRelativeDeligneKellyProduct

/-- The composition of bimodule categories is the relative Deligne–Kelly tensor product: a
balanced functor out of `M × N` is the functor of a composite, for some bimodule category
structure on its target, exactly when it is a relative Deligne–Kelly tensor product of the
right module category `M` and the left module category `N` over the middle tensor category. -/
theorem BimodCatB.isRelativeDeligneKellyProduct_iff_exists_composite {A B C : TensCat k}
    {M : BimodCatB A B} {N : BimodCatB B C} {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q]
    [Linear k Q] (U : BalancedFunctor k B.carrier M.carrier N.carrier Q) :
    IsRelativeDeligneKellyProduct k U ↔
      ∃ (_ : MonoidalLeftAction A.carrier Q) (_ : MonoidalRightAction C.carrier Q)
        (_ : BimoduleCategory A.carrier C.carrier Q) (hQ : IsLocallyPresentable.{u} Q)
        (hl : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A.carrier Q))
        (hr : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C.carrier Q)),
        ∃ T : BimodCatB.Composite M N ⟨Q, hQ, hl, hr⟩, T.functor = U := by
  constructor
  · intro h
    obtain ⟨l, r, b, hl, hr, hT⟩ :=
      BimodCatB.exists_composite_of_isRelativeDeligneKellyProduct (A := A) (C := C) h
    exact ⟨l, r, b, h.isLocallyPresentable, hl, hr, hT⟩
  · rintro ⟨l, r, b, hQ, hl, hr, T, rfl⟩
    exact T.isRelativeDeligneKellyProduct

/-- The outer actions of a composite are determined up to equivalence of bimodule categories:
two composites of the same bimodule categories are related by a bimodule functor, induced by
the identities of the factors, whose underlying functor is an equivalence. -/
theorem BimodCatB.Composite.exists_bimodule_equivalence {A B C : TensCat k} {M : BimodCatB A B}
    {N : BimodCatB B C} {Q Q' : BimodCatB A C} (T : BimodCatB.Composite M N Q)
    (T' : BimodCatB.Composite M N Q') :
    ∃ H : Q ⟶ Q',
      TensorCat.IsInducedFunctor T.functor T'.functor (𝟙 M : M ⟶ M).toBimoduleFunctor
        (𝟙 N : N ⟶ N).toBimoduleFunctor H.toBimoduleFunctor ∧
      H.toBimoduleFunctor.toFunctor.IsEquivalence :=
  T.exists_hom_isEquivalence T'

end CompositeTests

end PrTensor
