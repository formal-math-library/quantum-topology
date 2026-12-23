/-
Tests for composites of finite bimodule categories and for functors induced on composites.
-/
import Canon.Lemmas.TensorCat.ActionExact
import Canon.Lemmas.TensorCat.CommModules.Composite
import Canon.Lemmas.TensorCat.CommModules.CompositeEquiv
import Canon.Lemmas.TensorCat.CommModules.ProdFactor
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.Lemmas.TensorCat.Finite.DeligneHom
import Canon.Lemmas.TensorCat.FiniteModules.RelativeDeligne
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.FiniteModules.TensorBimodule
import Canon.Lemmas.TensorCat.FiniteModules.TensorHom
import Canon.Lemmas.TensorCat.FiniteModules.VectCoherence
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.Lemmas.TensorCat.InducedFunctorExistence
import Canon.Lemmas.TensorCat.VecG.TwistedIdentity
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.TensorCat.RelativeDeligne.Sanity
import Canon.TensorCat.TC.Adjunction
import Canon.TensorCat.TC.Bicategory.Sanity
import Canon.TensorCat.TC.Cells.Sanity
import Canon.TensorCat.TC.Composite
import Canon.TensorCat.TC.Vect

/-!
# Tests for composites of finite bimodule categories

* Unit laws: a finite bimodule category `M` from `A` to `B` is the composite of the
  identity bimodule category of `A` and `M`, and of `M` and the identity bimodule category
  of `B`, through its two actions (`Composite.leftUnit`, `Composite.rightUnit`).
* The lineators of the unit laws are the associators of the actions and the middle
  associators (`Composite.leftUnit_lineators`, `Composite.rightUnit_lineators`); in every
  composite the lineators at the unit objects are forced (`Composite.lineators_tensorUnit`),
  and the lineators are natural in both variables (`Composite.exists_natIso_leftLineator`,
  `Composite.exists_natIso_rightLineator`). The compatibility of the lineators determines
  the left lineator at `m ⊙ᵣ β` from the one at `m` (`Composite.leftLineator_balancing`),
  the right lineator at `β ⊙ₗ n` from the one at `n` (`Composite.rightLineator_balancing`),
  and the right lineator at `a ⊙ₗ m` from the one at `m`
  (`Composite.rightLineator_leftLineator`).
  The compatibility of the lineators with the balancing excludes something: for the tensor
  product of the pointed category of the group `{1, -1}` the associators are compatible, and
  no linear structures whose left lineators have the scalars `f (a m) / f m`, with `f 1 = 1`
  and `f (-1) = 2`, are (`isBimoduleBalanced_pointedSkel`, `not_isBimoduleBalanced_of_ratio`).
* The composite is unique up to an equivalence that matches the universal functors
  (`Composite.exists_equivalence`), which for finite tensor categories in the universes of
  the dualizability statements is an equivalence of bimodule categories induced by the
  identity 2-morphisms (`Composite.exists_equivalence_isInduced`), and a composite with a
  zero 1-morphism is zero; the zero bimodule category is not a composite of the identity
  bimodule category of vector spaces with itself (`Composite.isEmpty_regular_vect_zero`).
* Induced functors: the relation `Composite.IsInduced` is the relation
  `TensorCat.IsInducedFunctor` between the universal balanced functors
  (`Composite.isInduced_iff`); the identity functor of a composite is induced by the
  identity functors of the factors; the unit laws are natural
  (`Composite.isInduced_leftUnit`, `Composite.isInduced_rightUnit`); a composite of
  induced functors is induced by the composites (`Composite.IsInduced.comp`); the functors
  induced by a pair form one isomorphism class of 2-morphisms
  (`Composite.IsInduced.iff_nonempty_iso`), and every pair induces a 2-morphism, between
  finite tensor categories in the universes of the dualizability statements
  (`Composite.exists_isInduced`, `Composite.exists_forall_isInduced_iff`); on vector
  spaces the zero functor is not induced by the identity functors
  (`Composite.not_isInduced_zero`), and on the graded vector spaces of the group `{1, -1}`
  neither is the identity functor whose left lineator is twisted by the sign character
  (`Composite.not_isInduced_twistedId_signChar`). Over vector spaces a 2-morphism `H` is
  induced by `F` and `G` exactly when `H (m ⊠ n)` and `F m ⊠ G n` are naturally isomorphic
  (`Composite.isInduced_iff_nonempty_natIso_fgModuleCat`); for a module `X` over an
  algebra `S` the 2-morphism `M ↦ X ⊗ M` of modules over `R` is induced by `V ↦ X ⊗ V` and
  the identity (`Composite.isInduced_actHom_id`).
* A composite that is not a unit law: modules over a tensor product of two
  finite-dimensional algebras are the composite, over vector spaces, of the modules over
  the two algebras (`Composite.fgModuleCat`), and every composite of these two bimodule
  categories is equivalent to that one (`Composite.exists_equivalence_fgModuleCat`). In
  each of them the morphisms between products are the tensor product of the morphisms of
  the factors (`Composite.exists_linearEquiv_hom_fgModuleCat`), so that their dimensions
  multiply (`Composite.finrank_hom_fgModuleCat`,
  `Composite.finrank_end_regular_fgModuleCat`).
* Every composite over vector spaces is a Deligne tensor product of the underlying
  categories (`Composite.isDeligneTensorProduct_of_vect`); its universal functor is exact
  in each variable (`Composite.preservesFiniteLimits_obj_of_vect`,
  `Composite.preservesFiniteLimits_flip_obj_of_vect`) and satisfies the Hom formula
  (`Composite.exists_linearEquiv_hom_of_vect`).
* Composites over a base other than vector spaces: for commutative semisimple
  finite-dimensional algebras `S`, `W`, `T`, an algebra `A` over `S` and `W` and an algebra
  `B` over `W` and `T`, the modules over `A ⊗[W] B` are a composite, over the modules over
  `W`, of the modules over `A` and the modules over `B` (`Composite.nonempty_commBimod`),
  and every composite of the two is equivalent to them
  (`Composite.exists_equivalence_commBimod`). The composite depends on the actions of the
  middle category: over the pairs of vector spaces, the composite of vector spaces with the
  first action and vector spaces with the second action is zero
  (`Composite.isZero_of_prodFst_prodSnd`), and the composite of vector spaces with the
  first action on both sides is the category of vector spaces
  (`Composite.nonempty_prodFst_prodFst`).
-/

namespace TensorCat

namespace FinBimodCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, v, u} k}

/-- The universal functor of the left unit composite is the left action. -/
theorem Composite.leftUnit_functor_obj_obj (M : FinBimodCat k A B) (a : A.carrier)
    (m : M.carrier) :
    ((Composite.leftUnit M).functor.functor.obj a).obj m =
      MonoidalCategory.MonoidalLeftActionStruct.actionObj a m :=
  rfl

/-- The universal functor of the right unit composite is the right action. -/
theorem Composite.rightUnit_functor_obj_obj (M : FinBimodCat k A B) (m : M.carrier)
    (b : B.carrier) :
    ((Composite.rightUnit M).functor.functor.obj m).obj b =
      MonoidalCategory.MonoidalRightActionStruct.actionObj m b :=
  rfl

/-- The lineators of the left unit composite: for the left actions the associator of the
action, for the right actions the inverse of the middle associator. -/
theorem Composite.leftUnit_lineators (M : FinBimodCat k A B) (a : A.carrier)
    (a' : (regular A).carrier) (m : M.carrier) (b : B.carrier) :
    δₗ ((Composite.leftUnit M).functor.functor.flip.obj m) a a' = (αₗ a a' m).hom ∧
      δᵣ ((Composite.leftUnit M).functor.functor.obj a') m b =
        (BimoduleCategory.middleAssocIso (C := A.carrier) a' m b).inv :=
  ⟨rfl, rfl⟩

/-- The lineators of the right unit composite: for the left actions the middle associator,
for the right actions the associator of the action. -/
theorem Composite.rightUnit_lineators (M : FinBimodCat k A B) (a : A.carrier) (m : M.carrier)
    (b : (regular B).carrier) (b' : B.carrier) :
    δₗ ((Composite.rightUnit M).functor.functor.flip.obj b) a m =
        (BimoduleCategory.middleAssocIso (D := B.carrier) a m b).hom ∧
      δᵣ ((Composite.rightUnit M).functor.functor.obj m) b b' =
        (MonoidalRightAction.actionAssocIso (C := B.carrier) m b b').hom :=
  ⟨rfl, rfl⟩

/-- In every composite the lineators at the unit objects are forced: they are the images of
the unitors of the factors followed by the inverse unitors of the composite. -/
theorem Composite.lineators_tensorUnit {C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
    {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P) (m : M.carrier)
    (n : N.carrier) :
    δₗ (c.functor.functor.flip.obj n) (𝟙_ A.carrier) m =
        (c.functor.functor.map (λₗ m).hom).app n ≫ (λₗ ((c.functor.functor.obj m).obj n)).inv ∧
      δᵣ (c.functor.functor.obj m) n (𝟙_ C.carrier) =
        (c.functor.functor.obj m).map (ρᵣ n).hom ≫ (ρᵣ ((c.functor.functor.obj m).obj n)).inv :=
  ⟨by rw [Iso.eq_comp_inv]; exact δₗ_unitality_hom (c.functor.functor.flip.obj n) m,
    by rw [Iso.eq_comp_inv]; exact δᵣ_unitality_hom (c.functor.functor.obj m) n⟩

/-- The left lineators of a composite are natural in both variables: for every `a` they
form an isomorphism between the functors `(m, n) ↦ (a ⊙ₗ m) ⊠ n` and
`(m, n) ↦ a ⊙ₗ (m ⊠ n)` of two variables. Naturality in `n` is part of the compatibility of
the lineators of a composite. -/
theorem Composite.exists_natIso_leftLineator {C : FinTensorCat.{w, v, u} k}
    {M : FinBimodCat k A B} {N : FinBimodCat k B C} {P : FinBimodCat k A C}
    (c : Composite M N P) (a : A.carrier) :
    ∃ φ : (MonoidalLeftAction.curriedAction A.carrier M.carrier).obj a ⋙ c.functor.functor ≅
        c.functor.functor ⋙ (Functor.whiskeringRight N.carrier P.carrier P.carrier).obj
          ((MonoidalLeftAction.curriedAction A.carrier P.carrier).obj a),
      ∀ (m : M.carrier) (n : N.carrier),
        (φ.hom.app m).app n = δₗ (c.functor.functor.flip.obj n) a m := by
  refine ⟨NatIso.ofComponents (fun m => NatIso.ofComponents
    (fun n => ⟨δₗ (c.functor.functor.flip.obj n) a m, μₗ (c.functor.functor.flip.obj n) a m,
      ?_, ?_⟩) ?_) ?_, fun m n => rfl⟩
  · exact Functor.LeftLinear.δₗ_comp_μₗ _ _ _
  · exact Functor.LeftLinear.μₗ_comp_δₗ _ _ _
  · intro n n' g
    exact c.isBimoduleBalanced.1 a m g
  · intro m m' f
    ext n
    exact δₗ_naturality_right (c.functor.functor.flip.obj n) a f

/-- The right lineators of a composite are natural in both variables: for every `γ` they
form an isomorphism between the functors `(m, n) ↦ m ⊠ (n ⊙ᵣ γ)` and
`(m, n) ↦ (m ⊠ n) ⊙ᵣ γ` of two variables. Naturality in `m` is part of the compatibility of
the lineators of a composite. -/
theorem Composite.exists_natIso_rightLineator {C : FinTensorCat.{w, v, u} k}
    {M : FinBimodCat k A B} {N : FinBimodCat k B C} {P : FinBimodCat k A C}
    (c : Composite M N P) (γ : C.carrier) :
    ∃ φ : c.functor.functor ⋙ (Functor.whiskeringLeft N.carrier N.carrier P.carrier).obj
          ((MonoidalRightAction.curriedAction C.carrier N.carrier).obj γ) ≅
        c.functor.functor ⋙ (Functor.whiskeringRight N.carrier P.carrier P.carrier).obj
          ((MonoidalRightAction.curriedAction C.carrier P.carrier).obj γ),
      ∀ (m : M.carrier) (n : N.carrier),
        (φ.hom.app m).app n = δᵣ (c.functor.functor.obj m) n γ := by
  refine ⟨NatIso.ofComponents (fun m => NatIso.ofComponents
    (fun n => ⟨δᵣ (c.functor.functor.obj m) n γ, μᵣ (c.functor.functor.obj m) n γ,
      ?_, ?_⟩) ?_) ?_, fun m n => rfl⟩
  · exact Functor.RightLinear.δᵣ_comp_μᵣ _ _ _
  · exact Functor.RightLinear.μᵣ_comp_δᵣ _ _ _
  · intro n n' g
    exact δᵣ_naturality_left (c.functor.functor.obj m) g γ
  · intro m m' f
    ext n
    exact c.isBimoduleBalanced.2.1 f n γ

/-- In a composite the left lineator at `m ⊙ᵣ β` is determined by the left lineator at `m`:
it is the latter, transported along the balancing and the middle associator of `M`. -/
theorem Composite.leftLineator_balancing {C : FinTensorCat.{w, v, u} k}
    {M : FinBimodCat k A B} {N : FinBimodCat k B C} {P : FinBimodCat k A C}
    (c : Composite M N P) (a : A.carrier) (m : M.carrier) (β : B.carrier) (n : N.carrier) :
    δₗ (c.functor.functor.flip.obj n) a (m ⊙ᵣ β) =
      (c.functor.functor.map (BimoduleCategory.middleAssocIso a m β).inv).app n ≫
        (c.functor.balancing (a ⊙ₗ m) β n).hom ≫
          δₗ (c.functor.functor.flip.obj (β ⊙ₗ n)) a m ≫
            a ⊴ₗ (c.functor.balancing m β n).inv := by
  have h := c.isBimoduleBalanced.2.2.2.1 a m β n
  rw [reassoc_of% h, ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
    MonoidalLeftAction.actionHomRight_id, Category.comp_id, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp]

/-- In a composite the right lineator at `β ⊙ₗ n` is determined by the right lineator at
`n`: it is the latter, transported along the balancing and the middle associator of `N`. -/
theorem Composite.rightLineator_balancing {C : FinTensorCat.{w, v, u} k}
    {M : FinBimodCat k A B} {N : FinBimodCat k B C} {P : FinBimodCat k A C}
    (c : Composite M N P) (m : M.carrier) (β : B.carrier) (n : N.carrier) (γ : C.carrier) :
    δᵣ (c.functor.functor.obj m) (β ⊙ₗ n) γ =
      (c.functor.functor.obj m).map (BimoduleCategory.middleAssocIso β n γ).hom ≫
        (c.functor.balancing m β (n ⊙ᵣ γ)).inv ≫ δᵣ (c.functor.functor.obj (m ⊙ᵣ β)) n γ ≫
          (c.functor.balancing m β n).hom ⊵ᵣ γ := by
  have h := c.isBimoduleBalanced.2.2.2.2 m β n γ
  rw [← h, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- In a composite the right lineator at `a ⊙ₗ m` is determined by the right lineator at
`m`: it is the latter, transported along the left lineators and the middle associator of the
composite. -/
theorem Composite.rightLineator_leftLineator {C : FinTensorCat.{w, v, u} k}
    {M : FinBimodCat k A B} {N : FinBimodCat k B C} {P : FinBimodCat k A C}
    (c : Composite M N P) (a : A.carrier) (m : M.carrier) (n : N.carrier) (γ : C.carrier) :
    δᵣ (c.functor.functor.obj (a ⊙ₗ m)) n γ =
      δₗ (c.functor.functor.flip.obj (n ⊙ᵣ γ)) a m ≫ a ⊴ₗ δᵣ (c.functor.functor.obj m) n γ ≫
        (BimoduleCategory.middleAssocIso a ((c.functor.functor.obj m).obj n) γ).inv ≫
          μₗ (c.functor.functor.flip.obj n) a m ⊵ᵣ γ := by
  have h := c.isBimoduleBalanced.2.2.1 a m n γ
  rw [reassoc_of% h, Iso.hom_inv_id_assoc, ← MonoidalRightAction.comp_actionHomLeft,
    Functor.LeftLinear.δₗ_comp_μₗ, MonoidalRightAction.id_actionHomLeft]
  exact (Category.comp_id _).symm

/-- The composite of two 1-morphisms is unique up to equivalence: two presentations of a
composite of `M` and `N` differ by a right exact linear equivalence of the underlying
categories that carries one universal balanced functor to the other. -/
theorem Composite.exists_equivalence {C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
    {N : FinBimodCat k B C} {P P' : FinBimodCat k A C} (c : Composite M N P)
    (c' : Composite M N P') :
    ∃ (e : P.carrier ≌ P'.carrier) (he : IsRightExactLinear k e.functor),
      Nonempty (c.functor.postcomp e.functor he ≅ c'.functor) :=
  c.isRelativeDeligneProduct.exists_equivalence c'.isRelativeDeligneProduct

/-- The composite of a zero 1-morphism with any 1-morphism is the zero 1-morphism. -/
def Composite.zeroLeft {C : FinTensorCat.{w, v, u} k} (N : FinBimodCat k B C) :
    Composite (zero A B) N (zero A C) where
  functor := zeroBalanced (zero A B) N
  leftLinear := (zeroLineators (zero A B) N).leftLinear
  rightLinear := (zeroLineators (zero A B) N).rightLinear
  isBimoduleBalanced := (zeroLineators (zero A B) N).isBimoduleBalanced
  isRelativeDeligneProduct := isRelativeDeligneProduct_zeroBalanced _ _ (Or.inl zero_isZero)

/-- The composite of any 1-morphism with a zero 1-morphism is the zero 1-morphism. -/
def Composite.zeroRight {C : FinTensorCat.{w, v, u} k} (M : FinBimodCat k A B) :
    Composite M (zero B C) (zero A C) where
  functor := zeroBalanced M (zero B C)
  leftLinear := (zeroLineators M (zero B C)).leftLinear
  rightLinear := (zeroLineators M (zero B C)).rightLinear
  isBimoduleBalanced := (zeroLineators M (zero B C)).isBimoduleBalanced
  isRelativeDeligneProduct := isRelativeDeligneProduct_zeroBalanced _ _ (Or.inr zero_isZero)

/-- A composite with a 1-morphism all of whose objects are zero objects has only zero
objects: composing with a zero 1-morphism gives a zero 1-morphism, whatever presentation
of the composite is chosen. -/
theorem Composite.isZero_of_isZero_right {C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
    {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)
    (hN : ∀ n : N.carrier, IsZero n) (p : P.carrier) : IsZero p := by
  have h0 : IsRelativeDeligneProduct k (zeroBalanced M N) :=
    isRelativeDeligneProduct_zeroBalanced M N (Or.inr hN)
  obtain ⟨e, -, -⟩ := c.isRelativeDeligneProduct.exists_equivalence h0
  exact (e.inverse.map_isZero (zero_isZero (e.functor.obj p))).of_iso (e.unitIso.app p)

/-- A composite with a 1-morphism all of whose objects are zero objects, on the left, has
only zero objects. -/
theorem Composite.isZero_of_isZero_left {C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
    {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)
    (hM : ∀ m : M.carrier, IsZero m) (p : P.carrier) : IsZero p := by
  have h0 : IsRelativeDeligneProduct k (zeroBalanced M N) :=
    isRelativeDeligneProduct_zeroBalanced M N (Or.inl hM)
  obtain ⟨e, -, -⟩ := c.isRelativeDeligneProduct.exists_equivalence h0
  exact (e.inverse.map_isZero (zero_isZero (e.functor.obj p))).of_iso (e.unitIso.app p)

/-- On the identity bimodule category the two unit laws agree: the right unit law and the
left unit law have the same universal balanced functor, the tensor product, with the same
lineators for the left and for the right actions. -/
theorem Composite.rightUnit_regular (A : FinTensorCat.{w, v, u} k) :
    (Composite.rightUnit (regular A)).functor = (Composite.leftUnit (regular A)).functor ∧
      (∀ (a : A.carrier) (m n : (regular A).carrier),
        δₗ ((Composite.rightUnit (regular A)).functor.functor.flip.obj n) a m =
          δₗ ((Composite.leftUnit (regular A)).functor.functor.flip.obj n) a m) ∧
      ∀ (m n : (regular A).carrier) (c : A.carrier),
        δᵣ ((Composite.rightUnit (regular A)).functor.functor.obj m) n c =
          δᵣ ((Composite.leftUnit (regular A)).functor.functor.obj m) n c :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

section Induced

variable {C : FinTensorCat.{w, v, u} k} {M M' : FinBimodCat k A B} {N N' : FinBimodCat k B C}
  {P P' : FinBimodCat k A C}

/-- The relation between presentations of composites is the relation
`TensorCat.IsInducedFunctorIso` between their universal balanced functors, with the
lineators of the composites. -/
theorem Composite.isInducedIso_iff (c : Composite M N P) (c' : Composite M' N' P') (F : M ⟶ M')
    (G : N ⟶ N') (H : P ⟶ P')
    (e : ∀ (m : M.carrier) (n : N.carrier),
      H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)) :
    c.IsInducedIso c' F G H e ↔ IsInducedFunctorIso c.functor c'.functor F G H e :=
  Iff.rfl

/-- A bimodule functor is induced by a pair of bimodule functors, with respect to two
presentations of composites, exactly when it is so with respect to their universal balanced
functors, in the sense of `TensorCat.IsInducedFunctor`. -/
theorem Composite.isInduced_iff (c : Composite M N P) (c' : Composite M' N' P') (F : M ⟶ M')
    (G : N ⟶ N') (H : P ⟶ P') :
    c.IsInduced c' F G H ↔ IsInducedFunctor c.functor c'.functor F G H :=
  Iff.rfl

/-- Identity isomorphisms exhibit the identity functor of a composite as induced by the
identity functors of the two factors. -/
theorem Composite.isInducedIso_id (c : Composite M N P) :
    c.IsInducedIso c (𝟙 M) (𝟙 N) (𝟙 P) fun _ _ => Iso.refl _ := by
  change IsInducedFunctorIso c.functor c.functor
    (BimoduleFunctor.id k A.carrier B.carrier M.carrier)
    (BimoduleFunctor.id k B.carrier C.carrier N.carrier)
    (BimoduleFunctor.id k A.carrier C.carrier P.carrier) fun _ _ => Iso.refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m m' n n' f g
    simp
  · intro m β n
    simp
  · intro a m n
    simp
    rfl
  · intro m n γ
    simp
    rfl

/-- The identity functor of a composite is induced by the identity functors of the two
factors: horizontal composition preserves identity 2-morphisms. -/
theorem Composite.isInduced_id (c : Composite M N P) : c.IsInduced c (𝟙 M) (𝟙 N) (𝟙 P) :=
  ⟨_, c.isInducedIso_id⟩

/-- Into a bimodule category all of whose objects are zero objects, every bimodule functor
is induced by every pair of bimodule functors. -/
theorem Composite.isInduced_of_isZero (c : Composite M N P) (c' : Composite M' N' P')
    (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P') (hP' : ∀ x : P'.carrier, IsZero x) :
    c.IsInduced c' F G H :=
  isInducedFunctor_of_isZero c.functor c'.functor F G H hP'

/-- The left unit law is natural: a bimodule functor `F : M → M'` is induced by the identity
functor of the identity bimodule category and `F`, with respect to the left unit laws of `M`
and `M'`. The isomorphisms `F (a ⊙ₗ m) ≅ a ⊙ₗ F m` are the left lineator of `F`. -/
theorem Composite.isInduced_leftUnit {M M' : FinBimodCat k A B} (F : M ⟶ M') :
    (Composite.leftUnit M).IsInduced (Composite.leftUnit M') (𝟙 (regular A)) F F :=
  isInducedFunctor_ofLeftAction M.leftAction_bilinear M'.leftAction_bilinear F

/-- The right unit law is natural: a bimodule functor `F : M → M'` is induced by `F` and the
identity functor of the identity bimodule category, with respect to the right unit laws of
`M` and `M'`. The isomorphisms `F (m ⊙ᵣ b) ≅ F m ⊙ᵣ b` are the right lineator of `F`. -/
theorem Composite.isInduced_rightUnit {M M' : FinBimodCat k A B} (F : M ⟶ M') :
    (Composite.rightUnit M).IsInduced (Composite.rightUnit M') F (𝟙 (regular B)) F :=
  isInducedFunctor_ofRightAction M.rightAction_bilinear M'.rightAction_bilinear F

/-- Horizontal composition is functorial: a composite of induced functors is induced by the
pair of composites. -/
theorem Composite.IsInduced.comp {M'' : FinBimodCat k A B} {N'' : FinBimodCat k B C}
    {P'' : FinBimodCat k A C} {c : Composite M N P} {c' : Composite M' N' P'}
    {c'' : Composite M'' N'' P''} {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'} {F' : M' ⟶ M''}
    {G' : N' ⟶ N''} {H' : P' ⟶ P''} (h : c.IsInduced c' F G H)
    (h' : c'.IsInduced c'' F' G' H') : c.IsInduced c'' (F ≫ F') (G ≫ G') (H ≫ H') :=
  IsInducedFunctor.comp h h'

/-- A 2-morphism isomorphic to one induced by `(F, G)` is induced by `(F, G)`. -/
theorem Composite.IsInduced.of_iso {c : Composite M N P} {c' : Composite M' N' P'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H H' : P ⟶ P'} (η : H ≅ H') (h : c.IsInduced c' F G H) :
    c.IsInduced c' F G H' :=
  IsInducedFunctor.of_iso η h

/-- The induced functor is unique: two 2-morphisms induced by the same pair of 2-morphisms,
with respect to the same presentations of composites, are isomorphic, by an isomorphism of
bimodule functors. This uses the universal property of the first composite. -/
theorem Composite.IsInduced.nonempty_iso {c : Composite M N P} {c' : Composite M' N' P'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H H' : P ⟶ P'} (h : c.IsInduced c' F G H)
    (h' : c.IsInduced c' F G H') : Nonempty (H ≅ H') :=
  IsInducedFunctor.nonempty_iso c.isRelativeDeligneProduct P'.isFiniteAbelian.abelian
    (fun a => P.leftAction_bilinear.1 a) (fun γ => P.rightAction_bilinear.1 γ)
    (fun a => P'.leftAction_bilinear.1 a) (fun γ => P'.rightAction_bilinear.1 γ) h h'

/-- The 2-morphisms induced by a pair `(F, G)`, with respect to two presentations of
composites, form exactly one isomorphism class of 2-morphisms, if there is one: given one
of them, `H`, a 2-morphism is induced by `(F, G)` if and only if it is isomorphic to `H`. -/
theorem Composite.IsInduced.iff_nonempty_iso {c : Composite M N P} {c' : Composite M' N' P'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H H' : P ⟶ P'} (h : c.IsInduced c' F G H) :
    c.IsInduced c' F G H' ↔ Nonempty (H ≅ H') :=
  ⟨fun h' => h.nonempty_iso h', fun ⟨η⟩ => h.of_iso η⟩

/-- A 2-morphism is induced by the identity 2-morphisms of the two factors of a composite if
and only if it is isomorphic to the identity 2-morphism of the composite. -/
theorem Composite.isInduced_id_iff {c : Composite M N P} {H : P ⟶ P} :
    c.IsInduced c (𝟙 M) (𝟙 N) H ↔ Nonempty (𝟙 P ≅ H) :=
  c.isInduced_id.iff_nonempty_iso

end Induced

section Existence

variable {A B C : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- Horizontal composition of 2-morphisms exists: for presentations `c` and `c'` of two
composites, every pair of 2-morphisms `F : M → M'` and `G : N → N'` induces a 2-morphism
between the composites, the corresponding functor `M ⊠ N → M' ⊠ N'`. -/
theorem Composite.exists_isInduced (c : Composite M N P) (c' : Composite M' N' P')
    (F : M ⟶ M') (G : N ⟶ N') : ∃ H : P ⟶ P', c.IsInduced c' F G H :=
  c.isRelativeDeligneProduct.exists_isInducedFunctor P'.isFiniteAbelian.abelian
    c.isBimoduleBalanced c'.isBimoduleBalanced (fun a => P.leftAction_bilinear.1 a)
    (fun γ => P.rightAction_bilinear.1 γ) (fun a => P'.leftAction_bilinear.1 a)
    (fun γ => P'.rightAction_bilinear.1 γ) F G

/-- The 2-morphisms induced by a pair `(F, G)`, with respect to two presentations of
composites, form exactly one isomorphism class of 2-morphisms: the functor corresponding to
`F` and `G` exists and is unique up to isomorphism of bimodule functors. -/
theorem Composite.exists_forall_isInduced_iff (c : Composite M N P) (c' : Composite M' N' P')
    (F : M ⟶ M') (G : N ⟶ N') :
    ∃ H : P ⟶ P', ∀ H' : P ⟶ P', c.IsInduced c' F G H' ↔ Nonempty (H ≅ H') := by
  obtain ⟨H, h⟩ := c.exists_isInduced c' F G
  exact ⟨H, fun H' => h.iff_nonempty_iso⟩

/-- The composite of two 1-morphisms is unique up to equivalence of bimodule categories: two
presentations of a composite of `M` and `N` are related by an equivalence in the bicategory
of 1-morphisms from `A` to `C`, whose underlying 2-morphism is induced by the identity
2-morphisms of `M` and `N`, so that it carries one universal balanced functor to the other,
compatibly with the balancings and with the lineators. -/
theorem Composite.exists_equivalence_isInduced (c : Composite M N P) (c' : Composite M N P') :
    ∃ E : Bicategory.Equivalence P P', c.IsInduced c' (𝟙 M) (𝟙 N) E.hom := by
  obtain ⟨H, h⟩ := c.exists_isInduced c' (𝟙 M) (𝟙 N)
  obtain ⟨H', h'⟩ := c'.exists_isInduced c (𝟙 M) (𝟙 N)
  obtain ⟨η⟩ := (c.isInduced_id.comp c.isInduced_id).nonempty_iso (h.comp h')
  obtain ⟨ε⟩ := (h'.comp h).nonempty_iso (c'.isInduced_id.comp c'.isInduced_id)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    ((Bicategory.leftUnitor (𝟙 P)).symm ≪≫ η) (ε ≪≫ Bicategory.leftUnitor (𝟙 P')), h⟩

end Existence

/-- The unit object of the category of finite-dimensional vector spaces is not a zero
object. -/
theorem not_isZero_tensorUnit_vect (k : Type w) [Field k] :
    ¬ IsZero (𝟙_ (FinTensorCat.vect k).carrier) :=
  @Simple.not_isZero _ _ _ _ (fgModuleCat_simple_field (k := k))

/-- Something that is not a composite: the zero bimodule category is not a composite of the
identity bimodule category of finite-dimensional vector spaces with itself, since a
composite of an identity bimodule category with `M` is equivalent to `M`. -/
theorem Composite.isEmpty_regular_vect_zero (k : Type w) [Field k] :
    IsEmpty (Composite (regular (FinTensorCat.vect k)) (regular (FinTensorCat.vect k))
      (FinBimodCat.zero (FinTensorCat.vect k) (FinTensorCat.vect k))) := by
  refine ⟨fun c => not_isZero_tensorUnit_vect k ?_⟩
  obtain ⟨e, -, -⟩ := (Composite.leftUnit (regular (FinTensorCat.vect k))).exists_equivalence c
  exact (e.inverse.map_isZero (zero_isZero (e.functor.obj _))).of_iso (e.unitIso.app _)

/-- A functor that is not induced: on the category of finite-dimensional vector spaces,
presented as the composite of its identity bimodule category with itself, the zero functor
is not induced by the pair of identity functors. -/
theorem Composite.not_isInduced_zero (k : Type w) [Field k] :
    ¬ (Composite.leftUnit (regular (FinTensorCat.vect k))).IsInduced
      (Composite.leftUnit (regular (FinTensorCat.vect k))) (𝟙 _) (𝟙 _)
      (toZero (regular (FinTensorCat.vect k)) ≫ ofZero (regular (FinTensorCat.vect k))) := by
  rintro ⟨e, -⟩
  have := (ofZero (regular (FinTensorCat.vect k))).isRightExactLinear.1
  have hz : ∀ x : (regular (FinTensorCat.vect k)).carrier,
      IsZero ((toZero (regular (FinTensorCat.vect k)) ≫
        ofZero (regular (FinTensorCat.vect k))).toFunctor.obj x) := fun x =>
    (ofZero (regular (FinTensorCat.vect k))).toFunctor.map_isZero
      (zero_isZero ((toZero (regular (FinTensorCat.vect k))).toFunctor.obj x))
  exact not_isZero_tensorUnit_vect k
    (((hz _).of_iso
      (e (𝟙_ (FinTensorCat.vect k).carrier) (𝟙_ (FinTensorCat.vect k).carrier)).symm).of_iso
        (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).symm)

/-- A functor that is not induced, over a finite tensor category that is not `Vect`: on the
graded vector spaces of the group `{1, -1}` over `ℚ`, the identity functor whose left
lineator is twisted by the sign character is a 2-morphism that is not induced by the pair of
identity 2-morphisms, whatever presentation of the identity bimodule category as a composite
is used. Each of the three compatibilities is needed to exclude it: for the tensor product
as universal functor, identity isomorphisms respect the balancing and the right lineators,
the action of the sign character on the first factor respects both lineators, and its
action on the tensor product respects the balancing and the left lineators. -/
theorem Composite.not_isInduced_twistedId_signChar
    {B : FinTensorCat.{0, 0, 1} ℚ}
    {M : FinBimodCat ℚ (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)) B}
    {N : FinBimodCat ℚ B (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ))}
    (c : Composite M N
      (regular (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)))) :
    ¬ c.IsInduced c (𝟙 M) (𝟙 N) (VecG.twistedId 1 PointedSkel.signChar) := fun h =>
  VecG.not_nonempty_iso_twistedId 1 PointedSkel.signChar PointedSkel.signChar_ne_one
    (Composite.isInduced_id_iff.1 h)

end FinBimodCat

section Ratio

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

/-- The compatibility of the lineators with the balancing excludes something. On the pointed
category of the group `{1, -1}` over `ℚ`, regarded as a bimodule category over itself, take
the tensor product, with the associator of scalar `1` as balancing. It is a balanced functor
of bimodule categories for no linear structures whose left lineators
`(a ⊗ m) ⊗ n ≅ a ⊗ (m ⊗ n)` have the scalars `f (a m) / f m`, where `f 1 = 1` and
`f (-1) = 2`: such a family of isomorphisms is associative and unital, but at `a = -1`,
`m = 1`, `b = -1` the two sides of the compatibility with the balancing are `2` and
`1 / 2`. -/
theorem not_isBimoduleBalanced_of_ratio
    [∀ n : PointedSkel ℚ ℤˣ, Functor.LeftLinear
      ((BalancedFunctor.ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
        (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ)).functor.flip.obj n)
      (PointedSkel ℚ ℤˣ)]
    [∀ m : PointedSkel ℚ ℤˣ, Functor.RightLinear
      ((BalancedFunctor.ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
        (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ)).functor.obj m)
      (PointedSkel ℚ ℤˣ)]
    (hl : ∀ a m n : PointedSkel ℚ ℤˣ,
      (δₗ ((BalancedFunctor.ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
        (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ)).functor.flip.obj n) a m).1 =
          (if a.as * m.as = 1 then 1 else 2) / (if m.as = 1 then 1 else 2)) :
    ¬ (BalancedFunctor.ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
      (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ)).IsBimoduleBalanced
        (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) := by
  rintro ⟨-, -, -, hbal, -⟩
  have hb : ∀ x y z : PointedSkel ℚ ℤˣ,
      ((BalancedFunctor.ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
        (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ)).balancing x y z).hom.1 = 1 :=
    fun _ _ _ => rfl
  have hmap : ∀ {x y : PointedSkel ℚ ℤˣ} (g : x ⟶ y) (n : PointedSkel ℚ ℤˣ),
      (((BalancedFunctor.ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
        (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ)).functor.map g).app n).1 = g.1 :=
    fun _ _ => rfl
  have h := congrArg Subtype.val (hbal ⟨-1⟩ ⟨1⟩ ⟨-1⟩ ⟨1⟩)
  simp only [PointedSkel.comp_val, hmap, hb, hl, PointedSkel.leftActionHomRight_val,
    PointedSkel.middleAssocIso_hom_val] at h
  norm_num at h

/-- With the associator as left lineator, of scalar `1`, and the inverse of the middle
associator as right lineator, the tensor product of the same category is a balanced functor
of bimodule categories. -/
theorem isBimoduleBalanced_pointedSkel :
    (BalancedFunctor.ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
      (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ)).IsBimoduleBalanced
        (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) ∧
      ∀ a m n : PointedSkel ℚ ℤˣ,
        (δₗ ((BalancedFunctor.ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
          (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ)).functor.flip.obj n) a m).1 = 1 :=
  ⟨BalancedFunctor.isBimoduleBalanced_ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
    (PointedSkel ℚ ℤˣ) (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ), fun _ _ _ => rfl⟩

end Ratio

section TwoVariables

open CategoryTheory

/-- A natural isomorphism between two functors of two variables, from isomorphisms between
their values that are natural in the two variables jointly. -/
def natIsoOfComponents₂ {C D E : Type*} [Category C] [Category D] [Category E]
    {Φ Ψ : C ⥤ D ⥤ E} (e : ∀ (c : C) (d : D), (Φ.obj c).obj d ≅ (Ψ.obj c).obj d)
    (he : ∀ {c c' : C} {d d' : D} (f : c ⟶ c') (g : d ⟶ d'),
      ((Φ.map f).app d ≫ (Φ.obj c').map g) ≫ (e c' d').hom =
        (e c d).hom ≫ (Ψ.map f).app d ≫ (Ψ.obj c').map g) : Φ ≅ Ψ :=
  NatIso.ofComponents
    (fun c => NatIso.ofComponents (e c) (fun {d d'} g => by simpa using he (𝟙 c) g))
    (fun {c c'} f => by
      ext d
      simpa using he f (𝟙 d))

end TwoVariables

namespace FinBimodCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

open scoped MonoidalLeftAction MonoidalRightAction

universe w

section Modules

variable (k : Type w) [Field k] (R S : Type w) [Ring R] [Ring S] [Algebra k R] [Algebra k S]
variable [Module.Finite k R] [Module.Finite k S]

attribute [local instance] FiniteModules.vectRightAction FiniteModules.vectLeftAction
  FiniteModules.vectBimoduleCategory

/-- A composite of two 1-morphisms that are not identities: for finite-dimensional algebras
`R` and `S`, the bimodule category of finitely generated modules over `R ⊗[k] S` is the
composite, over finite-dimensional vector spaces, of the bimodule categories of finitely
generated modules over `R` and over `S`, through the tensor product of modules. -/
noncomputable def Composite.fgModuleCat :
    Composite (FinBimodCat.fgModuleCat k R) (FinBimodCat.fgModuleCat k S)
      (FinBimodCat.fgModuleCat k (R ⊗[k] S)) where
  functor := FiniteModules.tensorBalanced k R S
  leftLinear := (FiniteModules.tensorLineators k R S).leftLinear
  rightLinear := (FiniteModules.tensorLineators k R S).rightLinear
  isBimoduleBalanced := (FiniteModules.tensorLineators k R S).isBimoduleBalanced
  isRelativeDeligneProduct := FiniteModules.isRelativeDeligneProduct_tensorBalanced k R S

/-- The universal functor of the composite of module categories is the tensor product of
modules. -/
theorem Composite.fgModuleCat_functor :
    (Composite.fgModuleCat k R S).functor.functor = FiniteModules.tensorFunctor k :=
  rfl

variable {k R S}

/-- Theorem 2.2.17 (2) over vector spaces: every composite of the bimodule categories of
modules over `R` and over `S` is equivalent to the category of modules over `R ⊗ S`, by a
right exact linear equivalence that carries the tensor product of modules to the universal
functor of the composite. -/
theorem Composite.exists_equivalence_fgModuleCat
    {P : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k)}
    (c : Composite (FinBimodCat.fgModuleCat k R) (FinBimodCat.fgModuleCat k S) P) :
    ∃ e : FGModuleCat.{w} (R ⊗[k] S) ≌ P.carrier, IsRightExactLinear k e.functor ∧
      Nonempty (FiniteModules.tensorFunctor k ⋙ (Functor.whiskeringRight _ _ _).obj e.functor ≅
        c.functor.functor) := by
  obtain ⟨e, he, ⟨θ⟩⟩ := (Composite.fgModuleCat k R S).exists_equivalence c
  exact ⟨e, he, ⟨BalancedFunctor.functorIso θ⟩⟩

/-- Theorem 2.2.17 (4), the Hom formula: in every composite, over vector spaces, of the
bimodule categories of modules over `R` and over `S`, the map
`Hom(M, M') ⊗ Hom(N, N') → Hom(M ⊠ N, M' ⊠ N')` that takes `f ⊗ g` to the value of the
universal functor at `(f, g)` is a linear equivalence. -/
theorem Composite.exists_linearEquiv_hom_fgModuleCat
    {P : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k)}
    (c : Composite (FinBimodCat.fgModuleCat k R) (FinBimodCat.fgModuleCat k S) P)
    (M M' : FGModuleCat.{w} R) (N N' : FGModuleCat.{w} S) :
    ∃ e : (M ⟶ M') ⊗[k] (N ⟶ N') ≃ₗ[k]
        ((c.functor.functor.obj M).obj N ⟶ (c.functor.functor.obj M').obj N'),
      ∀ (f : M ⟶ M') (g : N ⟶ N'),
        e (f ⊗ₜ[k] g) = (c.functor.functor.map f).app N ≫ (c.functor.functor.obj M').map g := by
  obtain ⟨eq, ⟨hadd, hlin, -⟩, ⟨θ⟩⟩ := c.exists_equivalence_fgModuleCat
  obtain ⟨e, he⟩ := FiniteModules.exists_linearEquiv_hom_tensorFunctor k M M' N N'
  exact exists_linearEquiv_hom_of_iso (FiniteModules.tensorFunctor k) eq.functor
    c.functor.functor θ e he

/-- Value: in every composite, over vector spaces, of the bimodule categories of modules
over `R` and over `S`, the dimensions of the morphism spaces multiply:
`dim Hom(M ⊠ N, M' ⊠ N') = dim Hom(M, M') * dim Hom(N, N')`. -/
theorem Composite.finrank_hom_fgModuleCat
    {P : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k)}
    (c : Composite (FinBimodCat.fgModuleCat k R) (FinBimodCat.fgModuleCat k S) P)
    (M M' : FGModuleCat.{w} R) (N N' : FGModuleCat.{w} S) :
    Module.finrank k ((c.functor.functor.obj M).obj N ⟶ (c.functor.functor.obj M').obj N') =
      Module.finrank k (M ⟶ M') * Module.finrank k (N ⟶ N') := by
  obtain ⟨e, -⟩ := c.exists_linearEquiv_hom_fgModuleCat M M' N N'
  rw [← e.finrank_eq]
  exact Module.finrank_tensorProduct

/-- Value: in every composite, over vector spaces, of the bimodule categories of modules
over `R` and over `S`, the endomorphisms of the product `R ⊠ S` of the two algebras, as
modules over themselves, form a space of dimension `dim R * dim S`. -/
theorem Composite.finrank_end_regular_fgModuleCat
    {P : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k)}
    (c : Composite (FinBimodCat.fgModuleCat k R) (FinBimodCat.fgModuleCat k S) P) :
    Module.finrank k ((c.functor.functor.obj (FGModuleCat.of R R)).obj (FGModuleCat.of S S) ⟶
        (c.functor.functor.obj (FGModuleCat.of R R)).obj (FGModuleCat.of S S)) =
      Module.finrank k R * Module.finrank k S := by
  rw [c.finrank_hom_fgModuleCat, FiniteModules.finrank_end_ring k R,
    FiniteModules.finrank_end_ring k S]

end Modules

section OverVect

variable (k : Type w) [Field k]

/-- Between finite bimodule categories over finite-dimensional vector spaces, a natural
isomorphism between the underlying functors of two 2-morphisms is an isomorphism of
2-morphisms. -/
def isoOfNatIso {M N : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k)}
    {f g : M ⟶ N} (e : f.toFunctor ≅ g.toFunctor) : f ≅ g where
  hom := ⟨e.hom, isBimoduleTransformation_of_fgModuleCat k e.hom⟩
  inv := ⟨e.inv, isBimoduleTransformation_of_fgModuleCat k e.inv⟩
  hom_inv_id := BimoduleFunctor.hom_ext e.hom_inv_id
  inv_hom_id := BimoduleFunctor.hom_ext e.inv_hom_id

/-- Between finite bimodule categories over finite-dimensional vector spaces, a 2-morphism
`H` is induced by the 2-morphisms `F` and `G`, with respect to presentations `c` and `c'` of
composites, if and only if the functors `(m, n) ↦ H (m ⊠ n)` and `(m, n) ↦ F m ⊠ G n` of two
variables are naturally isomorphic: over vector spaces the compatibility of such an
isomorphism with the balancings and the lineators is automatic. -/
theorem Composite.isInduced_iff_nonempty_natIso_fgModuleCat
    {M N P M' N' P' : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k)}
    (c : Composite M N P) (c' : Composite M' N' P') (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P') :
    c.IsInduced c' F G H ↔
      Nonempty (c.functor.functor ⋙
          (Functor.whiskeringRight N.carrier P.carrier P'.carrier).obj H.toFunctor ≅
        F.toFunctor ⋙ c'.functor.functor ⋙
          (Functor.whiskeringLeft N.carrier N'.carrier P'.carrier).obj G.toFunctor) := by
  constructor
  · rintro ⟨e, he, -⟩
    refine ⟨natIsoOfComponents₂ e fun {m m' n n'} f g => ?_⟩
    have h := he f g
    rw [Functor.map_comp] at h
    exact h
  · rintro ⟨φ⟩
    let : MonoidalLeftAction (FGModuleCat.{w} k) M.carrier := M.leftAction
    let : MonoidalRightAction (FGModuleCat.{w} k) M.carrier := M.rightAction
    let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M.carrier := M.bimodule
    let : MonoidalLeftAction (FGModuleCat.{w} k) N.carrier := N.leftAction
    let : MonoidalRightAction (FGModuleCat.{w} k) N.carrier := N.rightAction
    let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) N.carrier := N.bimodule
    let : MonoidalLeftAction (FGModuleCat.{w} k) P.carrier := P.leftAction
    let : MonoidalRightAction (FGModuleCat.{w} k) P.carrier := P.rightAction
    let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) P.carrier := P.bimodule
    let : MonoidalLeftAction (FGModuleCat.{w} k) M'.carrier := M'.leftAction
    let : MonoidalRightAction (FGModuleCat.{w} k) M'.carrier := M'.rightAction
    let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M'.carrier := M'.bimodule
    let : MonoidalLeftAction (FGModuleCat.{w} k) N'.carrier := N'.leftAction
    let : MonoidalRightAction (FGModuleCat.{w} k) N'.carrier := N'.rightAction
    let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) N'.carrier := N'.bimodule
    let : MonoidalLeftAction (FGModuleCat.{w} k) P'.carrier := P'.leftAction
    let : MonoidalRightAction (FGModuleCat.{w} k) P'.carrier := P'.rightAction
    let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) P'.carrier := P'.bimodule
    let : ∀ n : N.carrier,
        Functor.LeftLinear (c.functor.functor.flip.obj n) (FGModuleCat.{w} k) :=
      c.leftLinear
    let : ∀ m : M.carrier, Functor.RightLinear (c.functor.functor.obj m) (FGModuleCat.{w} k) :=
      c.rightLinear
    let : ∀ n : N'.carrier,
        Functor.LeftLinear (c'.functor.functor.flip.obj n) (FGModuleCat.{w} k) :=
      c'.leftLinear
    let : ∀ m : M'.carrier,
        Functor.RightLinear (c'.functor.functor.obj m) (FGModuleCat.{w} k) :=
      c'.rightLinear
    refine FiniteModules.isInducedFunctor_of_natIso M.leftAction_bilinear
      M.rightAction_bilinear N.rightAction_bilinear c.functor c'.functor F G H
      (fun m n => (φ.app m).app n) (fun {m m' n n'} f g => ?_)
    have h1 := congrArg (fun t => t.app n) (φ.hom.naturality f)
    have h2 := (φ.hom.app m').naturality g
    change H.toFunctor.map ((c.functor.functor.map f).app n ≫
        (c.functor.functor.obj m').map g) ≫ (φ.hom.app m').app n' =
      (φ.hom.app m).app n ≫ (c'.functor.functor.map (F.toFunctor.map f)).app
        (G.toFunctor.obj n) ≫ (c'.functor.functor.obj (F.toFunctor.obj m')).map
          (G.toFunctor.map g)
    rw [Functor.map_comp, Category.assoc]
    exact (congrArg (fun t => H.toFunctor.map ((c.functor.functor.map f).app n) ≫ t) h2).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun t => t ≫ (c'.functor.functor.obj (F.toFunctor.obj m')).map
          (G.toFunctor.map g)) h1).trans (Category.assoc _ _ _)))

/-- Over vector spaces the universal functor of a composite is a Deligne tensor product of
the underlying linear categories. -/
theorem Composite.isDeligneTensorProduct_of_vect
    {M N P : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k)}
    (c : Composite M N P) : IsDeligneTensorProduct k c.functor.functor := by
  let : MonoidalRightAction (FGModuleCat.{w} k) M.carrier := M.rightAction
  let : MonoidalLeftAction (FGModuleCat.{w} k) N.carrier := N.leftAction
  exact RelativeDeligneSanity.isDeligneTensorProduct_of_vect M.rightAction_bilinear
    N.leftAction_bilinear c.functor c.isRelativeDeligneProduct

/-- Theorem 2.2.17 (4), exactness in the second variable: in every composite over vector
spaces the functor `n ↦ m ⊠ n` preserves finite limits, besides finite colimits. -/
theorem Composite.preservesFiniteLimits_obj_of_vect
    {M N P : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k)}
    (c : Composite M N P) (m : M.carrier) : PreservesFiniteLimits (c.functor.functor.obj m) :=
  have := M.isFiniteAbelian
  have := N.isFiniteAbelian
  c.isDeligneTensorProduct_of_vect.preservesFiniteLimits_obj m

/-- Theorem 2.2.17 (4), exactness in the first variable: in every composite over vector
spaces the functor `m ↦ m ⊠ n` preserves finite limits, besides finite colimits. -/
theorem Composite.preservesFiniteLimits_flip_obj_of_vect
    {M N P : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k)}
    (c : Composite M N P) (n : N.carrier) :
    PreservesFiniteLimits (c.functor.functor.flip.obj n) :=
  have := M.isFiniteAbelian
  have := N.isFiniteAbelian
  c.isDeligneTensorProduct_of_vect.preservesFiniteLimits_flip_obj n

/-- Theorem 2.2.17 (4), the Hom formula, for every composite over vector spaces: the map
`Hom(m, m') ⊗ Hom(n, n') → Hom(m ⊠ n, m' ⊠ n')` that takes `f ⊗ g` to the value of the
universal functor at `(f, g)` is a linear equivalence. -/
theorem Composite.exists_linearEquiv_hom_of_vect
    {M N P : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k)}
    (c : Composite M N P) (m m' : M.carrier) (n n' : N.carrier) :
    ∃ e : (m ⟶ m') ⊗[k] (n ⟶ n') ≃ₗ[k]
        ((c.functor.functor.obj m).obj n ⟶ (c.functor.functor.obj m').obj n'),
      ∀ (f : m ⟶ m') (g : n ⟶ n'),
        e (f ⊗ₜ[k] g) = (c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g :=
  have := M.isFiniteAbelian
  have := N.isFiniteAbelian
  c.isDeligneTensorProduct_of_vect.exists_linearEquiv_hom m m' n n'

end OverVect

section InducedModules

variable (k : Type w) [Field k] (R S : Type w) [Ring R] [Ring S] [Algebra k R] [Algebra k S]
variable [Module.Finite k R] [Module.Finite k S]

attribute [local instance] FiniteModules.vectRightAction FiniteModules.vectLeftAction
  FiniteModules.vectBimoduleCategory

/-- For a finitely generated module `X` over `S`, the 2-morphism `V ↦ X ⊗ V` from the
identity bimodule category of finite-dimensional vector spaces to the modules over `S`. -/
noncomputable def actHom (X : FGModuleCat.{w} S) :
    regular (FinTensorCat.fgModuleCat k) ⟶ FinBimodCat.fgModuleCat k S :=
  FiniteModules.actBimoduleFunctor k X

/-- For a finitely generated module `X` over `S`, the 2-morphism `M ↦ X ⊗ M` from the
modules over `R` to the modules over `S ⊗ R`. -/
noncomputable def tensorLeftHom (X : FGModuleCat.{w} S) :
    FinBimodCat.fgModuleCat k R ⟶ FinBimodCat.fgModuleCat k (S ⊗[k] R) :=
  FiniteModules.vectBimoduleFunctor k ((FiniteModules.tensorFunctor k).obj X)
    ((FiniteModules.isRightExactBilinear_tensorFunctor k).1 X)

/-- An induced functor between composites that are not the same: for a module `X` over `S`,
the 2-morphism `M ↦ X ⊗ M`, from the modules over `R` to the modules over `S ⊗ R`, is
induced by the 2-morphism `V ↦ X ⊗ V` and the identity 2-morphism of the modules over `R`.
Its source is presented as a composite by the left unit law and its target by the tensor
product of modules; the isomorphisms are `X ⊗ (M ⊗ V) ≅ (X ⊗ V) ⊗ M`. -/
theorem Composite.isInduced_actHom_id (X : FGModuleCat.{w} S) :
    (Composite.leftUnit (FinBimodCat.fgModuleCat k R)).IsInduced (Composite.fgModuleCat k S R)
      (actHom k S X) (𝟙 (FinBimodCat.fgModuleCat k R)) (tensorLeftHom k R S X) :=
  (Composite.isInduced_iff_nonempty_natIso_fgModuleCat k _ _ _ _ _).2
    ⟨natIsoOfComponents₂
      (fun V M => FiniteModules.rightLineatorIso k X M V ≪≫
        (FiniteModules.leftLineatorIso k V X M).symm)
      (fun _ _ => FiniteModules.tensorObj_actObj_right_hom_ext k fun _ _ _ => rfl)⟩

end InducedModules

section CommutativeBase

open CommModules

variable (k : Type w) [Field k]

section General

variable (S W T : Type w) [CommRing S] [Algebra k S] [Module.Finite k S] [IsSemisimpleRing S]
  [CommRing W] [Algebra k W] [Module.Finite k W] [IsSemisimpleRing W] [CommRing T]
  [Algebra k T] [Module.Finite k T] [IsSemisimpleRing T] (A B : Type w) [Ring A] [Ring B]
  [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B] [Algebra S A]
  [IsScalarTower k S A] [Algebra W A] [IsScalarTower k W A] [Algebra W B] [IsScalarTower k W B]
  [Algebra T B] [IsScalarTower k T B]

/-- A composite over a base that need not be the category of vector spaces. Let `S`, `W` and
`T` be commutative semisimple finite-dimensional algebras over a field, `A` a
finite-dimensional algebra over `S` and `W`, and `B` one over `W` and `T`. The modules over
`A` are a 1-morphism from the modules over `S` to the modules over `W`, the modules over `B`
are one from the modules over `W` to the modules over `T`, and the modules over `A ⊗[W] B`
are a composite of the two, through the tensor product of modules over `W`. -/
theorem Composite.nonempty_commBimod :
    Nonempty (Composite (commBimod k S W A) (commBimod k W T B) (relBimod k S W T A B)) :=
  ⟨composite k S W T A B⟩

variable {k S W T A B} in
/-- Every composite of the modules over `A` and the modules over `B`, over the modules over
`W`, is equivalent to the category of modules over `A ⊗[W] B`, by a right exact linear
equivalence that carries the tensor product of modules over `W` to the universal functor of
the composite. -/
theorem Composite.exists_equivalence_commBimod
    {P : FinBimodCat k (commAlg k S) (commAlg k T)}
    (c : Composite (commBimod k S W A) (commBimod k W T B) P) :
    ∃ e : FGModuleCat.{w} (A ⊗[W] B) ≌ P.carrier, IsRightExactLinear k e.functor ∧
      Nonempty (relTensorFunctor W ⋙ (Functor.whiskeringRight _ _ _).obj e.functor ≅
        c.functor.functor) := by
  obtain ⟨e, he, ⟨θ⟩⟩ := (composite k S W T A B).exists_equivalence c
  exact ⟨e, he, ⟨BalancedFunctor.functorIso θ⟩⟩

end General

/-- The composite depends on the actions of the middle category. The modules over `k × k`
are the pairs of vector spaces; they act on vector spaces through the first entry of a pair
(`ProdFst k`) and through the second (`ProdSnd k`). Every composite, over the pairs, of
vector spaces with the first action and vector spaces with the second action is zero; such
composites exist, by `Composite.nonempty_commBimod`. Over vector spaces every composite of
the modules over algebras `R` and `S` is equivalent to the modules over `R ⊗[k] S`
(`Composite.exists_equivalence_fgModuleCat`), which are not zero for `R = S = k`. -/
theorem Composite.isZero_of_prodFst_prodSnd
    {P : FinBimodCat k (commAlg k k) (commAlg k k)}
    (c : Composite (commBimod k k (k × k) (ProdFst k)) (commBimod k (k × k) k (ProdSnd k)) P)
    (p : P.carrier) : IsZero p := by
  obtain ⟨e, -, -⟩ := c.exists_equivalence_commBimod
  exact (e.functor.map_isZero (isZero_prodFst_tensor_prodSnd k (e.inverse.obj p))).of_iso
    (e.counitIso.app p).symm

/-- Over the pairs of vector spaces, the composite of vector spaces with the first action
on both sides is the category of vector spaces, as a 1-morphism from vector spaces to
vector spaces. -/
theorem Composite.nonempty_prodFst_prodFst :
    Nonempty (Composite (commBimod k k (k × k) (ProdFst k))
      (commBimod k (k × k) k (ProdFst k)) (commBimod k k k k)) :=
  ⟨commComposite k (prodFstTensorEquiv k) (fun _ => mul_one _) (fun _ => one_mul _)⟩

end CommutativeBase

end FinBimodCat

end TensorCat
