/-
Tests for semisimple module categories over a braided category and their products.
-/
import Canon.Lemmas.BraidRep.Transfer
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.BimoduleInverse
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.InvertibleSubgroup
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.OtherForms
import Canon.Lemmas.Grothendieck.VecGGroupRing
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.LineatorExt
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Lemmas.TensorCat.CommModules.Cells
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.Picard.BraidedUnit
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Swap
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Canon.Lemmas.TensorCat.Picard.InvertibleBimodule
import Canon.Lemmas.TensorCat.Picard.ModuleDirectSum
import Canon.Lemmas.TensorCat.Picard.ProductTransportExistence
import Canon.Lemmas.TensorCat.PointedSkelBimodule
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.TwistedIdentity
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.TwistedIdentity
import Canon.Lemmas.TensorCat.TCSep.ActCenter
import Canon.Lemmas.TensorCat.VecGBimoduleEnd
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.TensorCat.Picard.ModuleCat
import Canon.TensorCat.RelativeDeligne.Sanity
import Canon.TensorCat.VecG.Braided

/-!
# Tests for module categories and their products

* `C` is a module category over itself, and its induced bimodule category is the regular one up
  to equivalence.
* `C ⊠_C M = M`; over a fusion category products exist, and they are unique up to equivalence.
* `C` is invertible, and over the lines of `ℤ/3` another module category not equivalent to it is.
* Vector spaces, on which graded vector spaces act through the forgetful functor, are a module
  category: for the group of two elements it is not equivalent to `C` and, with trivial braiding,
  not invertible; for the trivial group it is equivalent to `C`.
* Module categories are exact.  Not every presentation of `C ⊠_C C = C` as bimodule categories is
  one as module categories.
* Equivalence of module categories is an equivalence relation and is equivalence of the induced
  bimodule categories; a module functor is determined by its left lineator.
* Finite modules over the dual numbers satisfy all the axioms but semisimplicity; over vector
  spaces every object of a module category is projective.
* The direct sum of a module category with itself is one, with the componentwise action.
* Acting on an object is a module functor, non-identity for the regular representation of `{1,-1}`;
  module functors compose, and their transformations are the natural ones compatible with the
  left lineators.
* Acting by `x` with the half-braiding `c_{x,-}` is a module endofunctor, which tells the induced
  bimodule category from the one made with the reversed braiding.
* The choice between the braiding and its reverse in the induced bimodule category is harmless:
  equivalence and, whether or not `C` is degenerate, invertibility do not see it, and the
  products are those with the factors exchanged.
* Over every braided fusion category, degenerate or not, an inverse on one side is one on both;
  a module category is invertible exactly when its bimodule category is; invertible module
  categories are closed under products and inverses, and their classes form a group inside those
  of bimodule categories.
* Invertible module categories are indecomposable, with scalars as natural endomorphisms of the
  identity.
* Over a semisimple `C` these are the finite semisimple module categories of
  `DefectTQFT.SemisimpleModuleCategory` and, with the action written on the right, those of
  `CategoryTheory.SemisimpleModuleCat`; module functors are `CategoryTheory.LeftModuleFunctor`s.
-/

noncomputable section

namespace TensorCat.SemisimpleModuleCatSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory SemisimpleModuleCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

/-- An endomorphism of the acting object passes the middle associator of `C` acting on itself. -/
theorem braidingInv_twist {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
    {c : A} (f : c ⟶ c) (d m : A) :
    ((α_ d c m).inv ≫ (β_ c d).inv ▷ m ≫ (α_ c d m).hom) ≫ f ▷ (d ⊗ m) ≫ c ◁ 𝟙 (d ⊗ m) =
      𝟙 (d ⊗ (c ⊗ m)) ≫ d ◁ (f ▷ m) ≫
        ((α_ d c m).inv ≫ (β_ c d).inv ▷ m ≫ (α_ c d m).hom) := by
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp, Category.assoc]
  rw [← associator_naturality_left, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_inv_naturality_right]

/-- An endomorphism of the acting object passes the balancing of `C ⊠_C C = C`. -/
theorem braidingInv_balancing {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
    {a : A} (t : a ⟶ a) (b m n : A)
    (h4 : ((β_ (a ⊗ m) b).inv ▷ n ≫ (α_ (a ⊗ m) b n).hom) ≫ (α_ a m (b ⊗ n)).hom =
      ((α_ b a m).inv ≫ (β_ a b).inv ▷ m ≫ (α_ a b m).hom) ▷ n ≫
        (α_ a (b ⊗ m) n).hom ≫ a ◁ ((β_ m b).inv ▷ n ≫ (α_ m b n).hom)) :
    ((β_ (a ⊗ m) b).inv ▷ n ≫ (α_ (a ⊗ m) b n).hom) ≫
        (t ▷ m) ▷ (b ⊗ n) ≫ (α_ a m (b ⊗ n)).hom =
      ((α_ b a m).inv ≫ (β_ a b).inv ▷ m ≫ (α_ a b m).hom) ▷ n ≫
        ((t ▷ (b ⊗ m)) ▷ n ≫ (α_ a (b ⊗ m) n).hom) ≫
          a ◁ ((β_ m b).inv ▷ n ≫ (α_ m b n).hom) := by
  have hb : b ◁ (t ▷ m) ≫ (β_ (a ⊗ m) b).inv = (β_ (a ⊗ m) b).inv ≫ (t ▷ m) ▷ b := by
    rw [Iso.comp_inv_eq, Category.assoc, BraidedCategory.braiding_naturality_left,
      Iso.inv_hom_id_assoc]
  have bal : ((β_ (a ⊗ m) b).inv ▷ n ≫ (α_ (a ⊗ m) b n).hom) ≫ (t ▷ m) ▷ (b ⊗ n) =
      (b ◁ (t ▷ m)) ▷ n ≫ (β_ (a ⊗ m) b).inv ▷ n ≫ (α_ (a ⊗ m) b n).hom := by
    rw [← comp_whiskerRight_assoc, hb, comp_whiskerRight_assoc, associator_naturality_left,
      Category.assoc]
  have mid : ((α_ b a m).inv ≫ (β_ a b).inv ▷ m ≫ (α_ a b m).hom) ≫ t ▷ (b ⊗ m) =
      b ◁ (t ▷ m) ≫ (α_ b a m).inv ≫ (β_ a b).inv ▷ m ≫ (α_ a b m).hom := by
    simpa only [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp] using
      braidingInv_twist t b m
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) bal).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg _ h4).trans ?_)
  rw [← comp_whiskerRight_assoc, ← mid, comp_whiskerRight_assoc, Category.assoc]

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]

/-- The right action of the induced bimodule category is the left action. -/
theorem toBimod_actionObj (M : SemisimpleModuleCat k C) (m : M.carrier) (x : C.carrier) :
    MonoidalRightAction.actionObj (C := C.carrier) (D := M.toBimod.carrier) m x = x ⊙ₗ m :=
  rfl

/-- The induced left action is the given one. -/
theorem toBimod_leftActionObj (M : SemisimpleModuleCat k C) (m : M.carrier) (x : C.carrier) :
    MonoidalLeftAction.actionObj (C := C.carrier) (D := M.toBimod.carrier) x m = x ⊙ₗ m :=
  rfl

/-- Every module category is equivalent to itself. -/
theorem isEquivalent_refl (M : SemisimpleModuleCat k C) : IsEquivalent M M :=
  ⟨𝟙 M.toBimod, fun _ _ => rfl, (inferInstance : (𝟭 M.carrier).IsEquivalence)⟩

/-- Two module categories of which one vanishes and the other does not are not equivalent. -/
theorem not_isEquivalent_of_isZero {M N : SemisimpleModuleCat k C} (hM : ∀ m : M.carrier, IsZero m)
    {n : N.carrier} (hn : ¬ IsZero n) : ¬ IsEquivalent M N := by
  rintro ⟨F, -, hF⟩
  have := F.isRightExactLinear.1
  exact hn (((F.toFunctor.map_isZero (hM _))).of_iso (F.toFunctor.objObjPreimageIso n).symm)

/-- In the induced bimodule category the two actions are exchanged by the inverse braiding. -/
theorem toBimod_middleAssocIso (M : SemisimpleModuleCat k C) (c : C.carrier) (m : M.carrier)
    (d : C.carrier) :
    (αₗ d c m).hom ≫ (BimoduleCategory.middleAssocIso (M := M.toBimod.carrier) c m d).hom ≫
      (αₗ c d m).inv = (β_ c d).inv ⊵ₗ m := by
  change (αₗ d c m).hom ≫ ((αₗ d c m).inv ≫ (β_ c d).inv ⊵ₗ m ≫ (αₗ c d m).hom) ≫
    (αₗ c d m).inv = (β_ c d).inv ⊵ₗ m
  simp

/-- **The left action of `(x, c_{x,-})` is a module endofunctor.** In the induced bimodule category
`x ⊙ -`, made a bimodule functor by the half-braiding of `x` and the middle associator, has equal
lineators; this is the embedding of `C` in its centre on which `Pic(C)` is trivial. -/
theorem isModuleFunctor_actCenterObj (M : SemisimpleModuleCat k C) (x : C.carrier) :
    IsModuleFunctor (M.toBimod.actCenterObj (Center.ofBraidedObj x)) :=
  fun (m : M.carrier) (d : C.carrier) => by
    change ((αₗ x d m).inv ≫ (β_ x d).hom ⊵ₗ m) ≫ (αₗ d x m).hom =
      (αₗ x d m).inv ≫ (β_ x d).hom ⊵ₗ m ≫ (αₗ d x m).hom
    exact Category.assoc _ _ _

variable [IsSemisimple C.carrier]

/-- `C` as a module category over itself induces a bimodule category equivalent to `C`. -/
theorem self_toBimod_equivalent :
    ∃ F : (self C).toBimod ⟶ FinBimodCat.regular C, F.toFunctor.IsEquivalence :=
  ⟨selfToRegular C, (inferInstance : (𝟭 C.carrier).IsEquivalence)⟩

/-- **The induced bimodule category of `C` is the regular one, by the braiding.**  The family
`x ⊗ m ≅ m ⊗ x` of inverse braidings carries the induced middle associator to the associator of
`C` and the induced right associator to that of the tensor product, as a bimodule functor must. -/
theorem self_toBimod_braiding_coherent :
    (∀ c m d : C.carrier,
      (BimoduleCategory.middleAssocIso (M := (self C).toBimod.carrier) c m d).hom ≫
          c ◁ (β_ m d).inv = (β_ (c ⊗ m) d).inv ≫ (α_ c m d).hom) ∧
    ∀ m x y : C.carrier,
      ((self C).toBimod.rightAction.actionAssocIso m x y).hom ≫
          (𝟙 (y ⊗ x ⊗ m) : y ⊗ x ⊗ m ⟶ y ⊗ x ⊗ m) ≫ (β_ (x ⊗ m) y).inv ≫ (β_ m x).inv ▷ y =
        (β_ m (x ⊗ y)).inv ≫ (α_ m x y).inv :=
  ⟨fun c m d => braidingInv_middle c m d, fun m x y =>
    (congrArg _ (Category.id_comp _)).trans (braidingInv_associativity m x y).symm⟩

/-- The product `C ⊠_C M = M`. -/
theorem nonempty_product_self (M : SemisimpleModuleCat k C) : Nonempty (Product (self C) M M) :=
  ⟨⟨selfComposite M, isModuleComposite_selfComposite M⟩⟩

/-- In `C ⊠_C M = M` the product of the unit and `m` is `m` acted on by the unit. -/
theorem selfComposite_obj (M : SemisimpleModuleCat k C) (c : C.carrier) (m : M.carrier) :
    ((selfComposite M).functor.functor.obj c).obj m = c ⊙ₗ m :=
  rfl

/-- The category itself is invertible. -/
theorem isInvertible_self' : (self C).IsInvertible :=
  ⟨self C, nonempty_product_self (self C)⟩

omit [IsSemisimple C.carrier] in
/-- Nothing non-zero is a product with a module category whose objects all vanish. -/
theorem isEmpty_product_of_isZero {M N P : SemisimpleModuleCat k C}
    (hM : ∀ m : M.carrier, IsZero m) {p : P.carrier} (hp : ¬ IsZero p) :
    IsEmpty (Product M N P) :=
  ⟨fun c => hp (RelativeDeligneSanity.isZero_of_forall_isZero_left
    c.1.isRelativeDeligneProduct hM p)⟩

/-- A natural automorphism `θ` of the identity, compatible with tensor products, twists the left
lineator of the identity of `C`; the right lineator stays the identity. -/
def twistedSelf (θ : 𝟭 C.carrier ≅ 𝟭 C.carrier)
    (hθ : ∀ a b : C.carrier, θ.hom.app (a ⊗ b) = θ.hom.app a ⊗ₘ θ.hom.app b)
    (h1 : θ.hom.app (𝟙_ C.carrier) = 𝟙 (𝟙_ C.carrier)) : (self C).toBimod ⟶ (self C).toBimod :=
  { toFunctor := (𝟙 (self C).toBimod : (self C).toBimod ⟶ (self C).toBimod).toFunctor
    leftLinear := twistedLeftLinearOfNatIso (A := C.carrier) θ hθ h1
    rightLinear := (𝟙 (self C).toBimod : (self C).toBimod ⟶ (self C).toBimod).rightLinear
    isRightExactLinear := isRightExactLinear_id
    middle := fun (c : C.carrier) (m : C.carrier) (d : C.carrier) => by
      change ((α_ d c m).inv ≫ (β_ c d).inv ▷ m ≫ (α_ c d m).hom) ≫ θ.hom.app c ▷ (d ⊗ m) ≫
          c ◁ 𝟙 (d ⊗ m) =
        𝟙 (d ⊗ (c ⊗ m)) ≫ d ◁ (θ.hom.app c ▷ m) ≫
          ((α_ d c m).inv ≫ (β_ c d).inv ▷ m ≫ (α_ c d m).hom)
      exact braidingInv_twist (θ.hom.app c) d m }

/-- The twisted identity is not a module functor, unless the twist is trivial. -/
theorem not_isModuleFunctor_twistedSelf (θ : 𝟭 C.carrier ≅ 𝟭 C.carrier)
    (hθ : ∀ a b : C.carrier, θ.hom.app (a ⊗ b) = θ.hom.app a ⊗ₘ θ.hom.app b)
    (h1 : θ.hom.app (𝟙_ C.carrier) = 𝟙 (𝟙_ C.carrier)) (a : C.carrier)
    (ha : θ.hom.app a ≠ 𝟙 a) : ¬ IsModuleFunctor (twistedSelf θ hθ h1) := by
  intro h
  have h4 : 𝟙 (a ⊗ 𝟙_ C.carrier) = θ.hom.app a ▷ 𝟙_ C.carrier := h (𝟙_ C.carrier) a
  have h5 : θ.hom.app a ▷ 𝟙_ C.carrier ≫ (ρ_ a).hom = (ρ_ a).hom ≫ θ.hom.app a :=
    rightUnitor_naturality (θ.hom.app a)
  exact ha ((cancel_epi (ρ_ a).hom).1 (h5.symm.trans ((congrArg (· ≫ (ρ_ a).hom) h4.symm).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm))))

omit [IsSemisimple C.carrier] in
/-- The identity is a module functor. -/
theorem isModuleFunctor_identity (M : SemisimpleModuleCat k C) : IsModuleFunctor (𝟙 M.toBimod) :=
  fun _ _ => rfl

omit [IsSemisimple C.carrier] in
/-- The bimodule functor of a module functor is one. -/
theorem isModuleFunctor_of_moduleFunctor {M N : SemisimpleModuleCat k C}
    (F : M.carrier ⥤ N.carrier) [F.LeftLinear C.carrier] (hF : IsRightExactLinear k F) :
    IsModuleFunctor (moduleFunctor F hF) :=
  isModuleFunctor_moduleFunctor F hF

/-- A module category whose objects all vanish is not invertible. -/
theorem not_isInvertible_of_isZero (hC : ¬ IsZero (𝟙_ C.carrier)) (M : SemisimpleModuleCat k C)
    (hM : ∀ m : M.carrier, IsZero m) : ¬ M.IsInvertible := by
  rintro ⟨N, ⟨c, -⟩⟩
  exact hC (RelativeDeligneSanity.isZero_of_forall_isZero_left c.isRelativeDeligneProduct hM _)

/-- A natural automorphism `θ` of the identity, compatible with tensor products, twists the left
lineators of `C ⊠_C C = C`; the right ones stay. -/
def twistedSelfComposite (θ : 𝟭 C.carrier ≅ 𝟭 C.carrier)
    (hθ : ∀ a b : C.carrier, θ.hom.app (a ⊗ b) = θ.hom.app a ⊗ₘ θ.hom.app b)
    (h1 : θ.hom.app (𝟙_ C.carrier) = 𝟙 (𝟙_ C.carrier)) :
    FinBimodCat.Composite (self C).toBimod (self C).toBimod (self C).toBimod where
  functor := (selfComposite (self C)).functor
  isRelativeDeligneProduct := (selfComposite (self C)).isRelativeDeligneProduct
  leftLinear n :=
    @leftLinearComp C.carrier _ _ (self C).toBimod.carrier (self C).toBimod.carrier
      (self C).toBimod.carrier _ _ _ _ _ _ (𝟭 _)
      ((selfComposite (self C)).functor.functor.flip.obj n)
      (twistedLeftLinearOfNatIso (A := C.carrier) θ hθ h1) ((selfComposite (self C)).leftLinear n)
  rightLinear m := (selfComposite (self C)).rightLinear m
  isBimoduleBalanced := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := (selfComposite (self C)).isBimoduleBalanced
    refine ⟨fun (a : C.carrier) (m : C.carrier) {n n' : C.carrier} (g : n ⟶ n') => ?_, h₂,
      fun (a : C.carrier) (m : C.carrier) (n : C.carrier) (c : C.carrier) => ?_,
      fun (a : C.carrier) (m : C.carrier) (β : C.carrier) (n : C.carrier) => ?_, h₅⟩
    · change (a ⊗ m) ◁ g ≫ (θ.hom.app a ▷ m) ▷ n' ≫ (α_ a m n').hom =
        ((θ.hom.app a ▷ m) ▷ n ≫ (α_ a m n).hom) ≫ a ◁ m ◁ g
      rw [Category.assoc, whisker_exchange_assoc]
      exact congrArg (fun t => (θ.hom.app a ▷ m) ▷ n ≫ t) (associator_naturality_right a m g)
    · have e₂ := h₂ (θ.hom.app a ▷ m) n c
      have e₃ := h₃ a m n c
      refine (Category.assoc _ _ _).trans ((congrArg _ e₃).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₂).trans ?_)
      refine (Category.assoc _ _ _).trans (congrArg _ ?_)
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      exact (MonoidalRightAction.comp_actionHomLeft _ _ _).symm
    · change ((β_ (a ⊗ m) β).inv ▷ n ≫ (α_ (a ⊗ m) β n).hom) ≫
          (θ.hom.app a ▷ m) ▷ (β ⊗ n) ≫ (α_ a m (β ⊗ n)).hom =
        ((α_ β a m).inv ≫ (β_ a β).inv ▷ m ≫ (α_ a β m).hom) ▷ n ≫
          ((θ.hom.app a ▷ (β ⊗ m)) ▷ n ≫ (α_ a (β ⊗ m) n).hom) ≫
            a ◁ ((β_ m β).inv ▷ n ≫ (α_ m β n).hom)
      have h4 : ((β_ (a ⊗ m) β).inv ▷ n ≫ (α_ (a ⊗ m) β n).hom) ≫ (α_ a m (β ⊗ n)).hom =
          ((α_ β a m).inv ≫ (β_ a β).inv ▷ m ≫ (α_ a β m).hom) ▷ n ≫
            (α_ a (β ⊗ m) n).hom ≫ a ◁ ((β_ m β).inv ▷ n ≫ (α_ m β n).hom) := h₄ a m β n
      exact braidingInv_balancing (θ.hom.app a) β m n h4

/-- The twisted presentation of `C ⊠_C C = C` is not a product of module categories, unless the
twist is trivial. -/
theorem not_product_twistedSelfComposite (θ : 𝟭 C.carrier ≅ 𝟭 C.carrier)
    (hθ : ∀ a b : C.carrier, θ.hom.app (a ⊗ b) = θ.hom.app a ⊗ₘ θ.hom.app b)
    (h1 : θ.hom.app (𝟙_ C.carrier) = 𝟙 (𝟙_ C.carrier)) (a : C.carrier)
    (ha : θ.hom.app a ≠ 𝟙 a) :
    ∀ d : Product (self C) (self C) (self C), d.1 ≠ twistedSelfComposite θ hθ h1 := by
  rintro ⟨c, hc⟩ (rfl : c = _)
  have h := hc (𝟙_ C.carrier) a (𝟙_ C.carrier)
  have h' := isModuleComposite_selfComposite (self C) (𝟙_ C.carrier) a (𝟙_ C.carrier)
  have e := (cancel_mono _).1
    (((cancel_epi _).1 (h.symm.trans h')).trans (Category.id_comp _).symm)
  have e' : (θ.hom.app a ▷ 𝟙_ C.carrier) ▷ 𝟙_ C.carrier = 𝟙 ((a ⊗ 𝟙_ C.carrier) ⊗ 𝟙_ C.carrier) := e
  refine ha ?_
  rw [whiskerRight_id, ← cancel_epi (ρ_ (a ⊗ 𝟙_ C.carrier)).inv,
    ← cancel_mono (ρ_ (a ⊗ 𝟙_ C.carrier)).hom] at e'
  simp [whiskerRight_id] at e'
  exact (cancel_epi (ρ_ a).hom).1 ((cancel_mono (ρ_ a).inv).1 (by simpa using e'))

open VecG in
/-- The sign character moves the line of degree `-1`. -/
theorem signChar_app_ne_id :
    (characterIso (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ) PointedSkel.signChar).hom.app
      (single ℚ 1 (-1)) ≠ 𝟙 _ := fun h => by
  let ω : groupCohomology.mulCocycles₃ ℤˣ ℚˣ := 1
  have e := congrArg
    (fun f => mat f (PUnit.unit : (single ℚ ω (-1)).ι) (PUnit.unit : (single ℚ ω (-1)).ι)) h
  have e1 := (mat_mono_apply (k := ℚ) (X := single ℚ ω (-1)) (Y := single ℚ ω (-1))
    (Equiv.refl (single ℚ ω (-1)).ι) (Obj.DegPreserving.refl _)
    (fun i => (PointedSkel.signChar ((single ℚ ω (-1)).deg i) : ℚ)) PUnit.unit PUnit.unit).trans
    (if_pos rfl)
  have e2 : mat (𝟙 (single ℚ ω (-1))) (PUnit.unit : (single ℚ ω (-1)).ι) PUnit.unit = (1 : ℚ) := by
    rw [mat_id, Matrix.one_apply_eq]
  have e3 : ((PointedSkel.signChar (-1) : ℚˣ) : ℚ) = 1 := e1.symm.trans (e.trans e2)
  rw [PointedSkel.signChar_neg_one] at e3
  norm_num at e3

open VecG in
/-- On the graded vector spaces of `{1, -1}` with trivial braiding scalars, the sign character
twists the identity to a bimodule functor that is not a module functor. -/
theorem exists_not_isModuleFunctor :
    ∃ (C : FinTensorCat.{0, 0, 1} ℚ) (_ : BraidedCategory C.carrier)
      (_ : IsSemisimple C.carrier) (F : (self C).toBimod ⟶ (self C).toBimod),
      ¬ IsModuleFunctor F := by
  let ω : groupCohomology.mulCocycles₃ ℤˣ ℚˣ := 1
  refine ⟨FinTensorCat.vecG ℚ ω,
    braidedOfScalars 1 groupCohomology.isAbelianMulCocycle₃_one,
    VecG.isSemisimple ℚ ω, ?_⟩
  let : BraidedCategory (FinTensorCat.vecG ℚ ω).carrier :=
    braidedOfScalars 1 groupCohomology.isAbelianMulCocycle₃_one
  have : IsSemisimple (FinTensorCat.vecG ℚ ω).carrier := VecG.isSemisimple ℚ ω
  refine ⟨twistedSelf (characterIso ω PointedSkel.signChar)
    (characterIso_hom_app_tensor ω PointedSkel.signChar)
    (characterIso_hom_app_unit ω PointedSkel.signChar),
    not_isModuleFunctor_twistedSelf _ _ _ (single ℚ ω (-1)) signChar_app_ne_id⟩

open VecG in
/-- On graded vector spaces of `{1, -1}` some presentation of `C ⊠_C C = C` by bimodule
categories is not a product of module categories. -/
theorem exists_composite_not_product :
    ∃ (C : FinTensorCat.{0, 0, 1} ℚ) (_ : BraidedCategory C.carrier)
      (_ : IsSemisimple C.carrier)
      (c : FinBimodCat.Composite (self C).toBimod (self C).toBimod (self C).toBimod),
      ∀ d : Product (self C) (self C) (self C), d.1 ≠ c := by
  let ω : groupCohomology.mulCocycles₃ ℤˣ ℚˣ := 1
  let _ : BraidedCategory (FinTensorCat.vecG ℚ ω).carrier :=
    braidedOfScalars 1 groupCohomology.isAbelianMulCocycle₃_one
  have : IsSemisimple (FinTensorCat.vecG ℚ ω).carrier := VecG.isSemisimple ℚ ω
  refine ⟨FinTensorCat.vecG ℚ ω, inferInstance, this,
    twistedSelfComposite (characterIso ω PointedSkel.signChar)
      (characterIso_hom_app_tensor ω PointedSkel.signChar)
      (characterIso_hom_app_unit ω PointedSkel.signChar),
    not_product_twistedSelfComposite _ _ _ (single ℚ ω (-1)) signChar_app_ne_id⟩

/-- Every object of a module category over the vector spaces is projective; finitely generated
modules over the dual numbers are none. -/
theorem carrier_projective_vect :
    ∀ (M : SemisimpleModuleCat.{0, 0, 1} ℚ (FinTensorCat.vect ℚ)) (m : M.carrier), Projective m :=
  fun M m =>
    have := M.isFiniteAbelian
    projective_of_isSemisimple_of_isLocallyFinite ℚ m

section
variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]

/-- A module functor is the bimodule functor of its left linear structure, so module functors
are right exact linear functors with a left linear structure. -/
theorem eq_moduleFunctor_of_isModuleFunctor {M N : SemisimpleModuleCat k C}
    (F : M.toBimod ⟶ N.toBimod) (hF : IsModuleFunctor F) :
    letI : (show M.carrier ⥤ N.carrier from F.toFunctor).LeftLinear C.carrier := F.leftLinear
    F = moduleFunctor (show M.carrier ⥤ N.carrier from F.toFunctor) F.isRightExactLinear := by
  let := F.leftLinear
  exact BimoduleFunctor.ext_of_δ (M := M.toBimod.carrier) (N := N.toBimod.carrier) F _ rfl
    (fun _ _ => HEq.rfl) (fun m x => heq_of_eq (hF m x))

/-- Equivalent module categories compose. -/
theorem isEquivalent_trans {M N P : SemisimpleModuleCat k C} (h : IsEquivalent M N)
    (h' : IsEquivalent N P) : IsEquivalent M P := by
  obtain ⟨F, -, hF⟩ := h
  obtain ⟨G, -, hG⟩ := h'
  refine SemisimpleModuleCat.isEquivalent_of_toBimod ⟨F ≫ G, ?_⟩
  change (F.toFunctor ⋙ G.toFunctor).IsEquivalence
  infer_instance

/-- An equivalence of module categories has an inverse. -/
theorem isEquivalent_symm {M N : SemisimpleModuleCat k C} (h : IsEquivalent M N) :
    IsEquivalent N M := by
  obtain ⟨F, -, hF⟩ := h
  obtain ⟨G, ⟨η⟩, ⟨ε⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence F hF
  exact isEquivalent_of_toBimod ⟨G, Functor.IsEquivalence.mk' F.toFunctor
    (FinBimodCat.toFunctorIso ε).symm (FinBimodCat.toFunctorIso η)⟩

/-- Module categories are equivalent exactly when their induced bimodule categories are. -/
theorem isEquivalent_iff_toBimod (M N : SemisimpleModuleCat k C) :
    IsEquivalent M N ↔ M.toBimod.IsEquivalent N.toBimod :=
  ⟨fun ⟨F, _, hF⟩ => ⟨F, hF⟩, isEquivalent_of_toBimod⟩
end

section
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

/-- Two module categories over a braided fusion category have a product. -/
theorem exists_product_of_isFusion (M N : SemisimpleModuleCat k C) :
    ∃ P : SemisimpleModuleCat k C, Nonempty (Product M N P) :=
  exists_product M N

/-- An invertible module category induces an invertible bimodule category, whether or not `C` is
degenerate. -/
theorem isInvertible_toBimod' {M : SemisimpleModuleCat k C} (hM : M.IsInvertible) :
    M.toBimod.IsInvertible :=
  FurtherTheory.PicardClosure.isInvertible_toBimod_of_fusion hM

omit [IsAlgClosed k] [CharZero k] in
/-- **Conversely** a module category is invertible once its induced bimodule category has an
inverse among all bimodule categories. -/
theorem isInvertible_of_toBimod' {M : SemisimpleModuleCat k C} (hM : M.toBimod.IsInvertible) :
    M.IsInvertible :=
  FurtherTheory.PicardClosure.isInvertible_of_isInvertible_toBimod hM

/-- **Invertible module categories are indecomposable**: no direct sum `M ⊕ M` is invertible. -/
theorem not_isInvertible_square' (M : SemisimpleModuleCat k C) : ¬ M.square.IsInvertible :=
  FurtherTheory.PicardClosure.not_isInvertible_square M

/-- Natural endomorphisms of the identity of an invertible module category that commute with the
action are scalars, as they are for `C`. -/
theorem exists_smul_id_of_isInvertible' {M : SemisimpleModuleCat k C} (hM : M.IsInvertible)
    (f : 𝟙_ (ModuleEnd k C.carrier M.carrier) ⟶ 𝟙_ (ModuleEnd k C.carrier M.carrier)) :
    ∃ c : k, f = c • 𝟙 _ :=
  FurtherTheory.PicardClosure.exists_smul_id_of_isInvertible hM f

/-- If `M ⊠_C N` is `C` then so is `N ⊠_C M`, whether or not `C` is degenerate. -/
theorem product_two_sided {M N : SemisimpleModuleCat k C}
    (h : Nonempty (Product M N (self C))) : Nonempty (Product N M (self C)) :=
  FurtherTheory.PicardClosure.nonempty_product_symm h

/-- A module category `M` is invertible exactly when some `N` has `M ⊠_C N ≃ C ≃ N ⊠_C M`. -/
theorem isInvertible_iff_two_sided {M : SemisimpleModuleCat k C} :
    M.IsInvertible ↔ ∃ N : SemisimpleModuleCat k C,
      Nonempty (Product M N (self C)) ∧ Nonempty (Product N M (self C)) :=
  ⟨fun ⟨N, h⟩ => ⟨N, h, product_two_sided h⟩, fun ⟨N, h, _⟩ => ⟨N, h⟩⟩

/-- Invertible module categories are closed under products and inverses, whether or not `C` is
degenerate. -/
theorem isInvertible_closed {M N : SemisimpleModuleCat k C} (hM : M.IsInvertible)
    (hN : N.IsInvertible) :
    (∃ P : SemisimpleModuleCat k C, P.IsInvertible ∧ Nonempty (Product M N P)) ∧
      ∃ M' : SemisimpleModuleCat k C, M'.IsInvertible ∧
        Nonempty (Product M M' (self C)) ∧ Nonempty (Product M' M (self C)) := by
  obtain ⟨P, ⟨c⟩⟩ := exists_product M N
  obtain ⟨M', h⟩ := id hM
  exact ⟨⟨P, FurtherTheory.PicardClosure.isInvertible_product_of_fusion c hM hN, ⟨c⟩⟩,
    M', ⟨M, FurtherTheory.PicardClosure.nonempty_product_symm h⟩, h,
    FurtherTheory.PicardClosure.nonempty_product_symm h⟩

/-- **The Picard group as a subgroup of the Brauer–Picard group.** Whether or not `C` is
degenerate, the classes of the bimodule categories of invertible module categories form a
subgroup of the invertible classes of bimodule categories; two of them are the same exactly for
equivalent module categories, and classes of products are products of classes. -/
theorem exists_picard_subgroup :
    ∃ H : Subgroup (Skeleton (EquivClassCat C C))ˣ,
      (∀ u, u ∈ H ↔ ∃ M : SemisimpleModuleCat k C, M.IsInvertible ∧
        toSkeleton (⟨M.toBimod⟩ : EquivClassCat C C) = u) ∧
      (∀ M : SemisimpleModuleCat k C, M.IsInvertible →
        ∃ u ∈ H, (u : Skeleton (EquivClassCat C C)) = toSkeleton ⟨M.toBimod⟩) ∧
      (∀ M N : SemisimpleModuleCat k C,
        toSkeleton (⟨M.toBimod⟩ : EquivClassCat C C) = toSkeleton ⟨N.toBimod⟩ ↔
          M.IsEquivalent N) ∧
      ∀ M N P : SemisimpleModuleCat k C, Product M N P →
        toSkeleton (⟨P.toBimod⟩ : EquivClassCat C C) =
          toSkeleton ⟨M.toBimod⟩ * toSkeleton ⟨N.toBimod⟩ :=
  ⟨FurtherTheory.PicardClosure.picardSubgroup k C, fun _ => Iff.rfl,
    fun _ h => FurtherTheory.PicardClosure.exists_mem_picardSubgroup h,
    FurtherTheory.PicardClosure.bimodClassOf_eq_iff,
    fun _ _ _ c => FurtherTheory.PicardClosure.bimodClassOf_product c⟩
end

/-- A product of two module categories is unique up to equivalence of module categories. -/
theorem product_unique {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
    [BraidedCategory C.carrier] {M N P P' : SemisimpleModuleCat k C}
    (c : Product M N P) (c' : Product M N P') : IsEquivalent P P' := by
  obtain ⟨H, -, hH⟩ := c.1.exists_isInduced_isEquivalence c'.1 (𝟙 _) (𝟙 _)
    (inferInstanceAs (𝟭 M.carrier).IsEquivalence) (inferInstanceAs (𝟭 N.carrier).IsEquivalence)
  exact isEquivalent_of_toBimod ⟨H, hH⟩

/-- A module category over a semisimple category is exact. -/
theorem isExactModuleCategory_carrier {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [IsSemisimple C.carrier]
    (M : SemisimpleModuleCat k C) : IsExactModuleCategory k C.carrier M.carrier := by
  have := C.isFiniteAbelian
  have := M.isFiniteAbelian
  have : ActionLinear k C.carrier M.carrier :=
    actionLinear_of_isRightExactBilinear M.leftAction_bilinear
  exact isExactModuleCategory_of_isSemisimple k C.carrier M.carrier

open InversionExample in
/-- Over the lines of `ℤ/3` an invertible module category is not equivalent to the category. -/
theorem exists_isInvertible_not_isEquivalent_self :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (_ : IsSemisimple C.carrier)
      (M : SemisimpleModuleCat ℂ C), M.IsInvertible ∧ ¬ M.IsEquivalent (self C) := by
  obtain ⟨C, i, j, x, y, hxy⟩ := exists_picardClasses_ne
  refine ⟨C, i, j, ?_⟩
  by_contra hne
  push Not at hne
  refine hxy ?_
  obtain ⟨M, rfl⟩ := Quot.exists_rep x
  obtain ⟨N, rfl⟩ := Quot.exists_rep y
  exact Quot.sound (isEquivalent_trans (hne M.1 M.2) (isEquivalent_symm (hne N.1 N.2)))

/-- A right exact linear endofunctor that fixes a universal balanced functor is the identity. -/
theorem nonempty_iso_id_of_postcomp {k : Type w} [Field k] {A : Type u} [Category.{v} A]
    [MonoidalCategory A] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction A M] {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction A N] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    {B : BalancedFunctor k A M N P} (h : IsRelativeDeligneProduct k B) {G : P ⥤ P}
    (hG : IsRightExactLinear k G)
    (e : B.postcomp G hG ≅ B.postcomp (𝟭 P) isRightExactLinear_id) : Nonempty (G ≅ 𝟭 P) := by
  obtain ⟨a, rfl⟩ := h.abelian
  exact RelativeDeligneSanity.factorization_unique h hG isRightExactLinear_id e

/-- An object acting as the identity on the first factor, compatibly with the right action,
acts as the identity on the composite. -/
theorem nonempty_actionLeft_iso_id {k : Type w} [Field k] {A B D : FinTensorCat.{w, v, u} k}
    {M : FinBimodCat k A B} {N : FinBimodCat k B D} {P : FinBimodCat k A D}
    (c : FinBimodCat.Composite M N P) (x : A.carrier) (e : ∀ m : M.carrier, x ⊙ₗ m ≅ m)
    (he : ∀ {m m' : M.carrier} (f : m ⟶ m'), x ⊴ₗ f ≫ (e m').hom = (e m).hom ≫ f)
    (hb : ∀ (m : M.carrier) (b : B.carrier),
      (e m).hom ⊵ᵣ b =
        (BimoduleCategory.middleAssocIso x m b).hom ≫ (e (m ⊙ᵣ b)).hom) :
    Nonempty (MonoidalLeftAction.actionLeft P.carrier x ≅ 𝟭 P.carrier) := by
  have hG : IsRightExactLinear k (MonoidalLeftAction.actionLeft P.carrier x) :=
    P.leftAction_bilinear.1 x
  let φ : (c.functor.postcomp (MonoidalLeftAction.actionLeft P.carrier x) hG).functor ≅
      (c.functor.postcomp (𝟭 _) isRightExactLinear_id).functor :=
    NatIso.ofComponents
      (fun m => NatIso.ofComponents
        (fun n => (Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj n) x m) ≪≫
          (c.functor.functor.mapIso (e m)).app n)
        (fun {n n'} g => by
          change x ⊴ₗ (c.functor.functor.obj m).map g ≫
              μₗ (c.functor.functor.flip.obj n') x m ≫
              (c.functor.functor.map (e m).hom).app n' =
            (μₗ (c.functor.functor.flip.obj n) x m ≫ (c.functor.functor.map (e m).hom).app n) ≫
              (c.functor.functor.obj m).map g
          have h : x ⊴ₗ (c.functor.functor.obj m).map g ≫
                μₗ (c.functor.functor.flip.obj n') x m =
              μₗ (c.functor.functor.flip.obj n) x m ≫ (c.functor.functor.obj (x ⊙ₗ m)).map g := by
            rw [← cancel_epi (δₗ (c.functor.functor.flip.obj n) x m), ← Category.assoc]
            refine ((congrArg (· ≫ _) (c.isBimoduleBalanced.1 x m g).symm).trans ?_)
            simp
          rw [← Category.assoc, h, Category.assoc, Category.assoc, NatTrans.naturality]))
      (fun {m m'} f => by
        ext n
        change x ⊴ₗ (c.functor.functor.flip.obj n).map f ≫
            μₗ (c.functor.functor.flip.obj n) x m' ≫
              (c.functor.functor.flip.obj n).map (e m').hom =
          (μₗ (c.functor.functor.flip.obj n) x m ≫ (c.functor.functor.flip.obj n).map (e m).hom) ≫
            (c.functor.functor.flip.obj n).map f
        have h := μₗ_naturality_right (c.functor.functor.flip.obj n) x f
        rw [← Category.assoc, h, Category.assoc, Category.assoc, ← Functor.map_comp,
          ← Functor.map_comp, he])
  refine nonempty_iso_id_of_postcomp c.isRelativeDeligneProduct hG
    (BalancedFunctor.isoMk φ fun m b n => ?_)
  change x ⊴ₗ (c.functor.balancing m b n).hom ≫
      μₗ (c.functor.functor.flip.obj (b ⊙ₗ n)) x m ≫
        (c.functor.functor.map (e m).hom).app (b ⊙ₗ n) =
    (μₗ (c.functor.functor.flip.obj n) x (m ⊙ᵣ b) ≫
      (c.functor.functor.map (e (m ⊙ᵣ b)).hom).app n) ≫ (c.functor.balancing m b n).hom
  have h4 := c.isBimoduleBalanced.2.2.2.1 x m b n
  have hn := c.functor.balancing_naturality (e m).hom (𝟙 b) (𝟙 n)
  simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom,
    MonoidalLeftAction.actionHomRight_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id] at hn
  rw [hb, Functor.map_comp, NatTrans.comp_app, Category.assoc] at hn
  rw [← cancel_epi ((c.functor.functor.map (BimoduleCategory.middleAssocIso x m b).hom).app n ≫
    δₗ (c.functor.functor.flip.obj n) x (m ⊙ᵣ b))]
  simp only [Category.assoc]
  rw [← reassoc_of% h4]
  simp [hn]

section Forget

open VecG

/-- Vector spaces, on which graded vector spaces act through the forgetful functor. -/
def forgetModule (G : Type) [Group G] [Finite G] :
    SemisimpleModuleCat ℚ (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ G ℚˣ)) where
  carrier := FGModuleCat.{0} ℚ
  leftAction := VecG.forgetAction ℚ G
  isFiniteAbelian := fgModuleCat_isFiniteAbelian
  isSemisimple := fgModuleCat_isSemisimple
  leftAction_bilinear :=
    ⟨VecG.isRightExactLinear_actionLeft_forgetAction ℚ G,
      VecG.isRightExactLinear_actionRight_forgetAction ℚ G⟩

/-- **A non-zero module category that is not invertible**: vector spaces over the graded vector
spaces of `{1, -1}` with trivial braiding. -/
theorem exists_nonzero_not_isInvertible :
    ∃ (C : FinTensorCat.{0, 0, 1} ℚ) (_ : BraidedCategory C.carrier) (_ : IsSemisimple C.carrier)
      (M : SemisimpleModuleCat ℚ C), (∃ m : M.carrier, ¬ IsZero m) ∧ ¬ M.IsInvertible := by
  let ω : groupCohomology.mulCocycles₃ ℤˣ ℚˣ := 1
  let _ : BraidedCategory (FinTensorCat.vecG ℚ ω).carrier :=
    braidedOfScalars 1 groupCohomology.isAbelianMulCocycle₃_one
  let _ : BraidedCategory (VecG ℚ ω) :=
    braidedOfScalars 1 groupCohomology.isAbelianMulCocycle₃_one
  have hs : IsSemisimple (FinTensorCat.vecG ℚ ω).carrier := VecG.isSemisimple ℚ ω
  refine ⟨_, inferInstance, hs, forgetModule ℤˣ, ⟨FGModuleCat.of ℚ ℚ, ?_⟩, ?_⟩
  · intro h
    have := congrArg (fun f => f.hom.hom (1 : ℚ)) ((IsZero.iff_id_eq_zero _).1 h)
    exact one_ne_zero (α := ℚ) this
  rintro ⟨N, ⟨c, -⟩⟩
  let x : VecG ℚ ω := single ℚ ω (-1)
  let e : ∀ m : FGModuleCat.{0} ℚ, FGModuleCat.of ℚ (PUnit → m) ≅ m := fun m =>
    (LinearEquiv.funUnique PUnit ℚ m).toFGModuleCatIso
  obtain ⟨i⟩ := nonempty_actionLeft_iso_id c x
    e
    (fun f => rfl)
    (fun m b => by
      let m' : FGModuleCat.{0} ℚ := m
      let b' : VecG ℚ ω := b
      refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
      funext i
      change v i PUnit.unit =
        matAct m' (mat (β_ x b').inv) (fun (p : b'.ι × x.ι) => v p.1 p.2) (PUnit.unit, i)
      have hm : mat (β_ x b').inv = Matrix.of fun (p : (b' ⊗ x).ι) (q : (x ⊗ b').ι) =>
          if Equiv.prodComm _ _ p = q then (1 : ℚ) else 0 := by
        ext p q
        refine (mat_mono_apply (Equiv.prodComm _ _).symm (degPreserving_prodComm x b').symm
          _ p q).trans ?_
        simp [Matrix.of_apply]
        rfl
      rw [hm]
      exact ((matAct_of_equiv m' _ _ _ _).trans (one_smul ℚ _)).symm)
  have j : x ≅ 𝟙_ (VecG ℚ ω) := (ρ_ x).symm ≪≫ i.app (𝟙_ (VecG ℚ ω))
  exact absurd (single_iso_iff.mp ⟨j⟩) (by decide)

/-- Vector spaces have one simple object and graded vector spaces of `{1, -1}` two: the two module
categories are not equivalent. -/
theorem not_isEquivalent_forget_self :
    ∀ [BraidedCategory (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)).carrier]
      [IsSemisimple (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)).carrier],
      ¬ (forgetModule ℤˣ).IsEquivalent
        (self (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ))) := by
  intro _ _
  rintro ⟨F, -, hF⟩
  let ω : groupCohomology.mulCocycles₃ ℤˣ ℚˣ := 1
  let E : FGModuleCat.{0} ℚ ⥤ VecG ℚ ω := F.toFunctor
  have : E.IsEquivalence := hF
  have : E.Additive := F.isRightExactLinear.1
  have hp : ∀ g : ℤˣ, Nonempty (E.objPreimage (single ℚ ω g) ≅ FGModuleCat.of ℚ ℚ) := fun g => by
    have : Simple (E.objPreimage (single ℚ ω g)) :=
      (BraidRep.simple_map_iff E _).1
        ((Simple.iff_of_iso (E.objObjPreimageIso _)).2 (single_simple g))
    exact fgModuleCat_simple_iso _
  obtain ⟨a⟩ := hp 1
  obtain ⟨b⟩ := hp (-1)
  exact absurd (single_iso_iff.mp ⟨(E.objObjPreimageIso _).symm ≪≫ E.mapIso (a ≪≫ b.symm) ≪≫
    E.objObjPreimageIso _⟩) (by decide : (1 : ℤˣ) ≠ -1)

/-- Over the trivial group graded vector spaces and vector spaces are equivalent module
categories with different carriers. -/
theorem isEquivalent_self_forget
    [BraidedCategory (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ PUnit ℚˣ)).carrier]
    [IsSemisimple (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ PUnit ℚˣ)).carrier] :
    (self (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ PUnit ℚˣ))).IsEquivalent
      (forgetModule PUnit) := by
  let ω : groupCohomology.mulCocycles₃ PUnit ℚˣ := 1
  let k₁ : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  let _ := forgetAction ℚ PUnit
  let F : VecG ℚ ω ⥤ FGModuleCat.{0} ℚ := MonoidalLeftAction.actionRight (VecG ℚ ω) k₁
  have hfull : F.Full := ⟨fun {X Y} g => by
    let L : (X.ι → ℚ) →ₗ[ℚ] (Y.ι → ℚ) := g.hom.hom
    let M : Matrix X.ι Y.ι ℚ := Matrix.of fun i j => L (Pi.single i 1) j
    refine ⟨ofMat M fun _ _ h => absurd (Subsingleton.elim _ _) h, FGModuleCat.hom_ext ?_⟩
    change matAct ℚ M = L
    refine (Pi.basisFun ℚ X.ι).ext fun i => funext fun j => ?_
    simp [M, matAct_apply, Pi.single_apply]⟩
  have hfaith : F.Faithful := ⟨fun {X Y} f g h => by
    refine hom_ext fun i j => ?_
    have h' := congrArg (fun t => t.hom.hom (Pi.single i (1 : ℚ)) j) h
    change matAct k₁ (mat f) (Pi.single i 1) j = matAct k₁ (mat g) (Pi.single i 1) j at h'
    simp [matAct_apply, Pi.single_apply] at h'
    exact h'⟩
  have hess : F.EssSurj := ⟨fun V => ⟨Obj.of ℚ ω (Fin (Module.finrank ℚ V)) fun _ => 1,
    ⟨(Module.finBasis ℚ V).equivFun.symm.toFGModuleCatIso⟩⟩⟩
  have hF : F.IsEquivalence := { }
  let _ : (show (self (FinTensorCat.vecG ℚ ω)).carrier ⥤ (forgetModule PUnit).carrier from F).LeftLinear
      (FinTensorCat.vecG ℚ ω).carrier :=
    (selfComposite (forgetModule PUnit)).leftLinear k₁
  exact ⟨moduleFunctor (M := self (FinTensorCat.vecG ℚ ω)) (N := forgetModule PUnit) F
    ((forgetModule PUnit).leftAction_bilinear.2 k₁), isModuleFunctor_moduleFunctor _ _, hF⟩

end Forget

/-- **A non-example**: the finite modules over the dual numbers, on which vector spaces act right
exactly, have all that is asked of a module category but semisimplicity. -/
theorem exists_not_semisimple_vect_module :
    ∃ B : FinBimodCat.{0, 0, 1} ℚ (FinTensorCat.vect ℚ) (FinTensorCat.vect ℚ),
      IsFiniteAbelian ℚ B.carrier ∧ IsRightExactBilinear ℚ
          (MonoidalLeftAction.curriedAction (FinTensorCat.vect ℚ).carrier B.carrier) ∧
        ¬ IsSemisimple B.carrier :=
  have : Module.Finite ℚ (DualNumber ℚ) := FiniteModules.finite_dualNumber ℚ
  ⟨CommModules.commBimod ℚ ℚ ℚ (DualNumber ℚ),
    (CommModules.commBimod ℚ ℚ ℚ (DualNumber ℚ)).isFiniteAbelian,
    (CommModules.commBimod ℚ ℚ ℚ (DualNumber ℚ)).leftAction_bilinear,
    fun h => FiniteModules.not_isSemisimple_dualNumber ℚ h⟩

section Functors

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier]

/-- `c ↦ c ⊙ m`, the action on an object `m`, with the associators of the action. -/
def actOn (M : SemisimpleModuleCat k C) (m : M.carrier) : (self C).toBimod ⟶ M.toBimod :=
  letI F : (self C).carrier ⥤ M.carrier := MonoidalLeftAction.actionRight C.carrier m
  letI : F.LeftLinear C.carrier := (selfComposite M).leftLinear m
  moduleFunctor F (M.leftAction_bilinear.2 m)

/-- Acting on an object is a module functor with the expected values and lineators. -/
theorem isModuleFunctor_actOn (M : SemisimpleModuleCat k C) (m : M.carrier) (c : C.carrier) :
    IsModuleFunctor (actOn M m) ∧ (actOn M m).toFunctor.obj c = c ⊙ₗ m :=
  ⟨fun _ _ => rfl, rfl⟩

/-- Module functors compose. -/
theorem isModuleFunctor_comp' {M N P : SemisimpleModuleCat k C} {F : M.toBimod ⟶ N.toBimod}
    {G : N.toBimod ⟶ P.toBimod} (hF : IsModuleFunctor F) (hG : IsModuleFunctor G) :
    IsModuleFunctor (F ≫ G) :=
  SemisimpleModuleCat.isModuleFunctor_comp hF hG

omit [IsSemisimple C.carrier] in
/-- Between module functors a natural transformation that commutes with the left lineators
commutes with the right ones: morphisms of module functors are those of the left structures. -/
theorem transformation_of_left {M N : SemisimpleModuleCat k C} {F G : M.toBimod ⟶ N.toBimod}
    (hF : IsModuleFunctor F) (hG : IsModuleFunctor G) (η : F.toFunctor ⟶ G.toFunctor)
    (h : ∀ (c : C.carrier) (m : M.toBimod.carrier),
      δₗ F.toFunctor c m ≫ (c ⊴ₗ η.app m) = η.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m) :
    IsBimoduleTransformation C.carrier C.carrier η :=
  ⟨h, fun m d =>
    ((congrArg (fun t => t ≫ _) (hF m d)).trans (h d m)).trans
      (congrArg (fun t => _ ≫ t) (hG m d)).symm⟩

omit [IsSemisimple C.carrier] in
/-- Equivalence of module categories is a right exact linear equivalence with a left linear
structure: the braiding does not enter. -/
theorem isEquivalent_iff_leftLinear (M N : SemisimpleModuleCat k C) :
    IsEquivalent M N ↔ ∃ (F : M.carrier ⥤ N.carrier) (_ : F.LeftLinear C.carrier),
      IsRightExactLinear k F ∧ F.IsEquivalence :=
  ⟨fun ⟨F, _, hF⟩ => ⟨F.toFunctor, F.leftLinear, F.isRightExactLinear, hF⟩,
    fun ⟨F, _, hF, he⟩ => ⟨moduleFunctor F hF, fun _ _ => rfl, he⟩⟩

/-- Equivalence through the braiding `b`, with `b` written out. -/
def EquivalentThrough (b : BraidedCategory C.carrier) (M N : SemisimpleModuleCat k C) : Prop :=
  @IsEquivalent k _ C b M N

omit [IsSemisimple C.carrier] [BraidedCategory C.carrier] in
/-- Any two braidings, in particular a braiding and its reverse, give the same equivalences. -/
theorem isEquivalent_reverse_iff (b b' : BraidedCategory C.carrier)
    (M N : SemisimpleModuleCat k C) : EquivalentThrough b' M N ↔ EquivalentThrough b M N :=
  ⟨fun ⟨F, _, hF⟩ => ⟨@moduleFunctor k _ C b M N (show M.carrier ⥤ N.carrier from F.toFunctor)
      F.leftLinear F.isRightExactLinear, fun _ _ => rfl, hF⟩,
    fun ⟨F, _, hF⟩ => ⟨@moduleFunctor k _ C b' M N
      (show M.carrier ⥤ N.carrier from F.toFunctor) F.leftLinear F.isRightExactLinear,
      fun _ _ => rfl, hF⟩⟩

/-- A product through the braiding `b`, with `b` written out. -/
def ProductThrough (b : BraidedCategory C.carrier) (M N P : SemisimpleModuleCat k C) :=
  @Product k _ C b M N P

/-- The reverse of the braiding `b`, with `b` written out. -/
@[reducible]
def reverseOf (b : BraidedCategory C.carrier) : BraidedCategory C.carrier :=
  @reverseBraiding C.carrier _ _ b

/-- Invertibility through the braiding `b`, with `b` written out. -/
def InvertibleThrough (b : BraidedCategory C.carrier) (M : SemisimpleModuleCat k C) : Prop :=
  @SemisimpleModuleCat.IsInvertible k _ C b _ M

omit [IsSemisimple C.carrier] [BraidedCategory C.carrier] in
/-- The products through the reversed braiding are the products through the braiding with the
factors exchanged. -/
theorem nonempty_product_reverse (b : BraidedCategory C.carrier)
    (M N P : SemisimpleModuleCat k C) :
    Nonempty (ProductThrough (reverseOf b) N M P) ↔
      Nonempty (ProductThrough b M N P) :=
  letI := b
  ⟨fun ⟨c⟩ => ⟨⟨@swapComposite k _ C (reverseBraiding C.carrier) N M P c.1,
      @isModuleComposite_swapComposite k _ C (reverseBraiding C.carrier) N M P c.1 c.2⟩⟩,
    fun ⟨c⟩ => ⟨⟨swapComposite c.1, isModuleComposite_swapComposite c.2⟩⟩⟩

end Functors

/-- The reversed braiding gives the same invertible module categories, whether or not `C` is
degenerate. -/
theorem isInvertible_reverse_iff {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : FinTensorCat.{w, w, w + 1} k} [IsFusion k C.carrier] (b : BraidedCategory C.carrier)
    (M : SemisimpleModuleCat k C) :
    InvertibleThrough (reverseOf b) M ↔ InvertibleThrough b M :=
  letI := b
  FurtherTheory.PicardClosure.isInvertible_reverse_iff_of_fusion

open VecG in
/-- On the lines of `{1, -1}` acting on their sum is a module functor other than the identity: it
sends the unit to an object that is not the unit. -/
theorem exists_nontrivial_moduleFunctor :
    ∃ (C : FinTensorCat.{0, 0, 1} ℚ) (_ : BraidedCategory C.carrier)
      (_ : IsSemisimple C.carrier) (F : (self C).toBimod ⟶ (self C).toBimod),
      IsModuleFunctor F ∧ IsEmpty (F.toFunctor.obj (𝟙_ C.carrier) ≅ 𝟙_ C.carrier) := by
  let ω : groupCohomology.mulCocycles₃ ℤˣ ℚˣ := 1
  let _ : BraidedCategory (FinTensorCat.vecG ℚ ω).carrier :=
    braidedOfScalars 1 groupCohomology.isAbelianMulCocycle₃_one
  have hs : IsSemisimple (FinTensorCat.vecG ℚ ω).carrier := VecG.isSemisimple ℚ ω
  refine ⟨FinTensorCat.vecG ℚ ω, inferInstance, hs,
    actOn (self _) (Obj.of ℚ ω ℤˣ id), fun _ _ => rfl, ⟨fun e => ?_⟩⟩
  obtain ⟨j, hj⟩ := exists_deg_eq_of_iso e.symm ((PUnit.unit, (-1 : ℤˣ)) : _ × _)
  exact absurd (show (1 : ℤˣ) = 1 * -1 from hj) (by decide)

section DirectSum

attribute [local instance] Square.leftAction

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}

/-- The direct sum of a module category with itself is one, and acts componentwise. -/
theorem square_action (M : SemisimpleModuleCat k C) (c : C.carrier) (m m' : M.carrier) :
    (c ⊙ₗ ((m, m') : M.square.carrier) : M.square.carrier) = (c ⊙ₗ m, c ⊙ₗ m') :=
  square_actionObj M c m m'

end DirectSum

section OtherForms

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}

/-- Over a semisimple `C` these are the finite semisimple module categories of
`DefectTQFT.SemisimpleModuleCategory`, with the same category and action: right exactness follows
from bilinearity. -/
theorem exists_equiv_semisimpleModuleCategory [IsSemisimple C.carrier] :
    ∃ e : SemisimpleModuleCat k C ≃ DefectTQFT.SemisimpleModuleCategory.{w, v, u} k C.carrier,
      ∀ M, (e M).toLinearModuleCat = { carrier := M.carrier, actionLinear := M.actionLinear } :=
  ⟨equivSemisimpleModuleCategory, fun _ => rfl⟩

/-- Over a semisimple `C` these are the right module categories of
`CategoryTheory.SemisimpleModuleCat` over the monoidal opposite, with `m ⊙ᵣ x = x ⊙ₗ m`. -/
theorem equivRight_actionObj [IsSemisimple C.carrier] (M : SemisimpleModuleCat k C) (m : M.carrier)
    (x : C.carrier) :
    MonoidalRightAction.actionObj (C := C.mop.carrier) (D := (equivRight M).carrier) m (.mop x) =
      x ⊙ₗ m :=
  rfl

/-- The module functors here are those of `CategoryTheory.LeftModuleFunctor`. -/
theorem isModuleFunctor_iff_leftModuleFunctor [BraidedCategory C.carrier]
    {M N : SemisimpleModuleCat k C} (F : M.toBimod ⟶ N.toBimod) :
    IsModuleFunctor F ↔ ∃ (G : LeftModuleFunctor k C.carrier M.carrier N.carrier)
      (hG : IsRightExactLinear k G.functor), F = moduleFunctor G.functor hG := by
  refine ⟨fun hF => ?_, fun ⟨_, _, h⟩ => h ▸ fun _ _ => rfl⟩
  obtain ⟨h₁, h₂, h₃⟩ := F.isRightExactLinear
  exact ⟨{ functor := F.toFunctor
           leftLinear := F.leftLinear
           isRightExactLinear := ⟨h₁, h₂, h₃⟩ },
    F.isRightExactLinear, eq_moduleFunctor_of_isModuleFunctor F hF⟩

end OtherForms

end TensorCat.SemisimpleModuleCatSanity

end
