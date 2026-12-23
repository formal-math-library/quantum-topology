import Canon.Topology.Category.CompactlyGenerated.Based
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.SetTheory.Cardinal.Finite

universe u w v₁ u₁

open CategoryTheory Topology TopologicalSpace Limits MonoidalCategory

namespace WeakHausdorffTop.Sanity

/-- The k-ification of a compactly generated space, viewed as a weak Hausdorff space, is the same
space: `k(jX) = X` as topological spaces.
Catalogue: ht-con-k-ification-functor-and-forgetful-embedding-between-weak-hau. -/
theorem kification_toWeakHausdorffTop_obj (X : CGWHTop.{u, w}) :
    (WeakHausdorffTop.kification.{u, w}.obj (CGWHTop.toWeakHausdorffTop.obj X)).obj.toTop =
      X.obj.toTop := by
  change @TopCat.of X.obj.toTop (compactlyGenerated.{u} X.obj.toTop) = X.obj.toTop
  rw [← eq_compactlyGenerated.{u} (X := X.obj.toTop)]

/-- The identity map from the k-ification `kX` of a weak Hausdorff space to `X` is continuous.
Catalogue: ht-con-k-ification-functor-and-forgetful-embedding-between-weak-hau. -/
theorem continuous_kification_to_self (X : WeakHausdorffTop.{u, w}) :
    Continuous (X := (WeakHausdorffTop.kification.{u, w}.obj X).obj.toTop) (Y := X.obj)
      (fun x => x) := by
  have hle : compactlyGenerated.{u} X.obj ≤ X.obj.str := by
    simp only [compactlyGenerated, ← continuous_iff_coinduced_le, continuous_sigma_iff,
      Sigma.forall]
    exact fun _ f => f.2
  exact continuous_id_of_le hle

end WeakHausdorffTop.Sanity

namespace CategoryTheory.BasedObject.Sanity

/-- The one-point space as an object of `CGWHTop`. -/
def cgwhPoint : CGWHTop.{u, w} :=
  ⟨CompactlyGenerated.of.{u} PUnit.{w + 1}, by constructor; intros; exact isClosed_discrete _⟩

/-- The one-point space is terminal in `CGWHTop`. -/
def cgwhPointIsTerminal : IsTerminal cgwhPoint.{u, w} :=
  IsTerminal.ofUniqueHom
    (fun X => ObjectProperty.homMk (ConcreteCategory.ofHom (C := CompactlyGenerated.{u, w})
      (ContinuousMap.const _ PUnit.unit)))
    (fun X m => by
      apply ObjectProperty.hom_ext
      exact ConcreteCategory.hom_ext _ _ fun _ => rfl)

instance : HasTerminal CGWHTop.{u, w} := cgwhPointIsTerminal.hasTerminal

/-- For `V = CGWHTop`, the category of based objects is the category `PointedCGWHTop` of based
compactly generated spaces.
Catalogue: ht-con-category-of-based-objects. -/
theorem basedObject_cgwhTop_equivalence :
    Nonempty (BasedObject CGWHTop.{u, w} ≌ PointedCGWHTop.{u, w}) :=
  ⟨(Under.mapIso (terminalIsoIsTerminal cgwhPointIsTerminal.{u, w})).symm⟩

variable {V : Type u₁} [Category.{v₁} V]

/-- The one-point based object `(∗, 𝟙)`. -/
noncomputable abbrev point (V : Type u₁) [Category.{v₁} V] [HasTerminal V] : Under (⊤_ V) :=
  Under.mk (𝟙 (⊤_ V))

/-- The one-point based object `(∗, 𝟙)` is a zero object of `V_*`.
Catalogue: ht-con-category-of-based-objects. -/
theorem isZero_point [HasTerminal V] : IsZero (point V : BasedObject V) where
  unique_to Y := ⟨⟨⟨Under.homMk Y.hom (by simp)⟩, fun f =>
    Under.UnderMorphism.ext (by simpa using Under.w f)⟩⟩
  unique_from Y := ⟨⟨⟨Under.homMk (terminal.from _) (terminal.hom_ext _ _)⟩, fun f =>
    Under.UnderMorphism.ext (terminal.hom_ext _ _)⟩⟩

/-- In `Type`, the 0-sphere `S⁰ = ∗ ⨿ ∗` has exactly two elements.
Catalogue: ht-def-s. -/
theorem natCard_sphereZero_type : Nat.card (BasedObject.sphereZero Type).right = 2 := by
  have e : (BasedObject.sphereZero Type).right ≃ Bool :=
    (Types.binaryCoproductIso (⊤_ Type) (⊤_ Type)).toEquiv.trans
      ((Equiv.sumCongr Types.terminalIso.toEquiv Types.terminalIso.toEquiv).trans
        Equiv.boolEquivPUnitSumPUnit.symm)
  rw [Nat.card_congr e]
  simp

/-- `S⁰` is the free based object on one point: based maps `S⁰ → X` correspond to maps `∗ → X`.
Catalogue: ht-def-s. -/
theorem sphereZero_hom_equiv [HasTerminal V] [HasBinaryCoproduct (⊤_ V) (⊤_ V)]
    (X : Under (⊤_ V)) : Nonempty ((BasedObject.sphereZero V ⟶ X) ≃ (⊤_ V ⟶ X.right)) :=
  ⟨{ toFun := fun f => coprod.inr ≫ f.right
     invFun := fun g => Under.homMk (coprod.desc X.hom g) (coprod.inl_desc X.hom g)
     left_inv := fun f => by
       apply Under.UnderMorphism.ext
       apply coprod.hom_ext
       · exact (coprod.inl_desc X.hom (coprod.inr ≫ f.right)).trans (Under.w f).symm
       · exact coprod.inr_desc X.hom (coprod.inr ≫ f.right)
     right_inv := fun g => coprod.inr_desc X.hom g }⟩

/-- The pushout of `∗ ← A → B` along an epimorphism `A → B` is terminal. -/
theorem isTerminal_pushout_of_epi [HasTerminal V] [HasPushouts V] {A B : V} (f : A ⟶ B)
    [Epi f] : Nonempty (IsTerminal (pushout (terminal.from A) f)) := by
  have h0 : pushout.inl (terminal.from A) f ≫ terminal.from (pushout (terminal.from A) f) =
      𝟙 _ := terminal.hom_ext _ _
  have h1 : f ≫ pushout.inr (terminal.from A) f ≫ terminal.from (pushout (terminal.from A) f) =
      terminal.from A := terminal.hom_ext _ _
  refine ⟨IsTerminal.ofIso terminalIsTerminal ⟨pushout.inl _ _, terminal.from _, h0, ?_⟩⟩
  apply pushout.hom_ext
  · simp only [reassoc_of% h0, Category.comp_id]
  · rw [← cancel_epi f]
    simp only [Category.comp_id, reassoc_of% h1, pushout.condition]

/-- The smash product `X ∧ ∗` of any based object with the one-point based object is terminal.
Catalogue: ht-con-smash-product-of-based-objects-in-a-cartesian-closed-categor. -/
theorem isTerminal_smash_point [HasTerminal V] [HasBinaryProducts V] [HasPushouts V]
    (X : Under (⊤_ V)) : Nonempty (IsTerminal (BasedObject.smash X (point V)).right) := by
  have : Epi (BasedObject.wedgeToProd X (point V)) :=
    SplitEpi.epi ⟨prod.fst ≫ pushout.inl X.hom (point V).hom, by
      apply prod.hom_ext
      · simp only [Category.assoc]
        rw [BasedObject.wedgeToProd, pushout.inl_desc_assoc, prod.lift_fst, Category.comp_id,
          Category.id_comp]
      · exact terminal.hom_ext _ _⟩
  exact isTerminal_pushout_of_epi _

/-- The based set `(Bool, false)`. -/
noncomputable abbrev boolBased : Under (⊤_ Type) := Under.mk (TypeCat.ofHom fun _ => false)

/-- The wedge `(Bool, false) ∨ (Bool, false)` in `Type`. -/
noncomputable abbrev boolWedge : Type := pushout boolBased.hom boolBased.hom

/-- The wedge-to-product map of `(Bool, false)` with itself. -/
noncomputable abbrev boolWedgeMap : boolWedge ⟶ boolBased.right ⨯ boolBased.right :=
  BasedObject.wedgeToProd boolBased boolBased

/-- The function `Bool × Bool → Bool` detecting the pair `(true, true)`. -/
noncomputable def bothTrue : boolBased.right ⨯ boolBased.right ⟶ Bool :=
  TypeCat.ofHom fun p => (prod.fst : boolBased.right ⨯ boolBased.right ⟶ boolBased.right) p &&
    (prod.snd : boolBased.right ⨯ boolBased.right ⟶ boolBased.right) p

/-- `bothTrue` after a pairing map. -/
theorem lift_comp_bothTrue {Z : Type} (f g : Z ⟶ boolBased.right) :
    prod.lift f g ≫ bothTrue = TypeCat.ofHom fun z => f z && g z := by
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  have h1 : (prod.fst : boolBased.right ⨯ boolBased.right ⟶ boolBased.right)
      (prod.lift f g z) = f z := by
    rw [← types_comp_apply (prod.lift f g) prod.fst, prod.lift_fst]
  have h2 : (prod.snd : boolBased.right ⨯ boolBased.right ⟶ boolBased.right)
      (prod.lift f g z) = g z := by
    rw [← types_comp_apply (prod.lift f g) prod.snd, prod.lift_snd]
  exact congrArg₂ (· && ·) h1 h2

/-- The map `(Bool, false) ∧ (Bool, false) → Bool` sending the class of `(true, true)` to
`true` and everything else to `false`. -/
noncomputable def smashBoolDetect : pushout (terminal.from boolWedge) boolWedgeMap ⟶ Bool :=
  pushout.desc (TypeCat.ofHom fun _ => false) bothTrue (by
    apply pushout.hom_ext
    · rw [boolWedgeMap, BasedObject.wedgeToProd, pushout.inl_desc_assoc, lift_comp_bothTrue]
      exact ConcreteCategory.hom_ext _ _ fun x => by simp
    · rw [boolWedgeMap, BasedObject.wedgeToProd, pushout.inr_desc_assoc, lift_comp_bothTrue]
      exact ConcreteCategory.hom_ext _ _ fun x => by simp)

/-- In `Type`, the smash product `(Bool, false) ∧ (Bool, false)` has two distinct points: the
base point and the class of `(true, true)`.
Catalogue: ht-con-smash-product-of-based-objects-in-a-cartesian-closed-categor. -/
theorem smash_bool_nontrivial :
    ∃ a b : (BasedObject.smash boolBased boolBased).right, a ≠ b := by
  let t : ⊤_ Type := Types.terminalIso.inv PUnit.unit
  let p : boolBased.right ⨯ boolBased.right :=
    prod.lift (𝟙 boolBased.right) (𝟙 boolBased.right) true
  have ha : smashBoolDetect (pushout.inl (terminal.from boolWedge) boolWedgeMap t) = false := by
    rw [← types_comp_apply (pushout.inl (terminal.from boolWedge) boolWedgeMap) smashBoolDetect,
      smashBoolDetect, pushout.inl_desc]
    rfl
  have hb : smashBoolDetect (pushout.inr (terminal.from boolWedge) boolWedgeMap p) = true := by
    rw [← types_comp_apply (pushout.inr (terminal.from boolWedge) boolWedgeMap) smashBoolDetect,
      smashBoolDetect, pushout.inr_desc,
      ← types_comp_apply (prod.lift (𝟙 boolBased.right) (𝟙 boolBased.right)) bothTrue,
      lift_comp_bothTrue]
    rfl
  refine ⟨pushout.inl (terminal.from boolWedge) boolWedgeMap t,
    pushout.inr (terminal.from boolWedge) boolWedgeMap p, fun h => ?_⟩
  have := congrArg smashBoolDetect h
  rw [ha, hb] at this
  exact Bool.false_ne_true this

section FunctionObject

variable [HasTerminal V] [CartesianMonoidalCategory V] [MonoidalClosed V] [HasPullbacks V]

/-- The internal hom `V(X, ∗)` into the terminal object is terminal. -/
noncomputable def ihomTerminalIsTerminal (X : V) : IsTerminal ((ihom X).obj (⊤_ V)) :=
  IsTerminal.ofUniqueHom (fun _ => MonoidalClosed.curry (terminal.from _))
    (fun _ _ => MonoidalClosed.uncurry_injective (terminal.hom_ext _ _))

/-- The based function object `F(∗, Y)` out of the one-point based object is terminal: there is
exactly one based map `∗ → Y`.
Catalogue: ht-con-based-mapping-object. -/
theorem isTerminal_basedMap_point_left (Y : Under (⊤_ V)) :
    Nonempty (IsTerminal (BasedObject.basedMap (point V) Y).right) := by
  have key : ∀ {Z : V} (f g : Z ⟶ pullback ((MonoidalClosed.pre (point V).hom).app Y.right)
      ((ihom (⊤_ V)).map Y.hom)), f = g := by
    intro Z f g
    have hs : f ≫ pullback.snd _ _ = g ≫ pullback.snd _ _ :=
      (ihomTerminalIsTerminal _).hom_ext _ _
    have hpre : (MonoidalClosed.pre (point V).hom).app Y.right = 𝟙 _ :=
      congrArg (fun t => NatTrans.app t Y.right) (MonoidalClosed.pre_id (⊤_ V))
    have hc : pullback.fst ((MonoidalClosed.pre (point V).hom).app Y.right)
        ((ihom (⊤_ V)).map Y.hom) = pullback.snd ((MonoidalClosed.pre (point V).hom).app Y.right)
        ((ihom (⊤_ V)).map Y.hom) ≫ (ihom (⊤_ V)).map Y.hom :=
      (Category.comp_id _).symm.trans
        ((congrArg (pullback.fst ((MonoidalClosed.pre (point V).hom).app Y.right)
          ((ihom (⊤_ V)).map Y.hom) ≫ ·) hpre.symm).trans pullback.condition)
    apply pullback.hom_ext
    · rw [hc, reassoc_of% hs]
    · exact hs
  exact ⟨IsTerminal.ofUniqueHom
    (fun Z => terminal.from Z ≫ (BasedObject.basedMap (point V) Y).hom) fun _ _ => key _ _⟩

/-- The based function object `F(X, ∗)` into the one-point based object is terminal: there is
exactly one based map `X → ∗`.
Catalogue: ht-con-based-mapping-object. -/
theorem isTerminal_basedMap_point_right (X : Under (⊤_ V)) :
    Nonempty (IsTerminal (BasedObject.basedMap X (point V)).right) :=
  ⟨IsTerminal.ofUniqueHom (fun Z => terminal.from Z ≫ (BasedObject.basedMap X (point V)).hom)
    fun _ _ => pullback.hom_ext ((ihomTerminalIsTerminal _).hom_ext _ _)
      ((ihomTerminalIsTerminal _).hom_ext _ _)⟩

/-- The point `∗ → F(X, X)` given by the identity map of `X`. -/
noncomputable def basedMapIdPoint (X : Under (⊤_ V)) : ⊤_ V ⟶ (BasedObject.basedMap X X).right :=
  pullback.lift (MonoidalClosed.curry (CartesianMonoidalCategory.fst X.right (⊤_ V)))
    (MonoidalClosed.curry (terminal.from ((⊤_ V) ⊗ (⊤_ V)))) (by
      rw [MonoidalClosed.curry_pre_app, ← MonoidalClosed.curry_natural_right,
        CartesianMonoidalCategory.whiskerRight_fst]
      congr 2
      exact terminal.hom_ext _ _)

/-- If the identity of `X` is not the constant map at the base point, the base point of
`F(X, X)` differs from the point given by the identity. -/
theorem basedMap_hom_ne_idPoint (X : Under (⊤_ V))
    (h : terminal.from X.right ≫ X.hom ≠ 𝟙 X.right) :
    (BasedObject.basedMap X X).hom ≠ basedMapIdPoint X := by
  intro e
  have e1 := congrArg (· ≫ pullback.fst _ _) e
  simp only [BasedObject.basedMap, Under.mk_hom, basedMapIdPoint, pullback.lift_fst] at e1
  have e2 := congrArg (CartesianMonoidalCategory.lift (𝟙 X.right) (terminal.from X.right) ≫ ·)
    (MonoidalClosed.curry_injective e1)
  simp only [CartesianMonoidalCategory.lift_fst] at e2
  exact h (by rw [← e2, ← Category.assoc]; congr 1; exact terminal.hom_ext _ _)

end FunctionObject

/-- In `Type`, the based function object `F((Bool, false), (Bool, false))` has two distinct
points: the base point (the constant map at `false`) and the identity of `Bool`.
Catalogue: ht-con-based-mapping-object. -/
theorem basedMap_bool_nontrivial :
    ∃ a b : (BasedObject.basedMap boolBased boolBased).right, a ≠ b := by
  have hne := basedMap_hom_ne_idPoint boolBased fun e =>
    Bool.false_ne_true (congrArg (fun f => f true) e)
  let t : ⊤_ Type := Types.terminalIso.inv PUnit.unit
  refine ⟨(BasedObject.basedMap boolBased boolBased).hom t, basedMapIdPoint boolBased t,
    fun e => hne (ConcreteCategory.hom_ext _ _ fun x => ?_)⟩
  have hx : x = t := Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  rw [hx]
  exact e

end CategoryTheory.BasedObject.Sanity
