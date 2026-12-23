/-
Tests for group actions on categories.
-/
import Canon.Lemmas.CategoryTheory.ActionCentral
import Canon.Lemmas.TensorCat.CategoryActionLink
import Canon.Lemmas.TensorCat.CategoryGroupAction
import Canon.TensorCat.CategoryGroupAction
import Canon.TensorCat.CategoryGroupAction.Examples
import Canon.TensorCat.GroupAction
import Canon.TensorCat.GroupAction.Examples
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for `TensorCat.CategoryGroupAction`

* The relation with actions on monoidal categories: `TensorCat.GroupAction` has an underlying
  action on the category, and an action on a monoidal category whose functors and composition
  isomorphisms are monoidal is such an underlying action.
* The relation with `CategoryTheory.CategoryAction`, a monoidal functor to the monoidal
  groupoid of autoequivalences: it gives an action with the same functors and composition
  isomorphisms, and every action arises in this way.
* General properties: exactly one isomorphism from the functor of the unit element to the
  identity functor is compatible with `γ 1 1`, and it satisfies the two unit laws; inverse
  elements act by quasi-inverse functors; the functors of an action form a monoidal functor
  from the discrete monoidal category of the opposite group to endofunctors (a shift in the
  sense of Mathlib), and every such shift is an action; the two passages are inverse on
  actions.
* The trivial action; the action on a discrete category given by an action of the group on a
  type; an action by identity functors with a composition isomorphism that is not an identity.
* On a discrete category the objects carry a left action of the group; constant functors and
  right translations are not actions.
-/

namespace TensorCat.CategoryGroupActionSanity

open CategoryTheory

universe w v u

section Monoidal

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The underlying action has the same functors. -/
theorem toCategoryGroupAction_F (T : GroupAction G C) (g : G) : T.toCategoryGroupAction.F g = T.F g :=
  rfl

/-- The underlying action has the same composition isomorphisms. -/
theorem toCategoryGroupAction_γ (T : GroupAction G C) (g h : G) : T.toCategoryGroupAction.γ g h = T.γ g h :=
  rfl

/-- An action on a monoidal category in which every functor has a monoidal structure for which
the composition isomorphisms are monoidal underlies an action on the monoidal category. -/
theorem exists_groupAction (T : CategoryGroupAction G C) (m : ∀ g, (T.F g).Monoidal)
    (hγ : ∀ g h, NatTrans.IsMonoidal (T.γ g h).hom) :
    ∃ S : GroupAction G C, S.toCategoryGroupAction = T ∧ ∀ g, HEq (S.monoidal g) (m g) :=
  ⟨{ F := T.F
     monoidal := m
     isEquivalence := T.isEquivalence
     γ := T.γ
     γ_monoidal := hγ
     assoc := T.assoc }, rfl, fun _ => HEq.rfl⟩

end Monoidal

section MonoidalFunctor

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C]

/-- A monoidal functor from the discrete monoidal category of `G` to the monoidal groupoid of
autoequivalences of `C` (`CategoryTheory.CategoryAction`) is an action: the element `g` acts
by the functor assigned to `g`. -/
theorem ofCategoryAction_F (T : CategoryAction G C) (g : G) :
    (CategoryGroupAction.ofCategoryAction T).F g = T.act g :=
  rfl

/-- The composition isomorphisms of the action given by a monoidal functor to the
autoequivalences are those of its monoidal structure. -/
theorem ofCategoryAction_γ (T : CategoryAction G C) (g h : G) :
    (CategoryGroupAction.ofCategoryAction T).γ g h = T.mulIso g h :=
  rfl

/-- Every action is given by such a monoidal functor: the one formed by its functors, its
composition isomorphisms and the inverse of its unit isomorphism. -/
theorem ofCategoryAction_surjective :
    Function.Surjective (CategoryGroupAction.ofCategoryAction (G := G) (C := C)) :=
  fun S => ⟨S.toCategoryAction, S.ofCategoryAction_toCategoryAction⟩

/-- The monoidal functor formed by an action assigns to `g` the functor by which `g` acts. -/
theorem toCategoryAction_act (S : CategoryGroupAction G C) (g : G) :
    S.toCategoryAction.act g = S.F g :=
  rfl

end MonoidalFunctor

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C]

/-- There is exactly one isomorphism from the functor of the unit element to the identity
functor that this functor sends to `γ 1 1`: the unit constraint of the action. -/
theorem existsUnique_unitIso (T : CategoryGroupAction G C) :
    ∃! e : T.F 1 ≅ 𝟭 C, ∀ X : C, (T.F 1).map (e.hom.app X) =
      (T.γ 1 1).hom.app X ≫ eqToHom (congrArg (fun m => (T.F m).obj X) (one_mul 1)) := by
  refine ⟨T.unitIso, fun X => ?_, fun e he => ?_⟩
  · rw [T.map_unitIso_hom_app, NatTrans.comp_app, T.congrIso_hom_app]
  · ext X
    apply (T.F 1).map_injective
    rw [he, T.map_unitIso_hom_app, NatTrans.comp_app, T.congrIso_hom_app]

/-- Left unit law: applying the functor of the unit to `γ 1 g` gives `γ 1 1` at the translate
by `g`. -/
theorem γ_one_left (T : CategoryGroupAction G C) (g : G) (X : C) :
    (T.F 1).map ((T.γ 1 g).hom.app X ≫
        eqToHom (congrArg (fun m => (T.F m).obj X) (one_mul g))) =
      (T.γ 1 1).hom.app ((T.F g).obj X) ≫
        eqToHom (congrArg (fun m => (T.F m).obj ((T.F g).obj X)) (one_mul 1)) := by
  rw [← T.unitIso_hom_app_F, T.map_unitIso_hom_app, NatTrans.comp_app, T.congrIso_hom_app]

/-- Right unit law: `γ g 1` at the translate by the unit is the translate by `g` of
`γ 1 1`. -/
theorem γ_one_right (T : CategoryGroupAction G C) (g : G) (X : C) :
    (T.γ g 1).hom.app ((T.F 1).obj X) ≫
        eqToHom (congrArg (fun m => (T.F m).obj ((T.F 1).obj X)) (mul_one g)) =
      (T.F g).map ((T.γ 1 1).hom.app X ≫
        eqToHom (congrArg (fun m => (T.F m).obj X) (one_mul 1))) := by
  rw [T.γ_app_one, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    T.unitIso_hom_app_F]

/-- The inverse of a group element acts by a quasi-inverse functor. -/
theorem nonempty_inv_comp_iso (T : CategoryGroupAction G C) (g : G) :
    Nonempty (T.F g⁻¹ ⋙ T.F g ≅ 𝟭 C) :=
  ⟨T.invCompIso g⟩

/-- The inverse of a group element acts by a quasi-inverse functor, on the other side. -/
theorem nonempty_comp_inv_iso (T : CategoryGroupAction G C) (g : G) :
    Nonempty (T.F g ⋙ T.F g⁻¹ ≅ 𝟭 C) :=
  ⟨T.compInvIso g⟩

attribute [local instance] endofunctorMonoidalCategory in
open MulOpposite Functor.LaxMonoidal in
/-- The functors of an action form a monoidal functor, in the sense of Mathlib, from the
discrete monoidal category of the additive monoid of the opposite group of `G` to the monoidal
category of endofunctors of `C` (tensor product: `F ⊗ F' = F ⋙ F'`), that is a shift of `C` in
the sense of Mathlib: the tensorator at `h, g` is `T.γ g h`, and the unit isomorphism is the
inverse of the isomorphism from `T.F 1` to the identity functor. -/
theorem exists_monoidal_discrete_functor (T : CategoryGroupAction G C) :
    ∃ m : (Discrete.functor fun n : Additive Gᵐᵒᵖ => T.F n.toMul.unop).Monoidal,
      (∀ g h : G, @μ _ _ _ _ _ _ _ m.toLaxMonoidal ⟨Additive.ofMul (op h)⟩
        ⟨Additive.ofMul (op g)⟩ = (T.γ g h).hom) ∧
      @ε _ _ _ _ _ _ _ m.toLaxMonoidal = T.unitIso.inv :=
  ⟨(inferInstance : (Discrete.functor T.shiftMkCore.F).Monoidal), fun _ _ => rfl, rfl⟩

end General

section Shift

variable (G : Type w) [Group G] (C : Type u) [Category.{v} C]

open MulOpposite

/-- Changing the name of the sum in `shiftFunctorAdd'` changes it by `eqToHom`. -/
theorem shiftFunctorAdd'_inv_app_congr {A : Type w} [AddMonoid A] [HasShift C A] (a b c c' : A)
    (h : a + b = c) (h' : c = c') (X : C) :
    (shiftFunctorAdd' C a b c' (h.trans h')).inv.app X =
      (shiftFunctorAdd' C a b c h).inv.app X ≫
        eqToHom (congrArg (fun n => (shiftFunctor C n).obj X) h') := by
  subst h'
  simp

/-- A shift of `C` by the additive group of the opposite group of `G`, in the sense of Mathlib
(a monoidal functor from the discrete monoidal category of this group to the endofunctors of
`C`), is an action of `G` on `C`: the element `g` acts by the shift functor of `g`, and the
composition isomorphisms are those of the shift. -/
noncomputable def ofShift [HasShift C (Additive Gᵐᵒᵖ)] : CategoryGroupAction G C where
  F g := shiftFunctor C (Additive.ofMul (op g))
  isEquivalence _ := inferInstance
  γ g h := (shiftFunctorAdd' C (Additive.ofMul (op h)) (Additive.ofMul (op g))
    (Additive.ofMul (op (g * h))) rfl).symm
  assoc g h k X := by
    have h1 := shiftFunctorAdd'_assoc_inv_app (C := C) (Additive.ofMul (op k)) (Additive.ofMul (op h))
      (Additive.ofMul (op g)) (Additive.ofMul (op (h * k))) (Additive.ofMul (op (g * h)))
      (Additive.ofMul (op (g * (h * k)))) rfl rfl rfl X
    have h2 := shiftFunctorAdd'_inv_app_congr C (Additive.ofMul (op k))
      (Additive.ofMul (op (g * h))) (Additive.ofMul (op (g * (h * k))))
      (Additive.ofMul (op (g * h * k))) (congrArg (fun m => Additive.ofMul (op m))
        (mul_assoc g h k)) (congrArg (fun m => Additive.ofMul (op m)) (mul_assoc g h k).symm) X
    simp only [Iso.symm_hom]
    rw [reassoc_of% h1, h2]

/-- Every action is the action of a shift: the one given by its functors, its composition
isomorphisms and its unit isomorphism. -/
theorem ofShift_hasShiftMk (T : CategoryGroupAction G C) :
    @ofShift G _ C _ (hasShiftMk C (Additive Gᵐᵒᵖ) T.shiftMkCore) = T := by
  have hγ : ∀ g h : G,
      (@ofShift G _ C _ (hasShiftMk C (Additive Gᵐᵒᵖ) T.shiftMkCore)).γ g h = T.γ g h := by
    intro g h
    let _ := hasShiftMk C (Additive Gᵐᵒᵖ) T.shiftMkCore
    have h1 := shiftFunctorAdd'_eq_shiftFunctorAdd C (Additive.ofMul (op h))
      (Additive.ofMul (op g))
    have h2 := T.shiftMkCore.shiftFunctorAdd_eq (Additive.ofMul (op h)) (Additive.ofMul (op g))
    exact congrArg Iso.symm (h1.trans h2)
  obtain ⟨F, e, γ, a⟩ := T
  simp only [ofShift] at hγ ⊢
  congr
  funext g h
  exact hγ g h

end Shift

section Trivial

variable (G : Type w) [Group G] (C : Type u) [Category.{v} C]

/-- In the trivial action every element acts by the identity functor. -/
theorem trivial_F (g : G) : (CategoryGroupAction.trivial G C).F g = 𝟭 C :=
  rfl

/-- In the trivial action the composition isomorphisms are identities. -/
theorem trivial_γ_hom_app (g h : G) (X : C) : ((CategoryGroupAction.trivial G C).γ g h).hom.app X = 𝟙 X :=
  rfl

/-- The trivial action underlies the trivial action on a monoidal category. -/
theorem toCategoryGroupAction_trivial [MonoidalCategory C] :
    (GroupAction.trivial G C).toCategoryGroupAction = CategoryGroupAction.trivial G C :=
  rfl

end Trivial

section Twist

/-- The transposition of `Bool` commutes with every permutation of `Bool`. -/
theorem swap_mul_comm (g : Equiv.Perm Bool) :
    Equiv.swap true false * g = g * Equiv.swap true false := by
  revert g
  decide

/-- A value in a category that is not thin. The group with two elements acts on the sets with
an action of this group by identity functors, the composition isomorphism of the transposition
with itself being the action of the transposition: on the set `Bool` it exchanges the two
elements. -/
theorem toCategoryGroupAction_twist_γ_hom_apply :
    (((GroupAction.twist (ActionCentral.iso (Type) (Equiv.swap true false) swap_mul_comm)
      inferInstance).toCategoryGroupAction.γ (Equiv.swap true false)
        (Equiv.swap true false)).hom.app (Action.ofMulAction (Equiv.Perm Bool) Bool)).hom true =
      false := by
  have hne : Equiv.swap true false ≠ (1 : Equiv.Perm Bool) := by decide
  simp only [GroupAction.toCategoryGroupAction, GroupAction.twist, GroupAction.ofCocycle, hne, or_self, if_false,
    Iso.trans_hom, NatTrans.comp_app, Functor.leftUnitor_hom_app]
  rfl

end Twist

section Discrete

variable {G : Type w} [Group G] {X : Type u}

/-- The action given by an action on a type moves the object `x` to `g • x`. -/
theorem ofMulAction_obj [MulAction G X] (g : G) (x : X) :
    ((CategoryGroupAction.ofMulAction G X).F g).obj (Discrete.mk x) = Discrete.mk (g • x) :=
  rfl

/-- The action of a group on its own discrete category by left translations moves the object
`h` to `g * h`. -/
theorem ofMulAction_self_obj (g h : G) :
    ((CategoryGroupAction.ofMulAction G G).F g).obj (Discrete.mk h) = Discrete.mk (g * h) :=
  rfl

/-- On a discrete category, acting by `h` and then by `g` is acting by `g * h`: the objects
carry a left action of the group. -/
theorem discrete_obj_mul (T : CategoryGroupAction G (Discrete X)) (g h : G) (x : Discrete X) :
    (T.F g).obj ((T.F h).obj x) = (T.F (g * h)).obj x :=
  Discrete.ext (Discrete.eq_of_hom ((T.γ g h).hom.app x))

/-- On a discrete category the unit element fixes every object. -/
theorem discrete_obj_one (T : CategoryGroupAction G (Discrete X)) (x : Discrete X) :
    (T.F 1).obj x = x :=
  Discrete.ext (Discrete.eq_of_hom (T.unitIso.hom.app x))

/-- Every action on the discrete category of a type `X` is given on objects by exactly one
homomorphism from the group to the permutations of `X`. -/
theorem discrete_existsUnique_hom (T : CategoryGroupAction G (Discrete X)) :
    ∃! φ : G →* Equiv.Perm X, ∀ (g : G) (x : X),
      (T.F g).obj (Discrete.mk x) = Discrete.mk (φ g x) := by
  have hinv : ∀ (g : G) (x : X), ((T.F g⁻¹).obj ((T.F g).obj (Discrete.mk x))).as = x := by
    intro g x
    rw [discrete_obj_mul, inv_mul_cancel, discrete_obj_one]
  have hinv' : ∀ (g : G) (x : X), ((T.F g).obj ((T.F g⁻¹).obj (Discrete.mk x))).as = x := by
    intro g x
    rw [discrete_obj_mul, mul_inv_cancel, discrete_obj_one]
  let e : G → Equiv.Perm X := fun g =>
    { toFun := fun x => ((T.F g).obj (Discrete.mk x)).as
      invFun := fun x => ((T.F g⁻¹).obj (Discrete.mk x)).as
      left_inv := fun x => hinv g x
      right_inv := fun x => hinv' g x }
  refine ⟨⟨⟨e, ?_⟩, ?_⟩, fun g x => rfl, ?_⟩
  · ext x
    exact congrArg Discrete.as (discrete_obj_one T (Discrete.mk x))
  · intro g h
    ext x
    exact (congrArg Discrete.as (discrete_obj_mul T g h (Discrete.mk x))).symm
  · intro φ hφ
    ext g x
    exact (congrArg Discrete.as (hφ g x)).symm

/-- A family of constant functors is not an action. -/
theorem not_exists_const [Nontrivial X] :
    ¬ ∃ (T : CategoryGroupAction G (Discrete X)) (x₀ : Discrete X), ∀ (g : G) (x : Discrete X),
      (T.F g).obj x = x₀ := by
  rintro ⟨T, x₀, hT⟩
  obtain ⟨x, hx⟩ := exists_ne x₀.as
  have h := discrete_obj_one T (Discrete.mk x)
  rw [hT] at h
  exact hx (congrArg Discrete.as h).symm

/-- Right translations are not an action of the symmetric group on three letters on its
discrete category: the order of composition matters. -/
theorem not_exists_right_translation :
    ¬ ∃ T : CategoryGroupAction (Equiv.Perm (Fin 3)) (Discrete (Equiv.Perm (Fin 3))),
      ∀ g m : Equiv.Perm (Fin 3), (T.F g).obj (Discrete.mk m) = Discrete.mk (m * g) := by
  rintro ⟨T, hT⟩
  have h := discrete_obj_mul T (Equiv.swap 0 1) (Equiv.swap 1 2) (Discrete.mk 1)
  rw [hT (Equiv.swap 1 2), hT, hT] at h
  have h' := congrArg Discrete.as h
  revert h'
  decide

end Discrete

end TensorCat.CategoryGroupActionSanity
