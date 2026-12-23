/-
Tests for group actions on monoidal categories.
-/
import Canon.TensorCat.GroupAction
import Canon.TensorCat.GroupAction.Examples
import Canon.Lemmas.CategoryTheory.ActionCentral
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Canon.Lemmas.TensorCat.ActionByEquivalences
import Canon.Lemmas.TensorCat.GroupAction
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Tests for `TensorCat.GroupAction`

* General properties: the unit element acts by a functor monoidally isomorphic to the
  identity, inverse elements act by quasi-inverse functors, unit objects and tensor products of
  objects are preserved, the composition isomorphisms are determined on the unit object and on
  tensor products, and they satisfy the two unit laws;
  the functors of an action form a monoidal functor from the discrete monoidal category of the
  opposite group to endofunctors (a shift in the sense of Mathlib).
* Elements act by autoequivalences, not by isomorphisms of categories: the functors of an action may
  be replaced by isomorphic ones, and a group acts by functors that are not injective on objects.
* The trivial action; actions by identity functors given by cocycles, with a value in a
  category that is not thin.
* Actions on the discrete monoidal category of a monoid `M`: they correspond to homomorphisms
  from the group to the automorphism group of `M`; the conjugation action of a group on its
  own discrete monoidal category.
* Families of functors that are not actions.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace GroupAction

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The unit element acts by a functor that is isomorphic, as a monoidal functor, to the
identity. -/
theorem exists_monoidal_unit_iso (T : GroupAction G C) :
    ∃ e : T.F 1 ≅ 𝟭 C, NatTrans.IsMonoidal e.hom :=
  ⟨T.unitIso, inferInstance⟩

/-- The isomorphism from the functor of the unit element to the identity functor that is
determined by `γ 1 1` is an isomorphism of monoidal functors. -/
theorem isMonoidal_of_map_eq_γ_one_one (T : GroupAction G C) (e : T.F 1 ≅ 𝟭 C)
    (he : ∀ X : C, (T.F 1).map (e.hom.app X) =
      (T.γ 1 1).hom.app X ≫ eqToHom (congrArg (fun m => (T.F m).obj X) (one_mul 1))) :
    NatTrans.IsMonoidal e.hom := by
  have h : e = T.unitIso := by
    ext X
    apply (T.F 1).map_injective
    rw [he, T.map_unitIso_hom_app, NatTrans.comp_app, T.congrIso_hom_app]
  rw [h]
  infer_instance

/-- The inverse of a group element acts by a quasi-inverse functor. -/
theorem nonempty_inv_comp_iso (T : GroupAction G C) (g : G) :
    Nonempty (T.F g⁻¹ ⋙ T.F g ≅ 𝟭 C) :=
  ⟨T.invCompIso g⟩

/-- The inverse of a group element acts by a quasi-inverse functor, on the other side. -/
theorem nonempty_comp_inv_iso (T : GroupAction G C) (g : G) :
    Nonempty (T.F g ⋙ T.F g⁻¹ ≅ 𝟭 C) :=
  ⟨T.compInvIso g⟩

/-- Every element sends the unit object to a unit object, up to isomorphism. -/
theorem nonempty_obj_unit_iso (T : GroupAction G C) (g : G) :
    Nonempty ((T.F g).obj (𝟙_ C) ≅ 𝟙_ C) :=
  ⟨(Functor.Monoidal.εIso (T.F g)).symm⟩

/-- Every element preserves tensor products of objects, up to isomorphism. -/
theorem nonempty_obj_tensor_iso (T : GroupAction G C) (g : G) (X Y : C) :
    Nonempty ((T.F g).obj (X ⊗ Y) ≅ (T.F g).obj X ⊗ (T.F g).obj Y) :=
  ⟨(Functor.Monoidal.μIso (T.F g) X Y).symm⟩

/-- On the unit object, the composition isomorphism is the one given by the unit isomorphisms
of the three monoidal functors. -/
theorem γ_unit (T : GroupAction G C) (g h : G) :
    ε (T.F g) ≫ (T.F g).map (ε (T.F h)) ≫ (T.γ g h).hom.app (𝟙_ C) = ε (T.F (g * h)) := by
  have h1 := NatTrans.IsMonoidal.unit (τ := (T.γ g h).hom)
  simpa using h1

/-- On a tensor product, the composition isomorphism is the tensor product of its values on
the factors, up to the tensorators of the three monoidal functors. -/
theorem γ_tensor (T : GroupAction G C) (g h : G) (X Y : C) :
    μ (T.F g) _ _ ≫ (T.F g).map (μ (T.F h) X Y) ≫ (T.γ g h).hom.app (X ⊗ Y) =
      ((T.γ g h).hom.app X ⊗ₘ (T.γ g h).hom.app Y) ≫ μ (T.F (g * h)) X Y := by
  have h1 := NatTrans.IsMonoidal.tensor (τ := (T.γ g h).hom) X Y
  simpa using h1

/-- Left unit law: applying the functor of the unit to `γ 1 g` gives `γ 1 1` at the translate
by `g`. -/
theorem γ_one_left (T : GroupAction G C) (g : G) (X : C) :
    (T.F 1).map ((T.γ 1 g).hom.app X ≫
        eqToHom (congrArg (fun m => (T.F m).obj X) (one_mul g))) =
      (T.γ 1 1).hom.app ((T.F g).obj X) ≫
        eqToHom (congrArg (fun m => (T.F m).obj ((T.F g).obj X)) (one_mul 1)) := by
  rw [← T.unitIso_hom_app_F, T.map_unitIso_hom_app, NatTrans.comp_app, T.congrIso_hom_app]

/-- Right unit law: `γ g 1` at the translate by the unit is the translate by `g` of
`γ 1 1`. -/
theorem γ_one_right (T : GroupAction G C) (g : G) (X : C) :
    (T.γ g 1).hom.app ((T.F 1).obj X) ≫
        eqToHom (congrArg (fun m => (T.F m).obj ((T.F 1).obj X)) (mul_one g)) =
      (T.F g).map ((T.γ 1 1).hom.app X ≫
        eqToHom (congrArg (fun m => (T.F m).obj X) (one_mul 1))) := by
  rw [T.γ_app_one, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    T.unitIso_hom_app_F]

attribute [local instance] endofunctorMonoidalCategory in
open MulOpposite in
/-- The functors of an action form a monoidal functor, in the sense of Mathlib, from the
discrete monoidal category of the additive monoid of the opposite group of `G` to the monoidal
category of endofunctors of `C` (tensor product: `F ⊗ F' = F ⋙ F'`), that is a shift of `C` in
the sense of Mathlib: the tensorator at `h, g` is `T.γ g h`, and the unit isomorphism is the
inverse of the isomorphism from `T.F 1` to the identity functor. -/
theorem exists_monoidal_discrete_functor (T : GroupAction G C) :
    ∃ m : (Discrete.functor fun n : Additive Gᵐᵒᵖ => T.F n.toMul.unop).Monoidal,
      (∀ g h : G, @μ _ _ _ _ _ _ _ m.toLaxMonoidal ⟨Additive.ofMul (op h)⟩
        ⟨Additive.ofMul (op g)⟩ = (T.γ g h).hom) ∧
      @ε _ _ _ _ _ _ _ m.toLaxMonoidal = T.unitIso.inv :=
  ⟨(inferInstance : (Discrete.functor T.shiftMkCore.F).Monoidal), fun _ _ => rfl, rfl⟩

/-- Functors isomorphic to those of an action are the functors of another action. -/
theorem exists_F_eq (T : GroupAction G C) (F : G → C ⥤ C) (i : ∀ g, T.F g ≅ F g) :
    ∃ T' : GroupAction G C, T'.F = F :=
  Supplements.exists_groupAction_F_eq T F i

variable (G) in
/-- Every group acts on the free monoidal category without generators by functors that are isomorphic
to the identity functor and not injective on objects, the unit element included. -/
theorem exists_not_injective :
    ∃ T : GroupAction G (FreeMonoidalCategory PEmpty.{1}), ∀ g,
      Nonempty (𝟭 _ ≅ T.F g) ∧ ¬ Function.Injective (T.F g).obj :=
  Supplements.exists_groupAction_not_injective G

end General

section Trivial

variable (G : Type w) [Group G] (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- In the trivial action every element acts by the identity functor. -/
theorem trivial_F (g : G) : (trivial G C).F g = 𝟭 C :=
  rfl

/-- In the trivial action the composition isomorphisms are identities. -/
theorem trivial_γ_hom_app (g h : G) (X : C) : ((trivial G C).γ g h).hom.app X = 𝟙 X :=
  rfl

/-- In the trivial action the tensorators are identities. -/
theorem trivial_μ (g : G) (X Y : C) : μ ((trivial G C).F g) X Y = 𝟙 (X ⊗ Y) :=
  rfl

end Trivial

section Cocycle

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- In the action given by a cocycle every element acts by the identity functor. -/
theorem ofCocycle_F (c : G → G → (𝟭 C ≅ 𝟭 C)) (hc : ∀ g h, NatTrans.IsMonoidal (c g h).hom)
    (h : ∀ g h k, c g h ≪≫ c (g * h) k = c h k ≪≫ c g (h * k)) (g : G) :
    (ofCocycle c hc h).F g = 𝟭 C :=
  rfl

/-- In the action given by a cocycle the composition isomorphisms are the values of the
cocycle. -/
theorem ofCocycle_γ_hom_app (c : G → G → (𝟭 C ≅ 𝟭 C))
    (hc : ∀ g h, NatTrans.IsMonoidal (c g h).hom)
    (h : ∀ g h k, c g h ≪≫ c (g * h) k = c h k ≪≫ c g (h * k)) (g g' : G) (X : C) :
    ((ofCocycle c hc h).γ g g').hom.app X = (c g g').hom.app X := by
  simp [ofCocycle]

/-- In the twisted action of the group with two elements, the composition isomorphism of the
transposition with itself is the twisting automorphism. -/
theorem twist_γ_swap_swap (z : 𝟭 C ≅ 𝟭 C) (hz : NatTrans.IsMonoidal z.hom) (X : C) :
    ((twist z hz).γ (Equiv.swap true false) (Equiv.swap true false)).hom.app X =
      z.hom.app X := by
  have hne : Equiv.swap true false ≠ (1 : Equiv.Perm Bool) := by decide
  simp [twist, ofCocycle, hne]

/-- In the twisted action the composition isomorphisms of pairs containing the unit element
are identities. -/
theorem twist_γ_one (z : 𝟭 C ≅ 𝟭 C) (hz : NatTrans.IsMonoidal z.hom) (g : Equiv.Perm Bool)
    (X : C) :
    ((twist z hz).γ 1 g).hom.app X = 𝟙 X ∧ ((twist z hz).γ g 1).hom.app X = 𝟙 X := by
  simp [twist, ofCocycle]

/-- A value in a category that is not thin: on sets with an action of the group with two
elements, twisted by the action of the transposition, the composition isomorphism of the
transposition with itself exchanges the two elements of `Bool`. -/
theorem twist_actionCentral_γ_hom_apply
    (hs : ∀ g : Equiv.Perm Bool, Equiv.swap true false * g = g * Equiv.swap true false) :
    (((twist (ActionCentral.iso (Type) (Equiv.swap true false) hs) inferInstance).γ
      (Equiv.swap true false) (Equiv.swap true false)).hom.app
        (Action.ofMulAction (Equiv.Perm Bool) Bool)).hom true = false := by
  rw [twist_γ_swap_swap, ActionCentral.iso_hom_app_hom]
  rfl

end Cocycle

section Discrete

variable {G : Type w} [Group G] {M : Type u} [Monoid M]

/-- The action given by `φ : G →* MulAut M` moves the object `m` to `φ g m`. -/
theorem ofMulAut_obj (φ : G →* MulAut M) (g : G) (m : M) :
    ((ofMulAut φ).F g).obj (Discrete.mk m) = Discrete.mk (φ g m) :=
  rfl

/-- The conjugation action moves the object `h` to `g * h * g⁻¹`. -/
theorem conj_obj {G : Type w} [Group G] (g h : G) :
    ((conj G).F g).obj (Discrete.mk h) = Discrete.mk (g * h * g⁻¹) :=
  rfl

/-- On a discrete monoidal category, acting by `h` and then by `g` is acting by `g * h`:
the objects carry a left action of the group. -/
theorem discrete_obj_mul (T : GroupAction G (Discrete M)) (g h : G) (m : Discrete M) :
    (T.F g).obj ((T.F h).obj m) = (T.F (g * h)).obj m :=
  Discrete.ext (Discrete.eq_of_hom ((T.γ g h).hom.app m))

/-- On a discrete monoidal category the unit element fixes every object. -/
theorem discrete_obj_one (T : GroupAction G (Discrete M)) (m : Discrete M) :
    (T.F 1).obj m = m :=
  Discrete.ext (Discrete.eq_of_hom (T.unitIso.hom.app m))

/-- On a discrete monoidal category every element acts multiplicatively on objects. -/
theorem discrete_obj_tensor (T : GroupAction G (Discrete M)) (g : G) (m n : Discrete M) :
    (T.F g).obj (m ⊗ n) = (T.F g).obj m ⊗ (T.F g).obj n :=
  Discrete.ext (Discrete.eq_of_hom (δ (T.F g) m n))

/-- On a discrete monoidal category every element fixes the unit object. -/
theorem discrete_obj_unit (T : GroupAction G (Discrete M)) (g : G) :
    (T.F g).obj (𝟙_ (Discrete M)) = 𝟙_ (Discrete M) :=
  Discrete.ext (Discrete.eq_of_hom (η (T.F g)))

/-- Every action on the discrete monoidal category of a monoid `M` is given on objects by
exactly one homomorphism from the group to the automorphism group of `M`. -/
theorem discrete_existsUnique_hom (T : GroupAction G (Discrete M)) :
    ∃! φ : G →* MulAut M, ∀ (g : G) (m : M),
      (T.F g).obj (Discrete.mk m) = Discrete.mk (φ g m) := by
  have hinv : ∀ (g : G) (m : M), ((T.F g⁻¹).obj ((T.F g).obj (Discrete.mk m))).as = m := by
    intro g m
    rw [discrete_obj_mul, inv_mul_cancel, discrete_obj_one]
  have hinv' : ∀ (g : G) (m : M), ((T.F g).obj ((T.F g⁻¹).obj (Discrete.mk m))).as = m := by
    intro g m
    rw [discrete_obj_mul, mul_inv_cancel, discrete_obj_one]
  let e : G → MulAut M := fun g =>
    { toFun := fun m => ((T.F g).obj (Discrete.mk m)).as
      invFun := fun m => ((T.F g⁻¹).obj (Discrete.mk m)).as
      left_inv := fun m => hinv g m
      right_inv := fun m => hinv' g m
      map_mul' := fun m n => congrArg Discrete.as
        (discrete_obj_tensor T g (Discrete.mk m) (Discrete.mk n)) }
  refine ⟨⟨⟨e, ?_⟩, ?_⟩, fun g m => rfl, ?_⟩
  · ext m
    exact congrArg Discrete.as (discrete_obj_one T (Discrete.mk m))
  · intro g h
    ext m
    exact (congrArg Discrete.as (discrete_obj_mul T g h (Discrete.mk m))).symm
  · intro φ hφ
    ext g m
    exact (congrArg Discrete.as (hφ g m)).symm

/-- A family of constant functors is not an action. -/
theorem not_exists_const [Nontrivial M] :
    ¬ ∃ T : GroupAction G (Discrete M), ∀ (g : G) (m : Discrete M),
      (T.F g).obj m = 𝟙_ (Discrete M) := by
  rintro ⟨T, hT⟩
  obtain ⟨m, hm⟩ := exists_ne (1 : M)
  have h := discrete_obj_one T (Discrete.mk m)
  rw [hT] at h
  exact hm (congrArg Discrete.as h).symm

/-- Conjugation by the inverse is not an action of the symmetric group on three letters on
its discrete monoidal category: the order of composition matters. -/
theorem not_exists_conj_inv :
    ¬ ∃ T : GroupAction (Equiv.Perm (Fin 3)) (Discrete (Equiv.Perm (Fin 3))),
      ∀ g m : Equiv.Perm (Fin 3), (T.F g).obj (Discrete.mk m) = Discrete.mk (g⁻¹ * m * g) := by
  rintro ⟨T, hT⟩
  have h := discrete_obj_mul T (Equiv.swap 0 1) (Equiv.swap 1 2) (Discrete.mk (Equiv.swap 0 1))
  rw [hT (Equiv.swap 1 2), hT, hT] at h
  have h' := congrArg Discrete.as h
  revert h'
  decide

end Discrete

end GroupAction

end TensorCat
