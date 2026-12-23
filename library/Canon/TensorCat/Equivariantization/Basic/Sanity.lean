/-
Tests for equivariant objects.
-/
import Canon.TensorCat.Equivariantization.Basic
import Canon.TensorCat.GroupAction.Examples
import Canon.Lemmas.TensorCat.GroupAction
import Canon.Lemmas.CategoryTheory.ActionCentral
import Canon.Lemmas.TensorCat.Equivariantization
import Canon.Lemmas.TensorCat.EquivariantTrivial
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Tests for `TensorCat.Equivariant`

* General properties: the structure isomorphism at the unit element is the unit isomorphism of
  the action, the one at an inverse element is determined by the one at the element, and a
  morphism of equivariant objects that is an isomorphism of underlying objects is an
  isomorphism.
* The trivial action: the structure isomorphisms form a representation of the group, and
  equivariant objects are equivalent to objects with an action of the group; a map that is
  not a morphism of equivariant objects; the endomorphisms of a group with its action on itself
  from the left are the multiplications from the right.
* Discrete monoidal categories: equivariant objects are fixed objects; for the conjugation
  action of a group they are the elements of the centre.
* The action of the group with two elements twisted by an automorphism `z` of the identity
  functor: equivariant structures are square roots of `z`, and need not exist.
* The additive and the linear structure: the forgetful functor preserves sums, zero, negatives
  and scalar multiples, and these structures are the only ones for which it does; for the
  trivial action they correspond to those of the objects with an action of the group, and
  make the equivariantization of the finite dimensional vector spaces a fusion category; on
  the complex line, the morphisms from the scalar action to the identity action vanish, and
  complex numbers act on an identity as in the complex vector spaces; the endomorphisms of
  the complex line with the identity action have dimension one.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w w' v u

namespace Equivariant

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : GroupAction G C}

/-- The structure isomorphisms of an equivariant object at two equal elements agree up to
`eqToHom`. -/
theorem u_congr (X : Equivariant T) {g g' : G} (h : g = g') :
    (X.u g).hom = eqToHom (congrArg (fun m => (T.F m).obj X.obj) h) ≫ (X.u g').hom := by
  subst h
  simp

/-- The structure isomorphism of an equivariant object at the unit element is the unit
isomorphism of the action. -/
theorem u_one (X : Equivariant T) : (X.u 1).hom = T.unitIso.hom.app X.obj := by
  have h := X.comm 1 1
  rw [X.u_congr (one_mul 1), ← Category.assoc, cancel_mono] at h
  apply (T.F 1).map_injective
  rw [h, T.map_unitIso_hom_app, NatTrans.comp_app, T.congrIso_hom_app]

/-- The structure isomorphism at the inverse of an element is determined by the one at the
element. -/
theorem map_u_inv_comp_u (X : Equivariant T) (g : G) :
    (T.F g).map (X.u g⁻¹).hom ≫ (X.u g).hom = (T.invCompIso g).hom.app X.obj := by
  rw [X.comm, X.u_congr (mul_inv_cancel g), u_one]
  simp [GroupAction.invCompIso, GroupAction.congrIso_hom_app]

/-- A morphism of equivariant objects whose underlying morphism is an isomorphism is an
isomorphism. -/
theorem isIso_of_isIso_val {X Y : Equivariant T} (f : X ⟶ Y) [IsIso f.1] : IsIso f :=
  (isoMk (asIso f.1) f.2).isIso_hom

end General

section Trivial

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For the trivial action the structure isomorphisms of an equivariant object are
multiplicative: they form a representation of the group on the object. -/
theorem trivial_u_mul (X : Equivariant (GroupAction.trivial G C)) (g h : G) :
    (X.u (g * h)).hom = (X.u h).hom ≫ (X.u g).hom := by
  have := X.comm g h
  simpa [GroupAction.trivial] using this.symm

/-- For the trivial action the structure isomorphism at the unit element is the identity. -/
theorem trivial_u_one_eq_id (X : Equivariant (GroupAction.trivial G C)) :
    (X.u 1).hom = 𝟙 X.obj := by
  have h := trivial_u_mul X 1 1
  have h1 : (X.u (1 * 1)).hom = (X.u 1).hom := by
    rw [one_mul]
  rw [h1] at h
  exact (cancel_epi (X.u 1).hom).1 (h.symm.trans (Category.comp_id _).symm)

/-- Under the equivalence of the equivariant objects for the trivial action of `G` on `C`
with the objects of `C` with an action of `G`, an equivariant object goes to an action on its
underlying object. -/
theorem trivialEquivAction_functor_obj_V (X : Equivariant (GroupAction.trivial G C)) :
    ((trivialEquivAction G C).functor.obj X).V = X.obj :=
  rfl

/-- In the object with an action that corresponds to an equivariant object for the trivial
action, the element `g` acts by the structure isomorphism at `g`. -/
theorem trivialEquivAction_functor_obj_ρ (X : Equivariant (GroupAction.trivial G C)) (g : G) :
    ((trivialEquivAction G C).functor.obj X).ρ g = (X.u g).hom :=
  rfl

/-- The equivalence with objects with an action does not change underlying morphisms. -/
theorem trivialEquivAction_functor_map_hom {X Y : Equivariant (GroupAction.trivial G C)}
    (f : X ⟶ Y) : ((trivialEquivAction G C).functor.map f).hom = f.1 :=
  rfl

/-- The equivariant object that corresponds to an object with an action of `G` has the same
underlying object. -/
theorem trivialEquivAction_inverse_obj_obj (V : Action C G) :
    ((trivialEquivAction G C).inverse.obj V).obj = V.V :=
  rfl

/-- In the equivariant object that corresponds to an object with an action of `G`, the
structure isomorphism at `g` is the action of `g`. -/
theorem trivialEquivAction_inverse_obj_u_hom (V : Action C G) (g : G) :
    (((trivialEquivAction G C).inverse.obj V).u g).hom = V.ρ g :=
  rfl

/-- The inverse equivalence does not change underlying morphisms. -/
theorem trivialEquivAction_inverse_map_val {V W : Action C G} (f : V ⟶ W) :
    ((trivialEquivAction G C).inverse.map f).1 = f.hom :=
  rfl

end Trivial

section TrivialTypes

/-- The set `Bool` with every permutation acting by itself, as an equivariant object for the
trivial action of the group of permutations of `Bool` on sets. -/
def boolPerm : Equivariant (GroupAction.trivial (Equiv.Perm Bool) Type) where
  obj := Bool
  u g := g.toIso
  comm _ _ := rfl

/-- The set `Bool` with every permutation acting by the identity. -/
def boolPlain : Equivariant (GroupAction.trivial (Equiv.Perm Bool) Type) where
  obj := Bool
  u _ := Iso.refl Bool
  comm _ _ := rfl

/-- The identity map of `Bool` is not a morphism between these two equivariant objects: the
forgetful functor is not full. -/
theorem not_exists_hom_boolPerm_boolPlain_val_eq_id :
    ¬ ∃ f : boolPerm ⟶ boolPlain, f.1 = 𝟙 Bool := by
  rintro ⟨f, hf⟩
  have h := f.2 (Equiv.swap true false)
  rw [hf] at h
  have h' := congrArg (fun f : Bool ⟶ Bool => f true) h
  simp [boolPerm, boolPlain, GroupAction.trivial] at h'

/-- The set of elements of a group, on which every element acts by multiplication from the left, as
an equivariant object for the trivial action on sets. -/
def regular (G : Type) [Group G] : Equivariant (GroupAction.trivial G Type) where
  obj := G
  u g := (Equiv.mulLeft g).toIso
  comm g h := by
    ext x
    exact (mul_assoc g h x).symm

/-- An endomorphism of the set of elements of a group is determined by the image of the unit
element, which can be any element: morphisms commute with every element of the group. -/
theorem existsUnique_regular_hom {G : Type} [Group G] (a : G) :
    ∃! f : regular G ⟶ regular G, f.1 (1 : G) = a := by
  refine ⟨⟨(Equiv.mulRight a).toIso.hom, fun g => ?_⟩, one_mul a, fun f hf => ?_⟩
  · ext x
    exact (mul_assoc g x a).symm
  · refine hom_ext ?_
    ext (x : G)
    have h : Equiv.mulLeft x (f.1 (1 : G)) = f.1 (x * 1 : G) :=
      congrArg (fun k : G ⟶ G => k (1 : G)) (f.2 x)
    rw [mul_one, hf] at h
    exact h.symm

end TrivialTypes

section Discrete

variable {G : Type w} [Group G] {M : Type u} [Monoid M]

/-- In a discrete monoidal category the underlying object of an equivariant object is fixed
by every element of the group. -/
theorem discrete_obj_fixed (T : GroupAction G (Discrete M)) (X : Equivariant T) (g : G) :
    (T.F g).obj X.obj = X.obj :=
  Discrete.ext (Discrete.eq_of_hom (X.u g).hom)

/-- In a discrete monoidal category an object carries an equivariant structure exactly when
every element of the group fixes it. -/
theorem discrete_exists_obj_eq_iff (T : GroupAction G (Discrete M)) (m : Discrete M) :
    (∃ X : Equivariant T, X.obj = m) ↔ ∀ g : G, (T.F g).obj m = m := by
  constructor
  · rintro ⟨X, rfl⟩ g
    exact discrete_obj_fixed T X g
  · intro h
    exact ⟨{ obj := m, u := fun g => eqToIso (h g), comm := fun _ _ => Subsingleton.elim _ _ },
      rfl⟩

/-- For the conjugation action of a group on its discrete monoidal category, the objects that
carry an equivariant structure are the elements of the centre. -/
theorem conj_exists_obj_eq_iff {G : Type w} [Group G] (h : G) :
    (∃ X : Equivariant (GroupAction.conj G), X.obj = Discrete.mk h) ↔
      h ∈ Subgroup.center G := by
  rw [discrete_exists_obj_eq_iff, Subgroup.mem_center_iff]
  constructor
  · intro H g
    have := congrArg Discrete.as (H g)
    change g * h * g⁻¹ = h at this
    rw [mul_inv_eq_iff_eq_mul] at this
    exact this
  · intro H g
    apply Discrete.ext
    change g * h * g⁻¹ = h
    rw [mul_inv_eq_iff_eq_mul, H g]

/-- A transposition in the symmetric group on three letters carries no equivariant structure
for the conjugation action. -/
theorem conj_not_exists_obj_eq_swap :
    ¬ ∃ X : Equivariant (GroupAction.conj (Equiv.Perm (Fin 3))),
      X.obj = Discrete.mk (Equiv.swap 0 1) := by
  rw [conj_exists_obj_eq_iff, Subgroup.mem_center_iff]
  intro H
  have := H (Equiv.swap 1 2)
  revert this
  decide

end Discrete

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For the action of the group with two elements twisted by `z`, the structure isomorphism
of an equivariant object at the unit element is the identity. -/
theorem twist_u_one (z : 𝟭 C ≅ 𝟭 C) (hz : NatTrans.IsMonoidal z.hom)
    (X : Equivariant (GroupAction.twist z hz)) : (X.u 1).hom = 𝟙 X.obj := by
  have h := X.comm 1 1
  have h1 : (X.u (1 * 1)).hom = (X.u 1).hom := by
    rw [one_mul]
  rw [h1] at h
  have h2 : (X.u 1).hom ≫ (X.u 1).hom = (X.u 1).hom := by
    simpa [GroupAction.twist, GroupAction.ofCocycle] using h
  exact (cancel_epi (X.u 1).hom).1 (h2.trans (Category.comp_id _).symm)

/-- For the action of the group with two elements twisted by `z`, the structure isomorphism
of an equivariant object at the transposition is a square root of `z`. -/
theorem twist_u_swap_sq (z : 𝟭 C ≅ 𝟭 C) (hz : NatTrans.IsMonoidal z.hom)
    (X : Equivariant (GroupAction.twist z hz)) :
    (X.u (Equiv.swap true false)).hom ≫ (X.u (Equiv.swap true false)).hom =
      z.hom.app X.obj := by
  have hne : Equiv.swap true false ≠ (1 : Equiv.Perm Bool) := by decide
  have hsq : Equiv.swap true false * Equiv.swap true false = (1 : Equiv.Perm Bool) := by
    decide
  have h := X.comm (Equiv.swap true false) (Equiv.swap true false)
  have h1 : (X.u (Equiv.swap true false * Equiv.swap true false)).hom = 𝟙 X.obj := by
    rw [hsq]
    exact twist_u_one z hz X
  rw [h1] at h
  simpa [GroupAction.twist, GroupAction.ofCocycle, hne] using h

/-- On sets with an action of the group with two elements, twisted by the action of the
transposition, the set `Bool` with its two elements exchanged carries no equivariant
structure: the transposition has no square root among the maps from `Bool` to itself. -/
theorem twist_not_exists_obj_eq_bool
    (hs : ∀ g : Equiv.Perm Bool, Equiv.swap true false * g = g * Equiv.swap true false) :
    ¬ ∃ X : Equivariant (GroupAction.twist
        (ActionCentral.iso (Type) (Equiv.swap true false) hs) inferInstance),
      X.obj = Action.ofMulAction (Equiv.Perm Bool) Bool := by
  rintro ⟨⟨obj, u, comm⟩, hX⟩
  subst hX
  have h := twist_u_swap_sq _ _ (⟨_, u, comm⟩ : Equivariant (GroupAction.twist
    (ActionCentral.iso (Type) (Equiv.swap true false) hs) inferInstance))
  have key : ∀ f : Bool → Bool, ¬ ∀ b, f (f b) = !b := by decide
  refine key (fun b => (u (Equiv.swap true false)).hom.hom b) (fun b => ?_)
  have h' := congrArg (fun f => f.hom b) h
  simp only [ActionCentral.iso_hom_app_hom] at h'
  cases b <;> exact h'

end Twist

section Additive

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] {T : GroupAction G C} [∀ g, (T.F g).Additive]

/-- The forgetful functor sends the sum of two morphisms of equivariant objects to the sum of
their underlying morphisms. -/
theorem forget_map_add_eq {X Y : Equivariant T} (f f' : X ⟶ Y) :
    (forget T).map (f + f') = (forget T).map f + (forget T).map f' :=
  (forget T).map_add

/-- The forgetful functor sends the zero morphism of two equivariant objects to the zero
morphism of their underlying objects. -/
theorem forget_map_zero_eq (X Y : Equivariant T) : (forget T).map (0 : X ⟶ Y) = 0 :=
  (forget T).map_zero X Y

/-- The forgetful functor sends the negative of a morphism of equivariant objects to the
negative of its underlying morphism. -/
theorem forget_map_neg_eq {X Y : Equivariant T} (f : X ⟶ Y) :
    (forget T).map (-f) = -(forget T).map f :=
  (forget T).map_neg

/-- A morphism of equivariant objects is zero exactly when its underlying morphism is zero. -/
theorem eq_zero_iff_forget_map_eq_zero {X Y : Equivariant T} (f : X ⟶ Y) :
    f = 0 ↔ (forget T).map f = 0 :=
  ⟨fun h => h ▸ forget_map_zero_eq X Y, fun h => (forget T).map_injective (h.trans
    (forget_map_zero_eq X Y).symm)⟩

/-- The additive structure of the equivariantization is the only one for which the forgetful
functor is additive. -/
theorem preadditive_eq_of_forget_additive (P : Preadditive (Equivariant T))
    (h : @Functor.Additive _ _ _ _ P _ (forget T)) : P = preadditive := by
  obtain ⟨hg, h1, h2⟩ := P
  have key : hg = fun X Y => (homAddSubgroup X Y).toAddCommGroup := by
    funext X Y
    refine AddCommGroup.ext ?_
    funext f f'
    exact (forget T).map_injective ((@Functor.Additive.map_add _ _ _ _ _ _ _ h X Y f f').trans
      (forget_map_add_eq f f').symm)
  subst key
  rfl

end Additive

section Linear

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] {T : GroupAction G C} [∀ g, (T.F g).Additive]
  (k : Type w') [Semiring k] [Linear k C] [∀ g, (T.F g).Linear k]

/-- The forgetful functor sends the multiple of a morphism of equivariant objects by a scalar
to the multiple of its underlying morphism by the same scalar. -/
theorem forget_map_smul_eq {X Y : Equivariant T} (a : k) (f : X ⟶ Y) :
    (forget T).map (a • f) = a • (forget T).map f :=
  (forget T).map_smul a f

/-- The linear structure of the equivariantization is the only one for which the forgetful
functor is linear. -/
theorem linear_eq_of_forget_linear (L : Linear k (Equivariant T))
    (h : @Functor.Linear k _ _ _ _ _ _ _ L _ (forget T)) : L = linear k := by
  obtain ⟨hm, h1, h2⟩ := L
  have key : hm = fun X Y => (homSubmodule k X Y).module := by
    funext X Y
    refine Module.ext' _ _ fun a f => ?_
    exact (forget T).map_injective ((@Functor.Linear.map_smul k _ _ _ _ _ _ _ _ _ _ h X Y f a).trans
      (forget_map_smul_eq k a f).symm)
  subst key
  rfl

end Linear

section TrivialLinear

variable (G : Type w) [Group G] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [Preadditive C]

/-- Under the equivalence of the equivariant objects for the trivial action with the objects
with an action of the group, sums of morphisms correspond. -/
theorem trivialEquivAction_functor_map_add {X Y : Equivariant (GroupAction.trivial G C)}
    (f f' : X ⟶ Y) :
    (trivialEquivAction G C).functor.map (f + f') =
      (trivialEquivAction G C).functor.map f + (trivialEquivAction G C).functor.map f' :=
  (trivialToAction G C).map_add

/-- Under the equivalence of the equivariant objects for the trivial action with the objects
with an action of the group, scalar multiples of morphisms correspond. -/
theorem trivialEquivAction_functor_map_smul (k : Type w') [Semiring k] [Linear k C]
    {X Y : Equivariant (GroupAction.trivial G C)} (a : k) (f : X ⟶ Y) :
    (trivialEquivAction G C).functor.map (a • f) =
      a • (trivialEquivAction G C).functor.map f :=
  (trivialToAction G C).map_smul a f

/-- With its additive and linear structure, the equivariantization of the finite dimensional
vector spaces for the trivial action of a finite group whose order is invertible in the field
is a fusion category. -/
theorem trivial_fgModuleCat_isFusion (k G : Type u) [Field k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] :
    IsFusion k (Equivariant (GroupAction.trivial G (FGModuleCat k))) :=
  isFusion_equivariant_trivial_fgModuleCat k G

end TrivialLinear

section Complex

/-- The complex line with every non-zero complex number acting by the identity, as an
equivariant object for the trivial action of the group of non-zero complex numbers on the
complex vector spaces. -/
def complexTriv : Equivariant (GroupAction.trivial ℂˣ (ModuleCat.{0} ℂ)) where
  obj := ModuleCat.of ℂ ℂ
  u _ := Iso.refl _
  comm _ _ := rfl

/-- The complex line with every non-zero complex number acting by multiplication. -/
def complexScalar : Equivariant (GroupAction.trivial ℂˣ (ModuleCat.{0} ℂ)) where
  obj := ModuleCat.of ℂ ℂ
  u g := (LinearEquiv.smulOfUnit g).toModuleIso
  comm g h := by
    ext
    simp only [GroupAction.trivial]
    exact (mul_smul g h (1 : ℂ)).symm

/-- Every morphism of equivariant objects from the complex line on which the non-zero complex
numbers act by multiplication to the one on which they act by the identity is zero, although
the underlying objects have non-zero morphisms: the morphisms of equivariant objects form a
proper subspace. -/
theorem hom_complexScalar_complexTriv_eq_zero (f : complexScalar ⟶ complexTriv) : f = 0 := by
  let φ : ℂ →ₗ[ℂ] ℂ := (f.1 : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ).hom
  have h1 := congrArg (fun ψ : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ => ψ.hom (1 : ℂ))
    (f.2 (Units.mk0 2 two_ne_zero))
  change φ 1 = φ ((2 : ℂ) • (1 : ℂ)) at h1
  have h2 : φ 1 = 0 := by
    rw [map_smul, smul_eq_mul] at h1
    linear_combination -h1
  have h3 : φ = 0 := LinearMap.ext_ring (h2.trans (LinearMap.zero_apply 1).symm)
  exact Subtype.ext (ModuleCat.hom_ext (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) h3)

/-- In the endomorphisms of the complex line with the identity action, the multiple of the
identity by a complex number has as underlying morphism the multiple of the identity of the
complex line by the same number. -/
theorem smul_id_complexTriv_val (a : ℂ) :
    (a • 𝟙 complexTriv : complexTriv ⟶ complexTriv).1 = a • 𝟙 (ModuleCat.of ℂ ℂ) :=
  rfl

/-- A multiple of the identity of the complex line with the identity action is zero only for
the scalar zero. -/
theorem smul_id_complexTriv_eq_zero_iff (a : ℂ) :
    (a • 𝟙 complexTriv : complexTriv ⟶ complexTriv) = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun ψ : complexTriv ⟶ complexTriv =>
      (ψ.1 : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ).hom (1 : ℂ)) h
    change a • (1 : ℂ) = 0 at h1
    simpa using h1
  · rintro rfl
    exact zero_smul ℂ _

/-- The space of morphisms of equivariant objects from the complex line with the scalar action
to the complex line with the identity action has dimension zero over the complex numbers. -/
theorem finrank_hom_complexScalar_complexTriv :
    Module.finrank ℂ (complexScalar ⟶ complexTriv) = 0 := by
  have : Subsingleton (complexScalar ⟶ complexTriv) :=
    ⟨fun f g => (hom_complexScalar_complexTriv_eq_zero f).trans
      (hom_complexScalar_complexTriv_eq_zero g).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- The endomorphisms of the complex line with the identity action form a complex vector space
of dimension one, spanned by the identity. -/
theorem finrank_end_complexTriv :
    Module.finrank ℂ (complexTriv ⟶ complexTriv) = 1 := by
  refine (finrank_eq_one_iff_of_nonzero' (𝟙 complexTriv) ?_).mpr ?_
  · intro h
    have h1 := (smul_id_complexTriv_eq_zero_iff 1).mp (by rw [one_smul]; exact h)
    exact one_ne_zero h1
  · intro f
    let φ : ℂ →ₗ[ℂ] ℂ := (f.1 : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ).hom
    refine ⟨φ 1, ?_⟩
    refine Subtype.ext (ModuleCat.hom_ext (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) ?_)
    refine LinearMap.ext_ring ?_
    change φ 1 • (1 : ℂ) = φ 1
    simp

end Complex

end Equivariant

end TensorCat
