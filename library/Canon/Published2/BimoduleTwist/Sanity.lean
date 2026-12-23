/-
Tests for twists of bimodule categories.
-/
import Canon.Lemmas.TensorCat.PointedAction
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Published2.BimoduleTwist
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for twists of bimodule categories

* The values: in the twist by `F` on the left and `G` on the right, `c` and `d` send `m` to
  `F c · m · G d`, and the associator and the unit isomorphism of a restricted action contain the
  tensor structure of the functor.
* The laws: the twist by the identity functor is the given bimodule category, the twist by a
  composite is an iterated twist, and twists on the two sides commute.
* Examples: a monoidal category `D` with a monoidal functor from `C`, as a left module category
  over `C`; the vector spaces over the representations of a group, through the forgetful functor;
  the elements of a group, twisted by an endomorphism of the group, where the twist by the inverse
  of a commutative group is the given bimodule category only if `g = g⁻¹` for all elements.
* The identity functor of a pointed category with the tensor structure of a bicharacter `β`: the
  objects act as before, but the associator gets the factor `β c c'`.
-/

namespace Published2.BimoduleTwistSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.OplaxMonoidal TensorCat BimoduleTwist

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

/-! ### The restricted actions -/

section Restriction

variable {C' : Type u₁} [Category.{v₁} C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] (F : C' ⥤ C) [F.Monoidal]

/-- In the restricted left action an object `c` sends `m` to `F c ⊙ₗ m`, and morphisms act through
their images under `F`. -/
theorem restrictLeft_actionObj {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction C M] {c c' : C'}
    {m m' : M} (f : c ⟶ c') (g : m ⟶ m') :
    (restrictLeft F M).actionObj c m = F.obj c ⊙ₗ m ∧
      (restrictLeft F M).actionHom f g = F.map f ⊙ₗₘ g :=
  ⟨rfl, (MonoidalLeftAction.actionHom_def _ _).symm⟩

/-- The associator of the restricted left action is that of the given one, preceded by the tensor
structure of the functor, and likewise for the unit isomorphism. -/
theorem restrictLeft_actionAssocIso_hom {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction C M]
    (c c' : C') (m : M) :
    ((restrictLeft F M).actionAssocIso c c' m).hom =
        δ F c c' ⊵ₗ m ≫ (αₗ (F.obj c) (F.obj c') m).hom ∧
      ((restrictLeft F M).actionUnitIso m).hom = η F ⊵ₗ m ≫ (λₗ m).hom :=
  ⟨rfl, rfl⟩

/-- In the restricted right action an object `c` sends `m` to `m ⊙ᵣ F c`, and morphisms act through
their images under `F`. -/
theorem restrictRight_actionObj {M : Type u₃} [Category.{v₃} M] [MonoidalRightAction C M]
    {c c' : C'} {m m' : M} (f : c ⟶ c') (g : m ⟶ m') :
    (restrictRight F M).actionObj m c = m ⊙ᵣ F.obj c ∧
      (restrictRight F M).actionHom g f = g ⊙ᵣₘ F.map f :=
  ⟨rfl, (MonoidalRightAction.actionHom_def _ _).symm⟩

/-- The associator of the restricted right action is that of the given one, preceded by the tensor
structure of the functor, and likewise for the unit isomorphism. -/
theorem restrictRight_actionAssocIso_hom {M : Type u₃} [Category.{v₃} M] [MonoidalRightAction C M]
    (c c' : C') (m : M) :
    ((restrictRight F M).actionAssocIso m c c').hom =
        m ⊴ᵣ δ F c c' ≫ (αᵣ m (F.obj c) (F.obj c')).hom ∧
      ((restrictRight F M).actionUnitIso m).hom = m ⊴ᵣ η F ≫ (ρᵣ m).hom :=
  ⟨rfl, rfl⟩

/-- Two left actions with the same structure maps are equal. -/
private theorem leftAction_ext {M : Type u₃} [Category.{v₃} M] {A B : MonoidalLeftAction C M}
    (h : A.toMonoidalLeftActionStruct = B.toMonoidalLeftActionStruct) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- Two right actions with the same structure maps are equal. -/
private theorem rightAction_ext {M : Type u₃} [Category.{v₃} M] {A B : MonoidalRightAction C M}
    (h : A.toMonoidalRightActionStruct = B.toMonoidalRightActionStruct) : A = B := by
  cases A
  cases B
  cases h
  rfl

private theorem leftActionStruct_ext {M : Type u₃} [Category.{v₃} M]
    {o : C → M → M} {hl : ∀ {c c' : C}, (c ⟶ c') → ∀ m, o c m ⟶ o c' m}
    {hr : ∀ c, ∀ {m m' : M}, (m ⟶ m') → (o c m ⟶ o c m')}
    {h h' : ∀ {c c' : C} {m m' : M}, (c ⟶ c') → (m ⟶ m') → (o c m ⟶ o c' m')}
    {a a' : ∀ c c' m, o (c ⊗ c') m ≅ o c (o c' m)} {u u' : ∀ m, o (𝟙_ C) m ≅ m}
    (e : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'), h f g = h' f g)
    (e' : ∀ c c' m, (a c c' m).hom = (a' c c' m).hom) (e'' : ∀ m, (u m).hom = (u' m).hom) :
    (⟨o, hl, hr, h, a, u⟩ : MonoidalLeftActionStruct C M) = ⟨o, hl, hr, h', a', u'⟩ := by
  obtain rfl : @h = @h' := by
    funext c c' m m' f g
    exact e f g
  obtain rfl : a = a' := by
    funext c c' m
    exact Iso.ext (e' c c' m)
  obtain rfl : u = u' := by
    funext m
    exact Iso.ext (e'' m)
  rfl

private theorem rightActionStruct_ext {M : Type u₃} [Category.{v₃} M]
    {o : M → C → M} {hr : ∀ m, ∀ {c c' : C}, (c ⟶ c') → (o m c ⟶ o m c')}
    {hl : ∀ {m m' : M}, (m ⟶ m') → ∀ c, o m c ⟶ o m' c}
    {h h' : ∀ {c c' : C} {m m' : M}, (m ⟶ m') → (c ⟶ c') → (o m c ⟶ o m' c')}
    {a a' : ∀ m c c', o m (c ⊗ c') ≅ o (o m c) c'} {u u' : ∀ m, o m (𝟙_ C) ≅ m}
    (e : ∀ {c c' : C} {m m' : M} (f : m ⟶ m') (g : c ⟶ c'), h f g = h' f g)
    (e' : ∀ m c c', (a m c c').hom = (a' m c c').hom) (e'' : ∀ m, (u m).hom = (u' m).hom) :
    (⟨o, hr, hl, h, a, u⟩ : MonoidalRightActionStruct C M) = ⟨o, hr, hl, h', a', u'⟩ := by
  obtain rfl : @h = @h' := by
    funext c c' m m' f g
    exact e f g
  obtain rfl : a = a' := by
    funext m c c'
    exact Iso.ext (e' m c c')
  obtain rfl : u = u' := by
    funext m
    exact Iso.ext (e'' m)
  rfl

/-- Restriction along the identity functor changes nothing. -/
theorem restrictLeft_id (M : Type u₃) [Category.{v₃} M] [A : MonoidalLeftAction C M] :
    restrictLeft (𝟭 C) M = A :=
  leftAction_ext (leftActionStruct_ext (fun f g => (MonoidalLeftAction.actionHom_def f g).symm)
    (fun c c' m => (congrArg (· ≫ _) (A.id_actionHomLeft (c ⊗ c') m)).trans (Category.id_comp _))
    (fun m => (congrArg (· ≫ _) (A.id_actionHomLeft (𝟙_ C) m)).trans (Category.id_comp _)))

/-- Restriction along the identity functor changes nothing. -/
theorem restrictRight_id (M : Type u₃) [Category.{v₃} M] [A : MonoidalRightAction C M] :
    restrictRight (𝟭 C) M = A :=
  rightAction_ext (rightActionStruct_ext (fun f g => (MonoidalRightAction.actionHom_def f g).symm)
    (fun m c c' => (congrArg (· ≫ _) (A.actionHomRight_id (c ⊗ c') m)).trans (Category.id_comp _))
    (fun m => (congrArg (· ≫ _) (A.actionHomRight_id (𝟙_ C) m)).trans (Category.id_comp _)))

/-- Restriction along a composite is restriction along one functor after the other. -/
theorem restrictLeft_comp {C'' : Type u₄} [Category.{v₄} C''] [MonoidalCategory C'']
    (G : C'' ⥤ C') [G.Monoidal] (M : Type u₃) [Category.{v₃} M] [MonoidalLeftAction C M] :
    restrictLeft (G ⋙ F) M = @restrictLeft C'' _ _ C' _ _ G _ M _ (restrictLeft F M) :=
  leftAction_ext (leftActionStruct_ext (fun _ _ => rfl)
    (fun c c' m => (congrArg (· ≫ (αₗ (F.obj (G.obj c)) (F.obj (G.obj c')) m).hom)
      (MonoidalLeftAction.comp_actionHomLeft (F.map (δ G c c')) (δ F (G.obj c) (G.obj c')) m)).trans
        (Category.assoc _ _ _))
    (fun m => (congrArg (· ≫ (λₗ m).hom)
      (MonoidalLeftAction.comp_actionHomLeft (F.map (η G)) (η F) m)).trans (Category.assoc _ _ _)))

/-- Restriction along a composite is restriction along one functor after the other. -/
theorem restrictRight_comp {C'' : Type u₄} [Category.{v₄} C''] [MonoidalCategory C'']
    (G : C'' ⥤ C') [G.Monoidal] (M : Type u₃) [Category.{v₃} M] [MonoidalRightAction C M] :
    restrictRight (G ⋙ F) M = @restrictRight C'' _ _ C' _ _ G _ M _ (restrictRight F M) :=
  rightAction_ext (rightActionStruct_ext (fun _ _ => rfl)
    (fun m c c' => (congrArg (· ≫ (αᵣ m (F.obj (G.obj c)) (F.obj (G.obj c'))).hom)
      (MonoidalRightAction.actionHomRight_comp m (F.map (δ G c c'))
        (δ F (G.obj c) (G.obj c')))).trans (Category.assoc _ _ _))
    (fun m => (congrArg (· ≫ (ρᵣ m).hom)
      (MonoidalRightAction.actionHomRight_comp m (F.map (η G)) (η F))).trans
        (Category.assoc _ _ _)))

end Restriction

/-! ### Twists -/

section Twist

variable {C C' C'' D D' D'' : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Category.{v₁} C']
  [MonoidalCategory C'] [Category.{v₁} C''] [MonoidalCategory C''] [Category.{v₁} D]
  [MonoidalCategory D] [Category.{v₁} D'] [MonoidalCategory D'] [Category.{v₁} D'']
  [MonoidalCategory D''] {M : Type u₂} [Category.{v₂} M] (B : BimoduleStructure C D M)

/-- The formula of the source: in the twist by `F` on the left and by `G` on the right, `c` and `d`
send `m` to `F c · m · G d`. -/
theorem twist_actionObj (F : C' ⥤ C) [F.Monoidal] (G : D' ⥤ D) [G.Monoidal] (c : C') (m : M)
    (d : D') :
    (twistRight G (twistLeft F B)).rightAction.actionObj
        ((twistRight G (twistLeft F B)).leftAction.actionObj c m) d =
      B.rightAction.actionObj (B.leftAction.actionObj (F.obj c) m) (G.obj d) :=
  rfl

/-- A twist on one side leaves the action on the other side as it is. -/
theorem twist_other (F : C' ⥤ C) [F.Monoidal] (G : D' ⥤ D) [G.Monoidal] :
    (twistLeft F B).rightAction = B.rightAction ∧ (twistRight G B).leftAction = B.leftAction :=
  ⟨rfl, rfl⟩

/-- Twists on the two sides commute. -/
theorem twistRight_twistLeft (F : C' ⥤ C) [F.Monoidal] (G : D' ⥤ D) [G.Monoidal] :
    twistRight G (twistLeft F B) = twistLeft F (twistRight G B) :=
  rfl

/-- Two bimodule category structures with equal actions and equal middle constraints are equal. -/
private theorem bimodule_ext {B B' : BimoduleStructure C D M} (hL : B.leftAction = B'.leftAction)
    (hR : B.rightAction = B'.rightAction) (h : HEq B.middle B'.middle) : B = B' := by
  obtain @⟨L, R, a, n, p, q⟩ := B
  obtain @⟨L', R', a', n', p', q'⟩ := B'
  cases hL
  cases hR
  cases h
  rfl

/-- The twist by the identity functor is the given bimodule category. -/
theorem twist_id : twistLeft (𝟭 C) B = B ∧ twistRight (𝟭 D) B = B :=
  let := B.leftAction
  let := B.rightAction
  ⟨bimodule_ext (restrictLeft_id M) rfl HEq.rfl, bimodule_ext rfl (restrictRight_id M) HEq.rfl⟩

/-- The twist by a composite is the twist by one functor after the other. -/
theorem twistLeft_comp (F : C' ⥤ C) [F.Monoidal] (F' : C'' ⥤ C') [F'.Monoidal] :
    twistLeft (F' ⋙ F) B = twistLeft F' (twistLeft F B) :=
  let := B.leftAction
  bimodule_ext (restrictLeft_comp F F' M) rfl HEq.rfl

/-- The twist by a composite is the twist by one functor after the other. -/
theorem twistRight_comp (G : D' ⥤ D) [G.Monoidal] (G' : D'' ⥤ D') [G'.Monoidal] :
    twistRight (G' ⋙ G) B = twistRight G' (twistRight G B) :=
  let := B.rightAction
  bimodule_ext rfl (restrictRight_comp G G' M) HEq.rfl

end Twist

/-! ### Monoidal functors as module categories -/

section Examples

/-- A monoidal category `D` is a left module category over `C` through a monoidal functor `F` from
`C` to `D`: the product of `X` and `Y` is `F X ⊗ Y`. -/
theorem restrictLeft_self {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂}
    [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (X : C) (Y : D) :
    (restrictLeft F D).actionObj X Y = F.obj X ⊗ Y :=
  rfl

/-- The vector spaces are a module category over the representations of a group through the
forgetful functor: the product of a representation `V` and a vector space `W` is the tensor product
of the vector space of `V` with `W`. -/
theorem restrictLeft_forget (k : Type u₁) [Field k] (G : Type u₁) [Group G]
    (V : Action (ModuleCat.{u₁} k) G) (W : ModuleCat.{u₁} k) :
    (restrictLeft (Action.forget (ModuleCat.{u₁} k) G) (ModuleCat.{u₁} k)).actionObj V W =
      V.V ⊗ W :=
  rfl

/-- The elements of a group `G`, as a monoidal category without further morphisms, act on themselves
by multiplication. Restricted along an endomorphism `f` of `G`, the element `c` sends `m` to
`f c * m` on the left and to `m * f c` on the right. -/
theorem restrict_discrete {G : Type u₁} [Group G] (f : G →* G) (c m : G) :
    (restrictLeft (Discrete.monoidalFunctor f) (Discrete G)).actionObj ⟨c⟩ ⟨m⟩ = ⟨f c * m⟩ ∧
      (restrictRight (Discrete.monoidalFunctor f) (Discrete G)).actionObj ⟨m⟩ ⟨c⟩ = ⟨m * f c⟩ :=
  ⟨rfl, rfl⟩

/-- A bimodule category on the elements of a commutative group, with multiplication as left action,
is equal to its twist by the inverse only if every element of the group is its own inverse. -/
theorem inv_eq_self_of_twistLeft_eq {G : Type u₁} [CommGroup G]
    (B : BimoduleStructure (Discrete G) (Discrete G) (Discrete G))
    (hB : B.leftAction = selfLeftAction _)
    (h : twistLeft (Discrete.monoidalFunctor (invMonoidHom : G →* G)) B = B) (g : G) :
    g⁻¹ = g := by
  have e := congrArg (fun B : BimoduleStructure (Discrete G) (Discrete G) (Discrete G) =>
    (B.leftAction.actionObj ⟨g⟩ ⟨1⟩).as) h
  change (B.leftAction.actionObj ⟨g⁻¹⟩ ⟨1⟩).as = (B.leftAction.actionObj ⟨g⟩ ⟨1⟩).as at e
  rw [hB] at e
  change g⁻¹ * 1 = g * 1 at e
  simpa using e

end Examples

/-! ### The tensor structure of the functor -/

section Pointed

open Pointed

variable {G : Type u₁} {R : Type v₁} [AddCommGroup G] [CommRing R] (b β : Bicharacter G R)

/-- The identity functor of a pointed category, with the tensor structure whose opposite
isomorphisms `x ⊗ y ≅ x ⊗ y` are the scalars `β x y` of a bicharacter. -/
@[instance_reducible]
private def bicharacterMonoidal : (𝟭 (Pointed b)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun x y => isoOfUnit (β.toFun x.deg y.deg)⁻¹ rfl
      μIso_hom_natural_left := fun f z => hom_ext (by
        simpa using scalar_mul_family_comm₂ (fun x y => (((β.toFun x y)⁻¹ : Rˣ) : R)) f (𝟙 z))
      μIso_hom_natural_right := fun z f => hom_ext (by
        simpa using scalar_mul_family_comm₂ (fun x y => (((β.toFun x y)⁻¹ : Rˣ) : R)) (𝟙 z) f)
      associativity := fun x y z => hom_ext (by
        simp [β.map_add_left, β.map_add_right]
        ring)
      left_unitality := fun x => hom_ext (by
        simp [Bicharacter.zero_left])
      right_unitality := fun x => hom_ext (by
        simp [Bicharacter.zero_right]) }

/-- Restriction along the identity functor with this tensor structure does not change the action of
the objects, but the associator at `c`, `c'`, `m` becomes the scalar `β c c'`. -/
theorem scalar_restrictLeft_actionAssocIso (c c' m : Pointed b) :
    let A := @restrictLeft (Pointed b) _ _ (Pointed b) _ _ (𝟭 (Pointed b))
      (bicharacterMonoidal b β) (Pointed b) _ _
    A.actionObj c m = c ⊗ m ∧ scalar (A.actionAssocIso c c' m).hom = β.toFun c.deg c'.deg := by
  refine ⟨rfl, ?_⟩
  change ((β.toFun c.deg c'.deg)⁻¹⁻¹ : Rˣ) * (1 : R) = β.toFun c.deg c'.deg
  simp

end Pointed

end Published2.BimoduleTwistSanity
