/-
The limit of the tensor powers of an object of a unitary fusion category.
-/
import Canon.BraidRep.Basic
import Canon.CategoryTheory.StableSystem
import Canon.Lemmas.TensorCat.Unitary

/-!
# The limit of the tensor powers of an object

Tensoring with an object `A` from the left is a functor from a unitary fusion category `C` to
itself.  The colimit of the sequence `C ⟶ C ⟶ C ⟶ ⋯` along this functor is a `∗`-category, on which
`C` acts from the right.  In it the powers `A^{⊗n}` form an object, whose algebra of endomorphisms
is the direct limit of the algebras `End (A^{⊗n})`.

## Main definitions

* `Published2.TensorPowerTower.Limit A`: the colimit of the sequence, a `∗`-category.
* `Published2.TensorPowerTower.LimitAlgebra A`: the direct limit of the algebras `End (A^{⊗n})`.
-/

universe v u

namespace Published2.TensorPowerTower

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerCategory C]

/-- The sequences of objects `X n` with isomorphisms `A ⊗ X n ≅ X (n + 1)` that are unitary. -/
def unitarySystems (A : C) : ObjectProperty (StableSystemCat ℂ fun _ : ℕ => tensorLeft A) :=
  fun X => ∀ n h, dagger (X.iso n h).hom = (X.iso n h).inv

/-- The limit category of the tower of an object `A`: the colimit of the sequence of `∗`-categories
`C ⟶ C ⟶ C ⟶ ⋯` along the functor `A ⊗ -`.

An object is a sequence of objects `X n` of `C` with unitary isomorphisms `A ⊗ X n ≅ X (n + 1)` from
some index on.  A morphism is a sequence of morphisms that commutes with these isomorphisms from
some index on, and two sequences that agree from some index on are the same morphism. -/
def Limit (A : C) : Type (max u v) :=
  (unitarySystems A).FullSubcategory

variable {A : C}

namespace Limit

instance : Category.{v} (Limit A) :=
  inferInstanceAs (Category (unitarySystems A).FullSubcategory)

instance : Preadditive (Limit A) :=
  inferInstanceAs (Preadditive (unitarySystems A).FullSubcategory)

instance : Linear ℂ (Limit A) :=
  inferInstanceAs (Linear ℂ (unitarySystems A).FullSubcategory)

/-- The map between the spaces of morphisms of the limit which an operation on the members of the
sequences induces. -/
def mapHom {X Y X' Y' : Limit A}
    (φ : ∀ n, (X.obj.obj n ⟶ Y.obj.obj n) → (X'.obj.obj n ⟶ Y'.obj.obj n))
    (hφ : ∀ {m f}, X.obj.CompatibleFrom Y.obj m f →
      X'.obj.CompatibleFrom Y'.obj m fun n => φ n (f n)) (f : X ⟶ Y) : X' ⟶ Y' :=
  ObjectProperty.homMk <| Quotient.map
    (sa := Submodule.quotientRel _) (sb := Submodule.quotientRel _)
    (fun f : StableSystem.compatibleFamilies ℂ X.obj Y.obj =>
      (⟨fun n => φ n (f.1 n), f.2.imp fun _ => hφ⟩ :
        StableSystem.compatibleFamilies ℂ X'.obj Y'.obj))
    (fun f g h => by
      obtain ⟨m, hm⟩ := StableSystem.Hom.mk_eq_mk.1
        (Quotient.sound h : StableSystem.Hom.mk f = StableSystem.Hom.mk g)
      exact Quotient.exact (StableSystem.Hom.mk_eq_mk.2 ⟨m, fun n hn => congrArg (φ n) (hm n hn)⟩))
    f.hom

variable [IsFusion ℂ C] [IsUnitaryFusion C]

theorem compatibleFrom_dagger {X Y : Limit A} {m : ℕ} {f : ∀ n, X.obj.obj n ⟶ Y.obj.obj n}
    (hf : X.obj.CompatibleFrom Y.obj m f) :
    Y.obj.CompatibleFrom X.obj m fun n => dagger (f n) :=
  fun n hn hY hX => by
    have h := congrArg dagger (hf n hn hX hY)
    rw [dagger_comp, dagger_comp, X.2 n hX, Y.2 n hY, Iso.inv_comp_eq, ← Category.assoc] at h
    exact (Iso.eq_comp_inv _).1 ((IsUnitaryFusion.dagger_whiskerLeft A (f n)).symm.trans h)

/-- The adjoint of a morphism of the limit: the sequence of the adjoints. -/
instance : DaggerCategory (Limit A) where
  dagger :=
    { toFun := mapHom (fun _ f => dagger f) compatibleFrom_dagger
      map_add' := by
        rintro ⟨⟨f⟩⟩ ⟨⟨g⟩⟩
        exact ObjectProperty.hom_ext _ <|
          StableSystem.Hom.mk_eq_mk.2 ⟨0, fun _ _ => map_add dagger _ _⟩
      map_smul' := by
        rintro r ⟨⟨f⟩⟩
        exact ObjectProperty.hom_ext _ <|
          StableSystem.Hom.mk_eq_mk.2 ⟨0, fun _ _ => dagger_smul r _⟩ }
  dagger_comp := by
    rintro _ _ _ ⟨⟨f⟩⟩ ⟨⟨g⟩⟩
    exact ObjectProperty.hom_ext _ <|
      StableSystem.Hom.mk_eq_mk.2 ⟨0, fun _ _ => dagger_comp _ _⟩
  dagger_dagger := by
    rintro _ _ ⟨⟨f⟩⟩
    exact ObjectProperty.hom_ext _ <|
      StableSystem.Hom.mk_eq_mk.2 ⟨0, fun _ _ => dagger_dagger _⟩

/-- The sequence `X n ⊗ c`, for an object `X` of the limit category and an object `c` of `C`. -/
def tensor (X : Limit A) (c : C) : Limit A :=
  ⟨⟨fun n => X.obj.obj n ⊗ c, X.obj.start, fun n h =>
    (α_ A (X.obj.obj n) c).symm ≪≫ whiskerRightIso (X.obj.iso n h) c⟩, fun n h => by
      rw [Iso.trans_hom, dagger_comp, Iso.symm_hom, ← IsUnitaryFusion.dagger_associator,
        dagger_dagger, whiskerRightIso_hom, IsUnitaryFusion.dagger_whiskerRight, X.2 n h]
      rfl⟩

theorem compatibleFrom_whiskerRight {X Y : Limit A} {m : ℕ} {f : ∀ n, X.obj.obj n ⟶ Y.obj.obj n}
    (hf : X.obj.CompatibleFrom Y.obj m f) (c : C) :
    (X.tensor c).obj.CompatibleFrom (Y.tensor c).obj m fun n => f n ▷ c := fun n hn hX hY => by
  change A ◁ (f n ▷ c) ≫ (α_ A (Y.obj.obj n) c).inv ≫ (Y.obj.iso n hY).hom ▷ c =
    ((α_ A (X.obj.obj n) c).inv ≫ (X.obj.iso n hX).hom ▷ c) ≫ f (n + 1) ▷ c
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, Category.assoc,
    ← comp_whiskerRight]
  exact congrArg (fun g => _ ≫ g ▷ c) (hf n hn hX hY)

/-- The functor `- ⊗ c` on the limit category, for an object `c` of `C`. -/
def tensorRight (c : C) : Limit A ⥤ Limit A where
  obj X := X.tensor c
  map := mapHom (fun _ f => f ▷ c) fun hf => compatibleFrom_whiskerRight hf c
  map_id _ := ObjectProperty.hom_ext _ <|
    StableSystem.Hom.mk_eq_mk.2 ⟨0, fun _ _ => id_whiskerRight _ _⟩
  map_comp := by
    rintro _ _ _ ⟨⟨f⟩⟩ ⟨⟨g⟩⟩
    exact ObjectProperty.hom_ext _ <|
      StableSystem.Hom.mk_eq_mk.2 ⟨0, fun _ _ => comp_whiskerRight _ _ _⟩

instance (c : C) : (tensorRight c : Limit A ⥤ Limit A).Additive where
  map_add := by
    rintro _ _ ⟨⟨f⟩⟩ ⟨⟨g⟩⟩
    exact ObjectProperty.hom_ext _ <|
      StableSystem.Hom.mk_eq_mk.2 ⟨0, fun _ _ => MonoidalPreadditive.add_whiskerRight _ _⟩

instance (c : C) : (tensorRight c : Limit A ⥤ Limit A).Linear ℂ where
  map_smul := by
    rintro _ _ ⟨⟨f⟩⟩ r
    exact ObjectProperty.hom_ext _ <|
      StableSystem.Hom.mk_eq_mk.2 ⟨0, fun _ _ => MonoidalLinear.smul_whiskerRight _ _ _⟩

theorem tensorRight_map_dagger (c : C) {X Y : Limit A} (f : X ⟶ Y) :
    (tensorRight c).map (dagger f) = dagger ((tensorRight c).map f) := by
  obtain ⟨⟨f⟩⟩ := f
  exact ObjectProperty.hom_ext _ <| StableSystem.Hom.mk_eq_mk.2
    ⟨0, fun n _ => (IsUnitaryFusion.dagger_whiskerRight (f.1 n) c).symm⟩

end Limit

variable (A)

/-- The powers `A^{⊗n}` of `A`, as an object of the limit category. -/
def powers : Limit A :=
  ⟨⟨BraidRep.tensorPow A, 0, fun _ _ => Iso.refl _⟩, fun _ _ => dagger_id _⟩

/-- The **limit algebra** of an object `A` of a unitary fusion category: the direct limit of the
algebras `End (A^{⊗n})` along the maps `f ↦ 1_A ⊗ f`, which is their union if `A` is not zero.  It
is the algebra of the endomorphisms of the powers of `A` in the limit category.

See more: standard textbooks
Convention: `End (A^{⊗n})` is included in `End (A^{⊗(n+1)})` by `f ↦ 1_A ⊗ f`: the new factor stands on the left. -/
def LimitAlgebra : Type v :=
  End (powers A)
deriving Ring, Algebra ℂ

variable [IsFusion ℂ C] [IsUnitaryFusion C]

/-- The involution of the limit algebra is the adjoint. -/
instance : StarRing (LimitAlgebra A) where
  star x := dagger x
  star_involutive x := dagger_dagger x
  star_mul x y := dagger_comp y x
  star_add x y := map_add dagger x y

instance : StarModule ℂ (LimitAlgebra A) where
  star_smul r x := dagger_smul r x

end Published2.TensorPowerTower
