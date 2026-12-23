/-
Tests for the categorical group of braided autoequivalences.
-/
import Canon.TensorCat.Picard.BraidedAutGroup
import Canon.Lemmas.TensorCat.Picard.InversionExample
import Canon.Lemmas.TensorCat.PointedSkelBraided
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for `Aut^br(C)`

* Lines labelled by two elements over the field with two scalars have one braided autoequivalence.
* The unit is the identity functor and the tensor product composes, the right factor first.
* Objects are linear, preserve the braiding and are equivalences; the monoidal category is a
  categorical group, so every object has an inverse.
* Inversion of the lines of `ℤ/3` is an object of which the class is not the unit.
* On four lines the identity with the tensor structure of the toric signs is a linear monoidal
  autoequivalence that is not braided, and it is no object.
-/

noncomputable section

namespace CategoryTheory.BraidedAutGroupSanity

open MonoidalCategory Functor.LaxMonoidal

universe v u w

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- The unit object is the identity functor. -/
theorem unit_obj (X : C) : (𝟙_ (BraidedAutGroupoid k C)).of.obj.toFunctor.obj X = X :=
  rfl

/-- The tensor product composes, applying the right factor first. -/
theorem tensor_obj (F G : BraidedAutGroupoid k C) (X : C) :
    (F ⊗ G).of.obj.toFunctor.obj X = F.of.obj.toFunctor.obj (G.of.obj.toFunctor.obj X) :=
  rfl

/-- The tensor product of morphisms is their horizontal composite. -/
theorem tensorHom_app {F F' G G' : BraidedAutGroupoid k C} (α : F ⟶ F') (β : G ⟶ G') (X : C) :
    (α ⊗ₘ β).iso.hom.hom.hom.app X =
      α.iso.hom.hom.hom.app (G.of.obj.toFunctor.obj X) ≫
        F'.of.obj.toFunctor.map (β.iso.hom.hom.hom.app X) :=
  rfl

/-- In `braidedAutMonoidal` the product composes, the right factor first, and the unit is the
identity functor. -/
theorem braidedAutMonoidal_obj (F G : BraidedAutGroupoid k C) (X : C) :
    ((braidedAutMonoidal k C).tensorObj F G).of.obj.toFunctor.obj X =
        F.of.obj.toFunctor.obj (G.of.obj.toFunctor.obj X) ∧
      (braidedAutMonoidal k C).tensorUnit.of.obj.toFunctor.obj X = X :=
  ⟨rfl, rfl⟩

/-- It is the monoidal structure that `⊗` denotes. -/
theorem braidedAutMonoidal_eq :
    braidedAutMonoidal k C = (inferInstance : MonoidalCategory (BraidedAutGroupoid k C)) :=
  rfl

/-- Its product of morphisms is the horizontal composite. -/
theorem braidedAutMonoidal_tensorHom {F F' G G' : BraidedAutGroupoid k C} (α : F ⟶ F')
    (β : G ⟶ G') (X : C) :
    ((braidedAutMonoidal k C).tensorHom α β).iso.hom.hom.hom.app X =
      α.iso.hom.hom.hom.app (G.of.obj.toFunctor.obj X) ≫
        F'.of.obj.toFunctor.map (β.iso.hom.hom.hom.app X) :=
  rfl

/-- Every object preserves the braiding. -/
theorem preserves_braiding (F : BraidedAutGroupoid k C) (X Y : C) :
    μ F.of.obj.toFunctor X Y ≫ F.of.obj.toFunctor.map (β_ X Y).hom =
      (β_ (F.of.obj.toFunctor.obj X) (F.of.obj.toFunctor.obj Y)).hom ≫
        μ F.of.obj.toFunctor Y X :=
  F.of.property.2.2.2 X Y

/-- Every object is linear on morphisms. -/
theorem linear (F : BraidedAutGroupoid k C) (r : k) {X Y : C} (f : X ⟶ Y) :
    F.of.obj.toFunctor.map (r • f) = r • F.of.obj.toFunctor.map f := by
  obtain ⟨_, _⟩ := F.of.property.2.1
  exact CategoryTheory.Functor.map_smul (F := F.of.obj.toFunctor) r f

/-- Every object is an equivalence of categories. -/
theorem isEquivalence (F : BraidedAutGroupoid k C) : F.of.obj.toFunctor.IsEquivalence :=
  F.of.property.2.2.1

/-- A morphism is monoidal and invertible. -/
theorem hom_isMonoidal {F G : BraidedAutGroupoid k C} (η : F ⟶ G) :
    NatTrans.IsMonoidal η.iso.hom.hom.hom ∧ IsIso η.iso.hom.hom.hom :=
  ⟨inferInstance, inferInstanceAs (IsIso (BraidedEquivalenceGroupoid.natTrans η))⟩

/-- Every object has an inverse up to monoidal isomorphism. -/
theorem exists_inverse (F : BraidedAutGroupoid k C) :
    ∃ G : BraidedAutGroupoid k C, Nonempty (F ⊗ G ≅ 𝟙_ _) ∧ Nonempty (G ⊗ F ≅ 𝟙_ _) :=
  ⟨BraidedEquivalenceGroupoid.inv F, ⟨BraidedEquivalenceGroupoid.invCompIso F⟩,
    ⟨BraidedEquivalenceGroupoid.compInvIso F⟩⟩

section ThreeLines

open TensorCat.InversionExample

attribute [local instance] linesBraided

/-- **Real example.**  Inversion is a braided autoequivalence of the lines of `ℤ/3` that is not
isomorphic to the identity. -/
theorem inversion_ne_unit :
    toSkeleton inversionAut ≠ toSkeleton (𝟙_ (BraidedAutGroupoid ℂ lines.carrier)) :=
  inversionAut_ne_one

end ThreeLines

section TwoLines

open TensorCat

/-- The symmetric braiding of lines. -/
@[instance_reducible]
def linesBraided : BraidedCategory (PointedSkel (ZMod 2) ℤˣ) :=
  PointedSkel.braidedOfBichar (fun _ _ => 1) (fun _ _ _ => (mul_one 1).symm)
    (fun _ _ _ => (mul_one 1).symm)

attribute [local instance] linesBraided

/-- An isomorphism of lines over the field with two scalars has scalar `1`. -/
theorem iso_val {X Y : PointedSkel (ZMod 2) ℤˣ} (f : X ⟶ Y) [IsIso f] : f.1 = 1 := by
  have h := PointedSkel.iso_hom_val_ne_zero (asIso f)
  revert h
  change f.1 ≠ 0 → f.1 = 1
  generalize f.1 = a
  revert a
  decide

/-- The lines labelled by two elements over the field with two scalars have one braided
autoequivalence, the identity. -/
theorem subsingleton_twoLines :
    Subsingleton (BraidedAutGroupoid (ZMod 2) (PointedSkel (ZMod 2) ℤˣ)) := by
  have hobj : ∀ (F : BraidedAutGroupoid (ZMod 2) (PointedSkel (ZMod 2) ℤˣ))
      (X : PointedSkel (ZMod 2) ℤˣ), F.of.obj.toFunctor.obj X = X := by
    intro F X
    have := F.of.property.2.2.1
    have := F.of.property.1.1
    have h1 : (F.of.obj.toFunctor.obj ⟨1⟩).as = 1 :=
      (PointedSkel.as_eq_of_iso (asIso (ε F.of.obj.toFunctor))).symm
    rcases Int.units_eq_one_or X.as with h | h
    · obtain rfl : X = ⟨1⟩ := congrArg PointedSkel.mk h
      exact congrArg PointedSkel.mk h1
    · obtain rfl : X = ⟨-1⟩ := congrArg PointedSkel.mk h
      rcases Int.units_eq_one_or (F.of.obj.toFunctor.obj ⟨-1⟩).as with h' | h'
      · have e := PointedSkel.as_eq_of_iso (F.of.obj.toFunctor.preimageIso
          (X := (⟨-1⟩ : PointedSkel (ZMod 2) ℤˣ)) (Y := ⟨1⟩)
          (PointedSkel.scalarIso (h'.trans h1.symm) 1))
        exact absurd (congrArg Units.val e) (by decide)
      · exact congrArg PointedSkel.mk h'
  refine ⟨fun F G => ?_⟩
  have hmap : ∀ (F : BraidedAutGroupoid (ZMod 2) (PointedSkel (ZMod 2) ℤˣ))
      {X Y : PointedSkel (ZMod 2) ℤˣ} (f : X ⟶ Y), (F.of.obj.toFunctor.map f).1 = f.1 := by
    intro F X Y f
    obtain ⟨_, _⟩ := F.of.property.2.1
    by_cases h : X = Y
    · exact PointedSkel.map_val_of_eq _ h f
    · have hf : f = 0 := PointedSkel.hom_ext
        (PointedSkel.val_eq_zero f fun e => h (congrArg PointedSkel.mk e))
      rw [hf, Functor.map_zero]
      rfl
  have key : ∀ {X Y : PointedSkel (ZMod 2) ℤˣ} (e : X = Y), (eqToHom e).1 = 1 := by
    rintro X Y rfl
    rfl
  have hfun : F.of.obj.toFunctor = G.of.obj.toFunctor :=
    Functor.ext (fun X => (hobj F X).trans (hobj G X).symm) fun X Y f => PointedSkel.hom_ext (by
      simp [hmap, key])
  have hε := F.of.property.1.1
  have hμ := F.of.property.1.2
  have hε' := G.of.property.1.1
  have hμ' := G.of.property.1.2
  obtain ⟨⟨⟨F₀, iF⟩, hF⟩⟩ := F
  obtain ⟨⟨⟨G₀, iG⟩, hG⟩⟩ := G
  change F₀ = G₀ at hfun
  subst hfun
  obtain rfl : iF = iG := by
    refine Functor.LaxMonoidal.ext (PointedSkel.hom_ext ?_) ?_
    · exact (@iso_val _ _ _ hε).trans (@iso_val _ _ _ hε').symm
    · funext X Y
      exact PointedSkel.hom_ext ((@iso_val _ _ _ (hμ X Y)).trans (@iso_val _ _ _ (hμ' X Y)).symm)
  rfl

end TwoLines

section FourLines

open TensorCat

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The lines of `ℤˣ × ℤˣ` over three scalars, with the braiding of scalar `1`. -/
@[instance_reducible]
def fourLinesBraided : BraidedCategory (PointedSkel (ZMod 3) (ℤˣ × ℤˣ)) :=
  PointedSkel.braidedOfBichar (fun _ _ => 1) (fun _ _ _ => (mul_one 1).symm)
    (fun _ _ _ => (mul_one 1).symm)

attribute [local instance] fourLinesBraided

/-- The identity functor of the four lines. -/
def twisted : PointedSkel (ZMod 3) (ℤˣ × ℤˣ) ⥤ PointedSkel (ZMod 3) (ℤˣ × ℤˣ) :=
  PointedSkel.mapFunctor (ZMod 3) id

/-- The tensor structure on the identity whose scalars are the signs of the toric code. -/
instance : twisted.LaxMonoidal where
  ε := 𝟙 _
  μ X Y := (PointedSkel.scalarIso (X := twisted.obj X ⊗ twisted.obj Y) (Y := twisted.obj (X ⊗ Y))
    rfl (PointedSkel.toricBichar (ZMod 3) X.as Y.as)).hom
  μ_natural_left {X Y} f Z := PointedSkel.hom_ext (by
    show f.1 * (PointedSkel.toricBichar (ZMod 3) Y.as Z.as : (ZMod 3)ˣ) =
      (PointedSkel.toricBichar (ZMod 3) X.as Z.as : (ZMod 3)ˣ) * f.1
    by_cases h : X.as = Y.as
    · rw [h, mul_comm]
    · rw [PointedSkel.val_eq_zero f h, zero_mul, mul_zero])
  μ_natural_right {X Y} Z f := PointedSkel.hom_ext (by
    show f.1 * (PointedSkel.toricBichar (ZMod 3) Z.as Y.as : (ZMod 3)ˣ) =
      (PointedSkel.toricBichar (ZMod 3) Z.as X.as : (ZMod 3)ˣ) * f.1
    by_cases h : X.as = Y.as
    · rw [h, mul_comm]
    · rw [PointedSkel.val_eq_zero f h, zero_mul, mul_zero])
  associativity X Y Z := PointedSkel.hom_ext (by
    show ((PointedSkel.toricBichar (ZMod 3) X.as Y.as : (ZMod 3)ˣ) : ZMod 3) *
        (((PointedSkel.toricBichar (ZMod 3) (X.as * Y.as) Z.as : (ZMod 3)ˣ) : ZMod 3) * 1) =
      1 * (((PointedSkel.toricBichar (ZMod 3) Y.as Z.as : (ZMod 3)ˣ) : ZMod 3) *
        (PointedSkel.toricBichar (ZMod 3) X.as (Y.as * Z.as) : (ZMod 3)ˣ))
    rw [PointedSkel.toricBichar_mul_left, PointedSkel.toricBichar_mul_right, Units.val_mul,
      Units.val_mul]
    ring)
  left_unitality X := PointedSkel.hom_ext (by
    show (1 : ZMod 3) = 1 * (((PointedSkel.toricBichar (ZMod 3) 1 X.as : (ZMod 3)ˣ) : ZMod 3) * 1)
    rw [show PointedSkel.toricBichar (ZMod 3) 1 X.as = 1 from mul_left_cancel (a := PointedSkel.toricBichar (ZMod 3) 1 X.as)
      (by rw [← PointedSkel.toricBichar_mul_left, one_mul, mul_one]), Units.val_one, one_mul,
      one_mul])
  right_unitality X := PointedSkel.hom_ext (by
    show (1 : ZMod 3) = 1 * (((PointedSkel.toricBichar (ZMod 3) X.as 1 : (ZMod 3)ˣ) : ZMod 3) * 1)
    rw [show PointedSkel.toricBichar (ZMod 3) X.as 1 = 1 from mul_left_cancel (a := PointedSkel.toricBichar (ZMod 3) X.as 1)
      (by rw [← PointedSkel.toricBichar_mul_right, one_mul, mul_one]), Units.val_one, one_mul,
      one_mul])

/-- It is a linear monoidal autoequivalence. -/
theorem twisted_isEquivalence :
    LaxMonoidalFunctor.isStrong _ (LaxMonoidalFunctor.of twisted) ∧
      LaxMonoidalFunctor.isLinear (ZMod 3) _ (LaxMonoidalFunctor.of twisted) ∧
        twisted.IsEquivalence :=
  ⟨⟨inferInstanceAs (IsIso (𝟙 _)), fun X Y => inferInstanceAs (IsIso (PointedSkel.scalarIso
      (X := twisted.obj X ⊗ twisted.obj Y) (Y := twisted.obj (X ⊗ Y)) rfl
        (PointedSkel.toricBichar (ZMod 3) X.as Y.as)).hom)⟩,
    ⟨inferInstanceAs (PointedSkel.mapFunctor (ZMod 3) id).Additive,
      inferInstanceAs ((PointedSkel.mapFunctor (ZMod 3) id).Linear (ZMod 3))⟩,
    PointedSkel.mapFunctor_isEquivalence id Function.bijective_id⟩

/-- **Non-example.**  It does not respect the braiding, so it is no object. -/
theorem not_exists_obj_eq_twisted :
    ¬ ∃ G : BraidedAutGroupoid (ZMod 3) (PointedSkel (ZMod 3) (ℤˣ × ℤˣ)),
      G.of.obj = LaxMonoidalFunctor.of twisted := by
  rintro ⟨G, hG⟩
  have hp := G.of.property
  rw [hG] at hp
  have h : ((PointedSkel.toricBichar (ZMod 3) (-1, 1) (1, -1) : (ZMod 3)ˣ) : ZMod 3) * 1 =
      1 * ((PointedSkel.toricBichar (ZMod 3) (1, -1) (-1, 1) : (ZMod 3)ˣ) : ZMod 3) :=
    congrArg Subtype.val (hp.2.2.2 ⟨(-1, 1)⟩ ⟨(1, -1)⟩)
  rw [PointedSkel.toricBichar_e_m, PointedSkel.toricBichar_m_e] at h
  exact absurd h (by decide)

instance {k : Type} [CommRing k] {A : Type} [Finite A] : Finite (PointedSkel k A) :=
  Finite.of_injective PointedSkel.as fun X Y h => by cases X; cases Y; simp_all

instance {k : Type} [CommRing k] [Finite k] {A : Type} (X Y : PointedSkel k A) :
    Finite (X ⟶ Y) :=
  Finite.of_injective (fun f : X ⟶ Y => f.1) fun _ _ h => PointedSkel.hom_ext h

/-- There are finitely many lax monoidal endofunctors of finitely many lines over finitely many
scalars. -/
instance {k : Type} [CommRing k] [Finite k] {A : Type} [Monoid A] [Finite A] :
    Finite (LaxMonoidalFunctor (PointedSkel k A) (PointedSkel k A)) := by
  refine Finite.of_injective (fun F => (F.toFunctor.obj, fun X Y (f : X ⟶ Y) =>
    (F.toFunctor.map f).1, (ε F.toFunctor).1, fun X Y => (μ F.toFunctor X Y).1)) ?_
  rintro ⟨F, iF⟩ ⟨G, iG⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain rfl : F = G := Functor.ext (congrFun h1) fun X Y f => PointedSkel.hom_ext (by
    simpa using congrFun (congrFun (congrFun h2 X) Y) f)
  obtain rfl : iF = iG := Functor.LaxMonoidal.ext (PointedSkel.hom_ext h3)
    (funext fun X => funext fun Y => PointedSkel.hom_ext (congrFun (congrFun h4 X) Y))
  rfl

/-- So there are fewer objects than linear monoidal autoequivalences. -/
theorem natCard_fourLines_lt :
    Nat.card (BraidedAutGroupoid (ZMod 3) (PointedSkel (ZMod 3) (ℤˣ × ℤˣ))) <
      Nat.card { F : LaxMonoidalFunctor (PointedSkel (ZMod 3) (ℤˣ × ℤˣ))
          (PointedSkel (ZMod 3) (ℤˣ × ℤˣ)) //
        LaxMonoidalFunctor.isStrong _ F ∧ LaxMonoidalFunctor.isLinear (ZMod 3) _ F ∧
          F.toFunctor.IsEquivalence } := by
  set f : BraidedAutGroupoid (ZMod 3) (PointedSkel (ZMod 3) (ℤˣ × ℤˣ)) →
      { F : LaxMonoidalFunctor (PointedSkel (ZMod 3) (ℤˣ × ℤˣ))
          (PointedSkel (ZMod 3) (ℤˣ × ℤˣ)) //
        LaxMonoidalFunctor.isStrong _ F ∧ LaxMonoidalFunctor.isLinear (ZMod 3) _ F ∧
          F.toFunctor.IsEquivalence } :=
    fun G => ⟨G.of.obj, G.of.property.1, G.of.property.2.1, G.of.property.2.2.1⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨F, hF⟩⟩ ⟨⟨G, hG⟩⟩ h
    obtain rfl : F = G := congrArg Subtype.val h
    rfl
  have := Finite.of_injective f hinj
  let := Fintype.ofFinite (BraidedAutGroupoid (ZMod 3) (PointedSkel (ZMod 3) (ℤˣ × ℤˣ)))
  let := Fintype.ofFinite { F : LaxMonoidalFunctor (PointedSkel (ZMod 3) (ℤˣ × ℤˣ))
      (PointedSkel (ZMod 3) (ℤˣ × ℤˣ)) //
    LaxMonoidalFunctor.isStrong _ F ∧ LaxMonoidalFunctor.isLinear (ZMod 3) _ F ∧
      F.toFunctor.IsEquivalence }
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem f hinj
    (b := ⟨LaxMonoidalFunctor.of twisted, twisted_isEquivalence⟩) ?_
  rintro ⟨G, hG⟩
  exact not_exists_obj_eq_twisted ⟨G, congrArg Subtype.val hG⟩

end FourLines

end CategoryTheory.BraidedAutGroupSanity

end
