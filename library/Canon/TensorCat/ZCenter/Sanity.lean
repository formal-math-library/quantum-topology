import Canon.TensorCat.ZCenter
import Canon.TensorCat.DrinfeldCenter
import Canon.Lemmas.TensorCat.Pointed
import Canon.Lemmas.DrinfeldCenter.Dual
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Tests for the centre `Z(C)` by pairs `(Z, γ)`

* The isomorphisms `γ` of an object of the centre are natural and satisfy the hexagon; their
  value at a tensor product is the composite of the values at the factors, and their value at
  the unit object is the composite of the unit constraints.
* Morphisms of the centre are the morphisms of `C` that commute with the isomorphisms `γ`;
  they are determined by their underlying morphisms, and identities and composites are those
  of `C`.
* The unit object with the unit constraints is an object of the centre. In a braided category
  every object `Z` carries the two pairs given by the braiding `X ⊗ Z ≅ Z ⊗ X` and by the
  inverse of the braiding `Z ⊗ X ≅ X ⊗ Z`.
* The centre by pairs is the Drinfeld centre of the library with the isomorphisms inverted:
  the comparison functor is bijective on objects and on morphisms, does not change the
  underlying objects and morphisms, and is part of an equivalence of categories.
* The tensor product of two objects of the centre and the braiding of the centre, in the form
  of the source: `γ'` at `Z` is a morphism of the centre from `(Z, γ) ⊗ (Z', γ')` to
  `(Z', γ') ⊗ (Z, γ)`.
* The pointed category of an abelian group: every element with a character is an object of the
  centre, the scalars of the isomorphisms `γ` of any object form a character, no object has
  the scalar `3` at the object of degree `1` for the group `ℤ/3` and scalars in `ℤ/7`, and a
  morphism between objects with different characters is zero.
* The discrete monoidal category of a monoid: the objects of the centre are the central
  elements, so there is none over a transposition of the symmetric group on three letters.
-/

namespace TensorCat

namespace ZCenterSanity

open CategoryTheory MonoidalCategory ZCenter

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The isomorphisms `γ` of an object of the centre are natural: they commute with the
morphisms `f ⊗ 𝟙 Z` and `𝟙 Z ⊗ f` of a morphism `f` of the monoidal category. -/
theorem whiskerRight_comp_γ_hom (A : ZCenter C) {X Y : C} (f : X ⟶ Y) :
    f ▷ obj A ≫ (γ A Y).hom = (γ A X).hom ≫ obj A ◁ f :=
  A.2.2.1 f

/-- The hexagon of an object of the centre, in the form of the source: moving `Z` to the left
across `Y` and then across `X` is moving it across `X ⊗ Y`. -/
theorem γ_hexagon (A : ZCenter C) (X Y : C) :
    X ◁ (γ A Y).hom ≫ (α_ X (obj A) Y).inv ≫ (γ A X).hom ▷ Y ≫ (α_ (obj A) X Y).hom =
      (α_ X Y (obj A)).inv ≫ (γ A (X ⊗ Y)).hom :=
  A.2.2.2 X Y

/-- The isomorphism `γ` of an object of the centre at a tensor product is the composite of its
isomorphisms at the two factors, the right factor first. -/
theorem γ_tensor_hom (A : ZCenter C) (X Y : C) :
    (γ A (X ⊗ Y)).hom =
      (α_ X Y (obj A)).hom ≫ X ◁ (γ A Y).hom ≫ (α_ X (obj A) Y).inv ≫ (γ A X).hom ▷ Y ≫
        (α_ (obj A) X Y).hom := by
  rw [γ_hexagon A X Y, Iso.hom_inv_id_assoc]

/-- A morphism of the centre commutes with the isomorphisms `γ` of its source and target. -/
theorem γ_hom_comp_whiskerRight {A B : ZCenter C} (g : A ⟶ B) (X : C) :
    (γ A X).hom ≫ hom g ▷ X = X ◁ hom g ≫ (γ B X).hom :=
  g.2 X

/-- A morphism of `C` between the objects of two objects of the centre underlies a morphism of
the centre exactly when it commutes with their isomorphisms `γ`. -/
theorem exists_hom_eq_iff {A B : ZCenter C} (f : obj A ⟶ obj B) :
    (∃ g : A ⟶ B, hom g = f) ↔ ∀ X : C, (γ A X).hom ≫ f ▷ X = X ◁ f ≫ (γ B X).hom :=
  ⟨by rintro ⟨g, rfl⟩ X; exact γ_hom_comp_whiskerRight g X, fun h => ⟨homMk f h, rfl⟩⟩

/-- A morphism of the centre is determined by its underlying morphism. -/
theorem hom_injective (A B : ZCenter C) : Function.Injective fun g : A ⟶ B => hom g :=
  fun _ _ h => Subtype.ext h

/-- The identity of an object of the centre is the identity of its object, and the composite of
two morphisms of the centre is the composite of the underlying morphisms. -/
theorem hom_id_and_hom_comp {A B D : ZCenter C} (g : A ⟶ B) (h : B ⟶ D) :
    hom (𝟙 A) = 𝟙 (obj A) ∧ hom (g ≫ h) = hom g ≫ hom h :=
  ⟨rfl, rfl⟩

/-- In a braided category every object `Z` with the braidings `X ⊗ Z ≅ Z ⊗ X` is an object of
the centre. -/
theorem exists_eq_braiding [BraidedCategory C] (Z : C) :
    ∃ A : ZCenter C, (⟨obj A, γ A⟩ : Σ Z : C, ∀ X : C, X ⊗ Z ≅ Z ⊗ X) =
      ⟨Z, fun X => β_ X Z⟩ :=
  ⟨mk Z (fun X => β_ X Z) (fun f => BraidedCategory.braiding_naturality_left f Z) (fun X Y => by
    rw [← BraidedCategory.hexagon_reverse_assoc, Iso.inv_hom_id, Category.comp_id]), rfl⟩

end General

section Link

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half-braiding, in the form of Mathlib, on the object of an object `(Z, γ)` of the
centre by pairs: the inverses `Z ⊗ X ≅ X ⊗ Z` of the isomorphisms `γ X`. -/
def halfBraiding (A : ZCenter C) : HalfBraiding (obj A) where
  β U := (γ A U).symm
  monoidal U U' := by
    refine Iso.inv_ext ?_
    rw [γ_tensor_hom A U U']
    simp
  naturality {U U'} f := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (whiskerRight_comp_γ_hom A f).symm

/-- The object of the centre by pairs given by an object `Z` and the inverses `X ⊗ Z ≅ Z ⊗ X`
of a half-braiding on `Z`. -/
def ofHalfBraiding (Z : C) (b : HalfBraiding Z) : ZCenter C :=
  mk Z (fun X => (b.β X).symm)
    (fun {X Y} f => by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (b.naturality f).symm)
    (fun X Y => by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, ← cancel_mono (b.β (X ⊗ Y)).hom,
        Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, b.monoidal, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc,
        Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc])

variable (C) in
/-- The comparison functor from the centre by pairs `(Z, γ)` to the Drinfeld centre: it keeps
the object and inverts the isomorphisms `γ`, and it keeps the underlying morphisms. -/
noncomputable def toDrinfeldCenter : ZCenter C ⥤ DrinfeldCenter C where
  obj A := DrinfeldCenter.mk (obj A) (halfBraiding A)
  map {A B} f := DrinfeldCenter.homMk (hom f) fun U => by
    change hom f ▷ U ≫ (γ B U).inv = (γ A U).inv ≫ U ◁ hom f
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact γ_hom_comp_whiskerRight f U
  map_id _ := rfl
  map_comp _ _ := rfl

variable (C) in
/-- The comparison functor from the Drinfeld centre to the centre by pairs `(Z, γ)`: it keeps
the object and inverts the half-braiding, and it keeps the underlying morphisms. -/
noncomputable def ofDrinfeldCenter : DrinfeldCenter C ⥤ ZCenter C where
  obj X := ofHalfBraiding ((DrinfeldCenter.forget C).obj X) (Sigma.snd (show Center C from X))
  map {X Y} f := homMk ((DrinfeldCenter.forget C).map f) fun U => by
    change (DrinfeldCenter.halfBraiding X U).inv ≫ (DrinfeldCenter.forget C).map f ▷ U =
      U ◁ (DrinfeldCenter.forget C).map f ≫ (DrinfeldCenter.halfBraiding Y U).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact DrinfeldCenter.halfBraiding_comm f U
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comparison functor to the Drinfeld centre keeps the object of an object of the centre
by pairs and gives it the half-braiding of the inverses of its isomorphisms. -/
theorem forget_obj_and_halfBraiding_toDrinfeldCenter (A : ZCenter C) (U : C) :
    (DrinfeldCenter.forget C).obj ((toDrinfeldCenter C).obj A) = obj A ∧
      DrinfeldCenter.halfBraiding ((toDrinfeldCenter C).obj A) U = (γ A U).symm :=
  ⟨rfl, rfl⟩

/-- The comparison functor to the Drinfeld centre keeps the underlying morphisms. -/
theorem forget_map_toDrinfeldCenter_map {A B : ZCenter C} (g : A ⟶ B) :
    (DrinfeldCenter.forget C).map ((toDrinfeldCenter C).map g) = hom g :=
  rfl

/-- The comparison functor to the Drinfeld centre is bijective on objects: every object of the
Drinfeld centre comes from exactly one object of the centre by pairs. -/
theorem toDrinfeldCenter_obj_bijective : Function.Bijective (toDrinfeldCenter C).obj :=
  Function.bijective_iff_has_inverse.2 ⟨(ofDrinfeldCenter C).obj, fun _ => rfl, fun _ => rfl⟩

/-- The comparison functor to the Drinfeld centre is bijective on morphisms. -/
theorem toDrinfeldCenter_map_bijective (A B : ZCenter C) :
    Function.Bijective fun g : A ⟶ B => (toDrinfeldCenter C).map g :=
  Function.bijective_iff_has_inverse.2
    ⟨fun g => (ofDrinfeldCenter C).map g, fun _ => rfl, fun _ => rfl⟩

/-- The centre by pairs and the Drinfeld centre are equivalent categories, by an equivalence
whose two functors are the comparison functors. -/
theorem exists_equivalence_functor_eq :
    ∃ e : ZCenter C ≌ DrinfeldCenter C,
      e.functor = toDrinfeldCenter C ∧ e.inverse = ofDrinfeldCenter C :=
  ⟨{ functor := toDrinfeldCenter C
     inverse := ofDrinfeldCenter C
     unitIso := Iso.refl _
     counitIso := Iso.refl _
     functor_unitIso_comp := fun _ => Category.comp_id _ }, rfl, rfl⟩

/-- The unit object with the composites `X ⊗ 𝟙 ≅ X ≅ 𝟙 ⊗ X` of the unit constraints is an
object of the centre. -/
theorem exists_eq_tensorUnit :
    ∃ A : ZCenter C, (⟨obj A, γ A⟩ : Σ Z : C, ∀ X : C, X ⊗ Z ≅ Z ⊗ X) =
      ⟨𝟙_ C, fun X => ρ_ X ≪≫ (λ_ X).symm⟩ :=
  ⟨(ofDrinfeldCenter C).obj (𝟙_ (DrinfeldCenter C)), rfl⟩

/-- The isomorphism `γ` of an object of the centre at the unit object is the composite
`𝟙 ⊗ Z ≅ Z ≅ Z ⊗ 𝟙` of the unit constraints. -/
theorem γ_tensorUnit_hom (A : ZCenter C) :
    (γ A (𝟙_ C)).hom = (λ_ (obj A)).hom ≫ (ρ_ (obj A)).inv := by
  have h : (γ A (𝟙_ C)).inv = (ρ_ (obj A)).hom ≫ (λ_ (obj A)).inv :=
    HalfBraiding.β_tensorUnit_hom_eq (halfBraiding A)
  rw [← cancel_mono (γ A (𝟙_ C)).inv, Iso.hom_inv_id, h]
  simp

/-- In a braided category every object `Z` with the inverses `X ⊗ Z ≅ Z ⊗ X` of the braidings
`Z ⊗ X ≅ X ⊗ Z` is an object of the centre. -/
theorem exists_eq_braiding_symm [BraidedCategory C] (Z : C) :
    ∃ A : ZCenter C, (⟨obj A, γ A⟩ : Σ Z : C, ∀ X : C, X ⊗ Z ≅ Z ⊗ X) =
      ⟨Z, fun X => (β_ Z X).symm⟩ :=
  ⟨(ofDrinfeldCenter C).obj (show DrinfeldCenter C from (Center.ofBraided C).obj Z), rfl⟩

/-- The tensor product of two objects `(Z, γ)` and `(Z', γ')` of the centre: the object
`Z ⊗ Z'`, with the isomorphisms that move `X` first across `Z` by `γ` and then across `Z'` by
`γ'`, is an object of the centre; it is the tensor product of the Drinfeld centre carried over
by the comparison functors. -/
theorem obj_and_γ_tensor (A B : ZCenter C) :
    (⟨obj ((ofDrinfeldCenter C).obj ((toDrinfeldCenter C).obj A ⊗ (toDrinfeldCenter C).obj B)),
        γ ((ofDrinfeldCenter C).obj ((toDrinfeldCenter C).obj A ⊗ (toDrinfeldCenter C).obj B))⟩ :
      Σ Z : C, ∀ X : C, X ⊗ Z ≅ Z ⊗ X) =
      ⟨obj A ⊗ obj B, fun X =>
        (α_ X (obj A) (obj B)).symm ≪≫ whiskerRightIso (γ A X) (obj B) ≪≫
          α_ (obj A) X (obj B) ≪≫ whiskerLeftIso (obj A) (γ B X) ≪≫
            (α_ (obj A) (obj B) X).symm⟩ :=
  congrArg (Sigma.mk (obj A ⊗ obj B)) (funext fun X => Iso.ext (by
    refine (cancel_epi (DrinfeldCenter.halfBraiding
      ((toDrinfeldCenter C).obj A ⊗ (toDrinfeldCenter C).obj B) X).hom).1 ?_
    refine (Iso.hom_inv_id _).trans ?_
    rw [DrinfeldCenter.halfBraiding_tensorObj]
    change 𝟙 _ = ((α_ _ _ _).hom ≫ obj A ◁ (γ B X).inv ≫ (α_ _ _ _).inv ≫
      (γ A X).inv ▷ obj B ≫ (α_ _ _ _).hom) ≫ _
    simp))

/-- The braiding of the centre, in the form of the source: for two objects `(Z, γ)` and
`(Z', γ')` of the centre, the isomorphism `γ'` at `Z` underlies a morphism of the centre from
the tensor product `(Z, γ) ⊗ (Z', γ')` to the tensor product `(Z', γ') ⊗ (Z, γ)`. -/
theorem exists_hom_eq_γ_hom (A B : ZCenter C) :
    ∃ c : (ofDrinfeldCenter C).obj ((toDrinfeldCenter C).obj A ⊗ (toDrinfeldCenter C).obj B) ⟶
        (ofDrinfeldCenter C).obj ((toDrinfeldCenter C).obj B ⊗ (toDrinfeldCenter C).obj A),
      hom c = (γ B (obj A)).hom :=
  ⟨(ofDrinfeldCenter C).map (β_ ((toDrinfeldCenter C).obj B) ((toDrinfeldCenter C).obj A)).inv,
    congrArg Iso.inv (Iso.ext rfl : (DrinfeldCenter.forget C).mapIso
      (β_ ((toDrinfeldCenter C).obj B) ((toDrinfeldCenter C).obj A)) = (γ B (obj A)).symm)⟩

end Link

section PointedCategory

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- In the pointed category of an abelian group, every element `g` with a character `χ` is an
object of the centre: the object of degree `g` whose isomorphism `γ` at an object of degree `u`
is the scalar `χ u`. -/
theorem exists_obj_eq_and_scalar_γ (g : G) (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    ∃ A : ZCenter (Pointed b), obj A = ⟨g⟩ ∧
      ∀ u : Pointed b, Pointed.scalar (γ A u).hom = χ u.deg :=
  ⟨mk ⟨g⟩ (fun u => Pointed.isoOfUnit (χ u.deg) (add_comm _ _))
      (fun {u u'} f => Pointed.hom_ext (by
        by_cases h : u.deg = u'.deg
        · simp only [Pointed.scalar_comp, Pointed.scalar_whiskerLeft,
            Pointed.scalar_whiskerRight, Pointed.scalar_isoOfUnit_hom]
          rw [h, mul_comm]
        · simp [Pointed.scalar_eq_zero f h]))
      (fun u u' => Pointed.hom_ext (by simp [hχ, mul_comm])),
    rfl, fun _ => rfl⟩

/-- The isomorphisms `γ` of an object of the centre of the pointed category are multiplicative:
the scalar at a tensor product is the product of the scalars at the factors. -/
theorem scalar_γ_tensor (A : ZCenter (Pointed b)) (u v : Pointed b) :
    Pointed.scalar (γ A (u ⊗ v)).hom =
      Pointed.scalar (γ A u).hom * Pointed.scalar (γ A v).hom := by
  have h := congrArg Pointed.scalar (γ_hexagon A u v)
  simp only [Pointed.scalar_comp, Pointed.scalar_whiskerLeft, Pointed.scalar_whiskerRight,
    Pointed.scalar_associator_hom, Pointed.scalar_associator_inv, one_mul, mul_one] at h
  rw [← h, mul_comm]

/-- The isomorphism `γ` of an object of the centre of the pointed category at the unit object
is the scalar one. -/
theorem scalar_γ_unit (A : ZCenter (Pointed b)) :
    Pointed.scalar (γ A (𝟙_ (Pointed b))).hom = 1 := by
  rw [γ_tensorUnit_hom, Pointed.scalar_comp, Pointed.scalar_leftUnitor_hom,
    Pointed.scalar_rightUnitor_inv, mul_one]

/-- For the group `ℤ/3` and scalars in `ℤ/7`, no object of the centre of the pointed category
has the scalar `3` as its isomorphism `γ` at the object of degree `1`: the cube of that scalar
is the scalar at an object of degree `0`, and `3` is not a cube root of one. -/
theorem not_exists_scalar_γ_eq_three :
    ¬ ∃ A : ZCenter (Pointed Pointed.bicharThree), Pointed.scalar (γ A ⟨1⟩).hom = 3 := by
  rintro ⟨A, hA⟩
  have h1 := scalar_γ_tensor A ⟨1⟩ (⟨1⟩ ⊗ ⟨1⟩)
  rw [scalar_γ_tensor A ⟨1⟩ ⟨1⟩, hA] at h1
  have h0 : (⟨1⟩ ⊗ (⟨1⟩ ⊗ ⟨1⟩) : Pointed Pointed.bicharThree) = 𝟙_ _ := by
    change (⟨1 + (1 + 1)⟩ : Pointed Pointed.bicharThree) = ⟨0⟩
    exact congrArg Pointed.mk (by decide)
  rw [h0, scalar_γ_unit] at h1
  revert h1
  decide

/-- A morphism of the centre of the pointed category between two objects whose isomorphisms
`γ` differ at some object is zero, when the ring of scalars has no zero divisors. -/
theorem scalar_hom_eq_zero [NoZeroDivisors R] {A B : ZCenter (Pointed b)} (g : A ⟶ B)
    (u : Pointed b) (h : Pointed.scalar (γ A u).hom ≠ Pointed.scalar (γ B u).hom) :
    Pointed.scalar (hom g) = 0 := by
  have e := congrArg Pointed.scalar (γ_hom_comp_whiskerRight g u)
  simp only [Pointed.scalar_comp, Pointed.scalar_whiskerRight, Pointed.scalar_whiskerLeft] at e
  have e' : Pointed.scalar (hom g) *
      (Pointed.scalar (γ A u).hom - Pointed.scalar (γ B u).hom) = 0 := by
    rw [mul_sub, mul_comm, e, sub_self]
  rcases mul_eq_zero.1 e' with h0 | h0
  · exact h0
  · exact absurd (sub_eq_zero.1 h0) h

end PointedCategory

section DiscreteMonoid

/-- In the discrete monoidal category of a monoid, the objects of the centre are the central
elements: there is an object of the centre over an element exactly when the element commutes
with every element of the monoid. -/
theorem exists_obj_as_eq_iff {M : Type u} [Monoid M] (z : M) :
    (∃ A : ZCenter (Discrete M), (obj A).as = z) ↔ ∀ m : M, m * z = z * m := by
  constructor
  · rintro ⟨A, rfl⟩ m
    exact Discrete.eq_of_hom (γ A (Discrete.mk m)).hom
  · intro hz
    exact ⟨mk (Discrete.mk z) (fun X => Discrete.eqToIso (hz X.as))
      (fun _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _), rfl⟩

/-- There is no object of the centre over the transposition of `0` and `1` in the discrete
monoidal category of the symmetric group on three letters. -/
theorem not_exists_obj_as_eq_swap :
    ¬ ∃ A : ZCenter (Discrete (Equiv.Perm (Fin 3))), (obj A).as = Equiv.swap 0 1 := by
  rw [exists_obj_as_eq_iff]
  intro h
  exact absurd (h (Equiv.swap 1 2)) (by decide)

end DiscreteMonoid

end ZCenterSanity

end TensorCat
