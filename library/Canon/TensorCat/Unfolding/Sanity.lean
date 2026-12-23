/-
Tests for the unfolded 2-category of a multifusion category.
-/
import Canon.TensorCat.Unfolding
import Canon.TensorCat.ComponentBicategory.Sanity
import Canon.TensorCat.MultifusionComponent.Sanity
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.PairUnitComponent
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Simples
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Tests for the unfolded 2-category of a multifusion category

* The structure: the 1-morphisms from `i` to `j` are the objects of the component category
  `D_{i,j}`, the 2-morphisms are the morphisms of `D`, the composite of `X : i ⟶ j` and
  `Y : j ⟶ l` is `Y ⊗ X`, the identity 1-morphism of `i` is `I_i`, and the associativity and
  unit constraints are those of `D`.
* The 1-morphisms: a simple object `X` of `D` is a 1-morphism from `i` to `j` exactly when
  `X ⊗ I_i ≅ X ≅ I_j ⊗ X`; the endomorphisms of `i` are the objects of the diagonal component
  category of `I_i`; every simple object is a 1-morphism between two objects.
* The objects: they are the idempotents of the components of the unit object, finitely many;
  the identity 1-morphism of `i` is a simple object of `D` and an image of the idempotent of
  `i`, and the unit object of `D` is the direct sum of the identity 1-morphisms; the chosen
  image `I_i` is unique up to an isomorphism, the categories of 1-morphisms do not depend on
  it and the isomorphism carries the unit constraints of one choice to those of the other; a
  non-zero object of `D` is a 1-morphism between at most one pair of objects.
* The linear structure: the categories of 1-morphisms are linear over `k` as full
  subcategories of `D`, with finite dimensional spaces of 2-morphisms, the composition of
  1-morphisms is bilinear on 2-morphisms, and every 1-morphism is a direct sum of finitely many
  simple objects of `D` that are 1-morphisms between the same two objects.
* Duals are adjoints: a duality in `D` between two 1-morphisms in opposite directions is an
  adjunction, and every 1-morphism has a left and a right adjoint.
* When the endomorphisms of the unit object are the scalars, as in a fusion category, the
  unfolded 2-category has one object, and every object of `D` is an endomorphism of it.
* Over an algebraically closed field the unfolded 2-category has the objects and the
  1-morphisms of the bicategory of the multitensor category `D`,
  `TensorCat.multitensorBicategory`: the objects of both are the primitive idempotents of the
  endomorphisms of the unit object, and the same objects of `D` are 1-morphisms between them.
* Examples: finite dimensional vector spaces, the vector spaces graded by the group with two
  elements, and the representations of this group, give one object with all objects as
  endomorphisms; the vector spaces graded by a finite group `G` give one object whose
  endomorphisms `δ_g` compose by the multiplication of `G`, `δ_g` followed by `δ_h` being
  `δ_{hg}`, which for a group that is not commutative is not `δ_{gh}`; pairs of finite
  dimensional vector spaces give two different objects, the idempotents `(1, 0)` and `(0, 1)`,
  the endomorphisms of each are the pairs that are zero at the other index, and the
  1-morphisms between the two are zero.
-/

namespace TensorCat

namespace UnfoldingSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Bicategory

universe w v u

section Structure

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsMultifusion k D] {i j l m : Unfolding k D}

/-- The 1-morphisms from `i` to `j` are objects of the component category `D_{i,j}`: the
component `I_j` acts from the left and `I_i` from the right. -/
theorem hom_property (f : i ⟶ j) : componentCategory k j.component i.component f.obj :=
  f.property

/-- Every object of the component category `D_{i,j}` is a 1-morphism from `i` to `j`. -/
theorem exists_hom_obj_eq {X : D} (h : componentCategory k j.component i.component X) :
    ∃ f : i ⟶ j, f.obj = X :=
  ⟨⟨X, h⟩, rfl⟩

/-- The 2-morphisms are the morphisms of `D`. -/
theorem bijective_hom (f g : i ⟶ j) :
    Function.Bijective fun η : f ⟶ g => (η.hom : f.obj ⟶ g.obj) :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun φ => ⟨ObjectProperty.homMk φ, rfl⟩⟩

/-- The composition of 2-morphisms is the composition of `D`. -/
theorem comp_hom {f g h : i ⟶ j} (η : f ⟶ g) (θ : g ⟶ h) : (η ≫ θ).hom = η.hom ≫ θ.hom :=
  rfl

/-- The identity 1-morphism of `i` is the component `I_i`. -/
theorem id_obj (i : Unfolding k D) : (𝟙 i : i ⟶ i).obj = i.component.obj :=
  rfl

/-- The composite of `X : i ⟶ j` and `Y : j ⟶ l` is `Y ⊗ X`. -/
theorem comp_obj (f : i ⟶ j) (g : j ⟶ l) : (f ≫ g).obj = g.obj ⊗ f.obj :=
  rfl

/-- Composition with a 1-morphism on the left is the tensor product with it on the right. -/
theorem whiskerLeft_hom (f : i ⟶ j) {g h : j ⟶ l} (η : g ⟶ h) : (f ◁ η).hom = η.hom ▷ f.obj :=
  rfl

/-- Composition with a 1-morphism on the right is the tensor product with it on the left. -/
theorem whiskerRight_hom {f g : i ⟶ j} (η : f ⟶ g) (h : j ⟶ l) :
    (η ▷ h).hom = h.obj ◁ η.hom :=
  rfl

/-- The associativity constraint of `(X, Y, Z)` is the inverse of the associativity
constraint of `(Z, Y, X)` in `D`. -/
theorem associator_hom_hom (f : i ⟶ j) (g : j ⟶ l) (h : l ⟶ m) :
    (Bicategory.associator f g h).hom.hom =
      (MonoidalCategory.associator h.obj g.obj f.obj).inv :=
  rfl

/-- The left unit constraint of `X : i ⟶ j` is the inclusion of `I_i` into the unit object of
`D` followed by the right unit constraint of `D`. -/
theorem leftUnitor_hom_hom (f : i ⟶ j) :
    (Bicategory.leftUnitor f).hom.hom =
      f.obj ◁ i.component.ι ≫ (MonoidalCategory.rightUnitor f.obj).hom :=
  rfl

/-- The right unit constraint of `X : i ⟶ j` is the inclusion of `I_j` into the unit object of
`D` followed by the left unit constraint of `D`. -/
theorem rightUnitor_hom_hom (f : i ⟶ j) :
    (Bicategory.rightUnitor f).hom.hom =
      j.component.ι ▷ f.obj ≫ (MonoidalCategory.leftUnitor f.obj).hom :=
  rfl

end Structure

section Objects

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsMultifusion k D]

/-- The chosen component of an index has the idempotent of the index. -/
theorem component_idem (i : Unfolding k D) : i.component.idem = i.1 :=
  i.2.choose_spec

/-- Two objects of the unfolded 2-category with the same idempotent are equal. -/
theorem eq_iff_idem_eq (i j : Unfolding k D) : i = j ↔ i.1 = j.1 :=
  Subtype.ext_iff

/-- The idempotent of every component of the unit object is an object of the unfolded
2-category. -/
theorem exists_idem_eq (c : UnitComponent D) : ∃ i : Unfolding k D, i.1 = c.idem :=
  ⟨⟨c.idem, c, rfl⟩, rfl⟩

/-- The unfolded 2-category has finitely many objects. -/
theorem finite : Finite (Unfolding k D) := by
  obtain ⟨n, c, -, -, hall⟩ := exists_fin_unitComponent k (C := D)
  refine Finite.of_surjective (fun a : Fin n => (⟨(c a).idem, c a, rfl⟩ : Unfolding k D))
    fun i => ?_
  obtain ⟨d, hd⟩ := i.2
  obtain ⟨a, ha⟩ := hall d
  exact ⟨a, Subtype.ext (ha.trans hd)⟩

/-- The identity 1-morphism of every object is a simple object of `D`. -/
theorem simple_id_obj (i : Unfolding k D) : Simple (𝟙 i : i ⟶ i).obj :=
  i.component.simple_obj k

/-- The identity 1-morphism of `i` is an image of the idempotent of `i`: a projection of the
unit object of `D` onto it followed by an inclusion of it into the unit object is the
idempotent, and the inclusion followed by the projection is the identity. -/
theorem exists_id_obj_image (i : Unfolding k D) :
    ∃ (π : 𝟙_ D ⟶ (𝟙 i : i ⟶ i).obj) (ι : (𝟙 i : i ⟶ i).obj ⟶ 𝟙_ D),
      π ≫ ι = i.1 ∧ ι ≫ π = 𝟙 _ :=
  ⟨i.component.π, i.component.ι, i.component.π_comp_ι.trans (component_idem k i),
    i.component.ι_comp_π⟩

/-- The unit object of `D` is the direct sum of the identity 1-morphisms `I_i` of the objects of
the unfolded 2-category, which are finitely many: the objects are listed without repetition by
a finite family, and the unit object of `D` is the point of a direct sum bicone of the identity
1-morphisms of the family. -/
theorem exists_bicone_id_obj :
    ∃ (n : ℕ) (e : Fin n → Unfolding k D), Function.Bijective e ∧
      ∃ b : Bicone fun a => (𝟙 (e a) : e a ⟶ e a).obj, b.pt = 𝟙_ D ∧ Nonempty b.IsBilimit := by
  obtain ⟨n, c, horth, hsum, hall⟩ := exists_fin_unitComponent k (C := D)
  let e : Fin n → Unfolding k D := fun a => ⟨(c a).idem, c a, rfl⟩
  have hidem : ∀ a, (e a).component.idem = (c a).idem := fun a => component_idem k (e a)
  have hinj : Function.Injective fun a => (e a).component.idem := fun a b hab => by
    by_contra hne
    have hab' : (e a).component.idem = (e b).component.idem := hab
    have h0 := horth a b hne
    rw [← hidem a, ← hidem b, ← hab', (e a).component.idem_comp_idem] at h0
    exact (e a).component.idem_ne_zero h0
  refine ⟨n, e, ⟨fun a b hab => hinj (congrArg (fun i : Unfolding k D => i.component.idem) hab),
    fun i => ?_⟩, UnitComponentSanity.unitBicone (fun a => (e a).component) hinj, rfl,
    UnitComponentSanity.nonempty_isBilimit_unitBicone _ hinj ?_⟩
  · obtain ⟨d, hd⟩ := i.2
    obtain ⟨a, ha⟩ := hall d
    exact ⟨a, Subtype.ext (ha.trans hd)⟩
  · rw [← hsum]
    exact Finset.sum_congr rfl fun a _ => hidem a

/-- The chosen image `I_i` is unique: every component with the idempotent of `i` is isomorphic
to it, by an isomorphism that commutes with the inclusions and the projections. -/
theorem exists_iso_component (i : Unfolding k D) (c : UnitComponent D) (h : c.idem = i.1) :
    ∃ e : c.obj ≅ i.component.obj, e.hom ≫ i.component.ι = c.ι ∧ c.π ≫ e.hom = i.component.π :=
  UnitComponentSanity.exists_iso_of_idem_eq c i.component (h.trans (component_idem k i).symm)

/-- The category of 1-morphisms from `i` to `j` does not depend on the chosen images: it is
the component category of any two components with the idempotents of `j` and `i`. -/
theorem componentCategory_component_eq (i j : Unfolding k D) (c d : UnitComponent D)
    (hc : c.idem = j.1) (hd : d.idem = i.1) :
    componentCategory k j.component i.component = componentCategory k c d :=
  MultifusionComponentSanity.componentCategory_congr k ((component_idem k j).trans hc.symm)
    ((component_idem k i).trans hd.symm)

/-- The categories of 1-morphisms do not depend on the chosen images: for any components `c`
and `d` of the unit object with the idempotents of `j` and of `i`, the objects of `D` that are
1-morphisms from `i` to `j` are exactly the objects of the component category of `c` and `d`. -/
theorem exists_hom_obj_eq_iff_of_idem (i j : Unfolding k D) (c d : UnitComponent D)
    (hc : c.idem = j.1) (hd : d.idem = i.1) (X : D) :
    (∃ f : i ⟶ j, f.obj = X) ↔ componentCategory k c d X := by
  rw [← componentCategory_component_eq k i j c d hc hd]
  exact ⟨fun ⟨f, hf⟩ => hf ▸ hom_property f, fun h => exists_hom_obj_eq h⟩

/-- The unit constraints do not depend on the chosen images: for every component `c` with the
idempotent of `i`, the object of `c` is isomorphic to the identity 1-morphism of `i` by an
isomorphism that carries the unit constraints built from the inclusion of `c` into the unit
object of `D` to the unit constraints of the unfolded 2-category. The composition and the
associativity constraints do not involve the images, so another choice of the images gives
the same objects and categories of 1-morphisms, with isomorphic identity 1-morphisms and the
corresponding unit constraints. -/
theorem exists_iso_id_obj_leftUnitor_rightUnitor (i : Unfolding k D) (c : UnitComponent D)
    (h : c.idem = i.1) :
    ∃ e : c.obj ≅ (𝟙 i : i ⟶ i).obj,
      (∀ (j : Unfolding k D) (f : i ⟶ j),
        f.obj ◁ e.hom ≫ (Bicategory.leftUnitor f).hom.hom =
          f.obj ◁ c.ι ≫ (MonoidalCategory.rightUnitor f.obj).hom) ∧
      ∀ (j : Unfolding k D) (f : j ⟶ i),
        e.hom ▷ f.obj ≫ (Bicategory.rightUnitor f).hom.hom =
          c.ι ▷ f.obj ≫ (MonoidalCategory.leftUnitor f.obj).hom := by
  obtain ⟨e, he, -⟩ := exists_iso_component k i c h
  refine ⟨e, fun j f => ?_, fun j f => ?_⟩
  · rw [leftUnitor_hom_hom, ← MonoidalCategory.whiskerLeft_comp_assoc, he]
  · rw [rightUnitor_hom_hom, ← MonoidalCategory.comp_whiskerRight_assoc, he]

/-- When the endomorphisms of the unit object are the scalars, as in a fusion category, the
unfolded 2-category has at most one object. -/
theorem subsingleton_of_bijective (hb : Function.Bijective fun a : k => a • 𝟙 (𝟙_ D)) :
    Subsingleton (Unfolding k D) :=
  ⟨fun i j => Subtype.ext (by
    rw [← component_idem k i, ← component_idem k j,
      UnitComponentSanity.idem_eq_id_of_bijective k hb i.component,
      UnitComponentSanity.idem_eq_id_of_bijective k hb j.component])⟩

/-- When the endomorphisms of the unit object are the scalars, the unfolded 2-category has an
object. -/
theorem nonempty_of_bijective (hb : Function.Bijective fun a : k => a • 𝟙 (𝟙_ D)) :
    Nonempty (Unfolding k D) :=
  ⟨⟨𝟙 _, UnitComponentSanity.unit k hb, rfl⟩⟩

/-- When the endomorphisms of the unit object are the scalars, every object of `D` is a
1-morphism of the unfolded 2-category: the category of endomorphisms of its object is `D`. -/
theorem exists_hom_obj_eq_of_bijective (hb : Function.Bijective fun a : k => a • 𝟙 (𝟙_ D))
    (i j : Unfolding k D) (X : D) : ∃ f : i ⟶ j, f.obj = X := by
  refine ⟨⟨X, ?_⟩, rfl⟩
  rw [MultifusionComponentSanity.componentCategory_iff_componentSubcategory,
    UnitComponentSanity.idem_eq_id_of_bijective k hb,
    UnitComponentSanity.idem_eq_id_of_bijective k hb]
  exact ComponentSanity.mem_id_id X

end Objects

section Morphisms

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsMultifusion k D]

/-- A simple object `X` of `D` is a 1-morphism from `i` to `j` exactly when
`X ⊗ I_i ≅ X ≅ I_j ⊗ X`. -/
theorem exists_hom_obj_eq_iff_of_simple (i j : Unfolding k D) (X : D) [Simple X] :
    (∃ f : i ⟶ j, f.obj = X) ↔
      Nonempty (X ⊗ i.component.obj ≅ X) ∧ Nonempty (j.component.obj ⊗ X ≅ X) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨MultifusionComponentSanity.nonempty_tensor_iso_right k f.property,
      MultifusionComponentSanity.nonempty_tensor_iso_left k f.property⟩
  · rintro ⟨⟨e1⟩, ⟨e2⟩⟩
    exact ⟨⟨X, (MultifusionComponentSanity.componentCategory_simple_iff k _ _ X).2
      ⟨fun hz => Simple.not_isZero X (hz.of_iso e2.symm),
        fun hz => Simple.not_isZero X (hz.of_iso e1.symm)⟩⟩, rfl⟩

/-- The endomorphisms of `i` are the objects of the diagonal component category of `I_i`. -/
theorem exists_end_obj_eq_iff (i : Unfolding k D) (X : D) :
    (∃ f : i ⟶ i, f.obj = X) ↔ i.component.diagonal X := by
  rw [← MultifusionComponentSanity.componentCategory_self_eq_diagonal k]
  exact ⟨fun ⟨f, hf⟩ => hf ▸ f.property, fun h => ⟨⟨X, h⟩, rfl⟩⟩

/-- Every simple object of `D` is a 1-morphism between two objects of the unfolded
2-category. -/
theorem exists_hom_obj_eq_of_simple (X : D) [Simple X] :
    ∃ (i j : Unfolding k D) (f : i ⟶ j), f.obj = X := by
  obtain ⟨c, d, h⟩ := MultifusionComponentSanity.exists_componentCategory_of_simple k X
  obtain ⟨i, hi⟩ := exists_idem_eq k d
  obtain ⟨j, hj⟩ := exists_idem_eq k c
  exact ⟨i, j, ⟨X, (componentCategory_component_eq k i j c d hj.symm hi.symm).symm ▸ h⟩, rfl⟩

/-- A non-zero object of `D` is a 1-morphism between at most one pair of objects of the
unfolded 2-category: the categories of 1-morphisms of different pairs have only zero objects
of `D` in common. -/
theorem eq_and_eq_of_hom_obj_eq {i j i' j' : Unfolding k D} (f : i ⟶ j) (g : i' ⟶ j')
    (h : f.obj = g.obj) (hf : ¬ IsZero f.obj) : i = i' ∧ j = j' := by
  obtain ⟨hj, hi⟩ := MultifusionComponentSanity.idem_eq_of_componentCategory k hf f.property
    (h ▸ g.property)
  exact ⟨Subtype.ext (by rw [← component_idem k i, ← component_idem k i', hi]),
    Subtype.ext (by rw [← component_idem k j, ← component_idem k j', hj])⟩

end Morphisms

section Linear

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsMultifusion k D] {i j l : Unfolding k D}

/-- The category of 1-morphisms from `i` to `j` is preadditive, as a full subcategory of
`D`. -/
instance homPreadditive (i j : Unfolding k D) : Preadditive (i ⟶ j) :=
  Preadditive.fullSubcategory _

/-- The category of 1-morphisms from `i` to `j` is linear over `k`, as a full subcategory of
`D`. -/
instance homLinear (i j : Unfolding k D) : Linear k (i ⟶ j) :=
  Linear.fullSubcategory _

/-- The sum of two 2-morphisms is their sum in `D`. -/
theorem add_hom {f g : i ⟶ j} (η θ : f ⟶ g) : (η + θ).hom = η.hom + θ.hom :=
  rfl

/-- The multiple of a 2-morphism by a scalar is its multiple in `D`. -/
theorem smul_hom {f g : i ⟶ j} (a : k) (η : f ⟶ g) : (a • η).hom = a • η.hom :=
  rfl

/-- The composition of 1-morphisms is additive in the 2-morphisms of the second factor. -/
theorem whiskerLeft_add (f : i ⟶ j) {g h : j ⟶ l} (η θ : g ⟶ h) :
    f ◁ (η + θ) = f ◁ η + f ◁ θ :=
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  ObjectProperty.hom_ext _ (MonoidalPreadditive.add_whiskerRight (X := f.obj) η.hom θ.hom)

/-- The composition of 1-morphisms is additive in the 2-morphisms of the first factor. -/
theorem add_whiskerRight {f g : i ⟶ j} (η θ : f ⟶ g) (h : j ⟶ l) :
    (η + θ) ▷ h = η ▷ h + θ ▷ h :=
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  ObjectProperty.hom_ext _ (MonoidalPreadditive.whiskerLeft_add (X := h.obj) η.hom θ.hom)

/-- The composition of 1-morphisms is linear in the 2-morphisms of the second factor. -/
theorem whiskerLeft_smul (f : i ⟶ j) {g h : j ⟶ l} (a : k) (η : g ⟶ h) :
    f ◁ (a • η) = a • f ◁ η :=
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  ObjectProperty.hom_ext _ (MonoidalLinear.smul_whiskerRight (R := k) (X := f.obj) a η.hom)

/-- The composition of 1-morphisms is linear in the 2-morphisms of the first factor. -/
theorem smul_whiskerRight {f g : i ⟶ j} (a : k) (η : f ⟶ g) (h : j ⟶ l) :
    (a • η) ▷ h = a • η ▷ h :=
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  ObjectProperty.hom_ext _ (MonoidalLinear.whiskerLeft_smul (R := k) (X := h.obj) a η.hom)

/-- The categories of 1-morphisms are semisimple: every 1-morphism from `i` to `j` is a direct
sum in `D` of finitely many simple objects, each of which is a 1-morphism from `i` to `j`. -/
theorem exists_bicone_simple_hom (f : i ⟶ j) :
    ∃ (n : ℕ) (S : Fin n → (i ⟶ j)) (b : Bicone fun a => (S a).obj),
      (∀ a, Simple (S a).obj) ∧ Nonempty b.IsBilimit ∧ Nonempty (f.obj ≅ b.pt) := by
  obtain ⟨n, S, b, hS, hb, e⟩ :=
    (MultifusionComponentSanity.componentCategory_iff_exists_bicone k _ _ f.obj).1 f.property
  exact ⟨n, fun a => ⟨S a, have := (hS a).1
    (MultifusionComponentSanity.componentCategory_simple_iff k _ _ (S a)).2 (hS a).2⟩,
    b, fun a => (hS a).1, hb, e⟩

/-- The spaces of 2-morphisms are finite dimensional over `k`. -/
theorem finite_hom (f g : i ⟶ j) : Module.Finite k (f ⟶ g) := by
  have := IsLocallyFinite.finite_hom (k := k) f.obj g.obj
  exact Module.Finite.of_injective
    ({ toFun := fun η => η.hom, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      (f ⟶ g) →ₗ[k] (f.obj ⟶ g.obj))
    fun _ _ h => ObjectProperty.hom_ext _ h

end Linear

section Adjoints

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsMultifusion k D] {i j : Unfolding k D}

/-- A duality in `D` between two 1-morphisms in opposite directions is an adjunction in the
unfolded 2-category: if `(Y, X)` is an exact pairing in `D`, for `X : i ⟶ j` and `Y : j ⟶ i`,
then `X` is left adjoint to `Y`, with unit `I_i ⟶ 𝟙 ⟶ Y ⊗ X` and counit
`X ⊗ Y ⟶ 𝟙 ⟶ I_j`. -/
theorem nonempty_adjunction (f : i ⟶ j) (g : j ⟶ i) [ExactPairing g.obj f.obj] :
    Nonempty (Bicategory.Adjunction f g) := by
  refine ⟨{ unit := ObjectProperty.homMk (i.component.ι ≫ η_ g.obj f.obj)
            counit := ObjectProperty.homMk (ε_ g.obj f.obj ≫ j.component.π)
            left_triangle := ?_
            right_triangle := ?_ }⟩
  · simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom]
    apply ObjectProperty.hom_ext
    change f.obj ◁ (i.component.ι ≫ η_ g.obj f.obj) ≫
        ((α_ f.obj g.obj f.obj).inv ≫ (f.obj ⊗ g.obj) ◁ 𝟙 f.obj) ≫
          (ε_ g.obj f.obj ≫ j.component.π) ▷ f.obj =
      (f.obj ◁ i.component.ι ≫ (ρ_ f.obj).hom) ≫ (λ_ f.obj).inv ≫ j.component.π ▷ f.obj
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc,
      ExactPairing.coevaluation_evaluation_assoc]
  · simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      Iso.symm_hom]
    apply ObjectProperty.hom_ext
    change (i.component.ι ≫ η_ g.obj f.obj) ▷ g.obj ≫
        ((g.obj ⊗ f.obj) ◁ 𝟙 g.obj ≫ (α_ g.obj f.obj g.obj).hom) ≫
          g.obj ◁ (ε_ g.obj f.obj ≫ j.component.π) =
      (i.component.ι ▷ g.obj ≫ (λ_ g.obj).hom) ≫ (ρ_ g.obj).inv ≫ g.obj ◁ j.component.π
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      ExactPairing.evaluation_coevaluation_assoc]

variable (k)

/-- Every 1-morphism of the unfolded 2-category has a right adjoint: a left dual in `D`. -/
theorem exists_rightAdjoint (f : i ⟶ j) :
    ∃ g : j ⟶ i, Nonempty (Bicategory.Adjunction f g) := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := D)
  exact ⟨⟨ᘁ(f.obj), MultifusionComponentSanity.componentCategory_leftDual k f.obj f.property⟩,
    nonempty_adjunction f _⟩

/-- Every 1-morphism of the unfolded 2-category has a left adjoint: a right dual in `D`. -/
theorem exists_leftAdjoint (f : i ⟶ j) :
    ∃ g : j ⟶ i, Nonempty (Bicategory.Adjunction g f) := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := D)
  exact ⟨⟨(f.obj)ᘁ, MultifusionComponentSanity.componentCategory_rightDual k f.obj f.property⟩,
    nonempty_adjunction _ f⟩

end Adjoints

section Fusion

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsFusion k D]

/-- The unfolded 2-category of a fusion category has at most one object. -/
theorem subsingleton_of_isFusion : Subsingleton (Unfolding k D) :=
  subsingleton_of_bijective k (IsFusion.unit_end (k := k) (C := D))

/-- The unfolded 2-category of a fusion category has an object. -/
theorem nonempty_of_isFusion : Nonempty (Unfolding k D) :=
  nonempty_of_bijective k (IsFusion.unit_end (k := k) (C := D))

/-- Every object of a fusion category `D` is an endomorphism of the object of its unfolded
2-category: the category of endomorphisms of this object is `D`. -/
theorem exists_hom_obj_eq_of_isFusion (i j : Unfolding k D) (X : D) : ∃ f : i ⟶ j, f.obj = X :=
  exists_hom_obj_eq_of_bijective k (IsFusion.unit_end (k := k) (C := D)) i j X

end Fusion

section Multitensor

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsMultifusion k D]

/-- The objects of the unfolded 2-category are the primitive idempotents of the ring of
endomorphisms of the unit object: an endomorphism of the unit object is the idempotent of an
object exactly when it is a primitive idempotent. These are the objects of the bicategory of
the multitensor category `D`. -/
theorem exists_eq_iff_isPrimitiveIdempotentElem (p : End (𝟙_ D)) :
    (∃ i : Unfolding k D, i.1 = p) ↔ IsPrimitiveIdempotentElem p := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [← component_idem k i]
    exact UnitComponentSanity.isPrimitiveIdempotentElem_idem i.component
  · intro hp
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := D)
    subst ha
    exact ⟨(⟨p, UnitComponentSanity.ofPrimitive p hp, rfl⟩ : Unfolding k D), rfl⟩

/-- Over an algebraically closed field the unfolded 2-category has the 1-morphisms of the
bicategory of the multitensor category `D`: for two objects `i` and `j` and the objects `p`
and `q` of that bicategory with the same idempotents, an object of `D` is a 1-morphism from
`i` to `j` exactly when it is a 1-morphism from `p` to `q`. Both compose `X` followed by `Y`
to `Y ⊗ X`. -/
theorem exists_hom_obj_eq_iff_exists_homObj_eq [IsAlgClosed k] (i j : Unfolding k D)
    (p q : PrimitiveUnitIdempotent k D) (hp : p.1 = i.1) (hq : q.1 = j.1) (X : D) :
    (∃ f : i ⟶ j, f.obj = X) ↔ ∃ Y : p ⟶ q, PrimitiveUnitIdempotent.homObj Y = X := by
  rw [ComponentBicategorySanity.exists_homObj_eq_iff_mem, hp, hq, ← component_idem k i,
    ← component_idem k j, ← componentCategory_iff_componentSubcategory k]
  exact ⟨fun ⟨f, hf⟩ => hf ▸ hom_property f, fun h => exists_hom_obj_eq h⟩

end Multitensor

section Examples

variable (k : Type) [Field k]

attribute [local instance] fgModuleCat_isMultifusion pairFGModuleCat_isMultifusion

/-- The unfolded 2-category of the category of finite dimensional vector spaces has at most
one object. -/
theorem subsingleton_fgModuleCat : Subsingleton (Unfolding k (FGModuleCat.{0} k)) :=
  subsingleton_of_bijective k (UnitComponentSanity.bijective_smul_id_fgModuleCat k)

/-- The unfolded 2-category of the category of finite dimensional vector spaces has an
object. -/
theorem nonempty_fgModuleCat : Nonempty (Unfolding k (FGModuleCat.{0} k)) :=
  nonempty_of_bijective k (UnitComponentSanity.bijective_smul_id_fgModuleCat k)

/-- Every finite dimensional vector space is an endomorphism of the object of the unfolded
2-category of the category of finite dimensional vector spaces. -/
theorem exists_hom_obj_eq_fgModuleCat (i j : Unfolding k (FGModuleCat.{0} k))
    (X : FGModuleCat.{0} k) : ∃ f : i ⟶ j, f.obj = X :=
  exists_hom_obj_eq_of_bijective k (UnitComponentSanity.bijective_smul_id_fgModuleCat k) i j X

/-- The unfolded 2-category of the category of finite dimensional vector spaces has exactly one
object, and every finite dimensional vector space is a 1-morphism from this object to
itself. -/
theorem existsUnique_fgModuleCat :
    ∃ i : Unfolding k (FGModuleCat.{0} k),
      (∀ j, j = i) ∧ ∀ X : FGModuleCat.{0} k, ∃ f : i ⟶ i, f.obj = X := by
  obtain ⟨i⟩ := nonempty_fgModuleCat k
  exact ⟨i, fun j => (subsingleton_fgModuleCat k).elim j i, exists_hom_obj_eq_fgModuleCat k i i⟩

/-- The finite dimensional rational representations of the group `ℤˣ` with two elements form
a fusion category. -/
theorem isFusion_fdRep_intUnits : IsFusion ℚ (FDRep ℚ ℤˣ) :=
  have : NeZero (Nat.card ℤˣ : ℚ) := ⟨by simp⟩
  fdRep_isFusion ℚ ℤˣ

attribute [local instance] isFusion_fdRep_intUnits

/-- The unfolded 2-category of the fusion category of finite dimensional rational
representations of the group `ℤˣ` with two elements has exactly one object. -/
theorem existsUnique_fdRep_intUnits : ∃ i : Unfolding ℚ (FDRep ℚ ℤˣ), ∀ j, j = i := by
  obtain ⟨i⟩ := nonempty_of_isFusion ℚ (D := FDRep ℚ ℤˣ)
  exact ⟨i, fun j => (subsingleton_of_isFusion ℚ).elim j i⟩

/-- Every finite dimensional rational representation of the group `ℤˣ` with two elements is
an endomorphism of the object of the unfolded 2-category of the category of these
representations. -/
theorem exists_hom_obj_eq_fdRep_intUnits (i j : Unfolding ℚ (FDRep ℚ ℤˣ)) (X : FDRep ℚ ℤˣ) :
    ∃ f : i ⟶ j, f.obj = X :=
  exists_hom_obj_eq_of_isFusion ℚ i j X

/-- The unfolded 2-category of the fusion category `Vec_{ℤ/2}` of vector spaces graded by the
group with two elements has exactly one object, and every object of `Vec_{ℤ/2}` is a
1-morphism from this object to itself: the category of endomorphisms of the object is
`Vec_{ℤ/2}`. -/
theorem existsUnique_vecG_zmodTwo :
    ∃ i : Unfolding k (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
      (∀ j, j = i) ∧
        ∀ X : VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ),
          ∃ f : i ⟶ i, f.obj = X := by
  obtain ⟨i⟩ := nonempty_of_isFusion k
    (D := VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))
  exact ⟨i, fun j => (subsingleton_of_isFusion k).elim j i, exists_hom_obj_eq_of_isFusion k i i⟩

/-- Example, the vector spaces graded by a finite group `G`, with the associativity constraint
of a 3-cocycle `ω`: the unfolded 2-category of the fusion category `Vec_G^ω` has exactly one
object, every one-dimensional object `δ_g` is a 1-morphism from this object to itself, and
these compose by the multiplication of `G` in the order of the tensor product: the composite
of `δ_g` followed by `δ_h` is `δ_h ⊗ δ_g`, that is `δ_{hg}`. -/
theorem vecG_exists_hom_obj_eq_single_and_comp {G : Type} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) :
    (∃ i : Unfolding k (VecG k ω), ∀ j, j = i) ∧
      (∀ (i : Unfolding k (VecG k ω)) (g : G), ∃ f : i ⟶ i, f.obj = VecG.single k ω g) ∧
      ∀ (i : Unfolding k (VecG k ω)) (f f' : i ⟶ i) (g h : G),
        Nonempty (f.obj ≅ VecG.single k ω g) → Nonempty (f'.obj ≅ VecG.single k ω h) →
          Nonempty ((f ≫ f').obj ≅ VecG.single k ω (h * g)) := by
  obtain ⟨i⟩ := nonempty_of_isFusion k (D := VecG k ω)
  refine ⟨⟨i, fun j => (subsingleton_of_isFusion k).elim j i⟩,
    fun i g => exists_hom_obj_eq_of_isFusion k i i _, fun i f f' g h ⟨e⟩ ⟨e'⟩ => ?_⟩
  obtain ⟨e''⟩ := VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω) h g
  exact ⟨(e' ⊗ᵢ e) ≪≫ e''⟩

/-- In the unfolded 2-category of the vector spaces graded by the symmetric group on three
letters the composition of 1-morphisms is not commutative: for the transpositions `a = (0 1)`
and `b = (1 2)` the composite of `δ_a` followed by `δ_b` is not isomorphic to the composite
of `δ_b` followed by `δ_a`. -/
theorem vecG_perm_comp_not_iso :
    ∃ (i : Unfolding k
        (VecG k (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ))) (f f' : i ⟶ i),
      IsEmpty ((f ≫ f').obj ≅ (f' ≫ f).obj) := by
  obtain ⟨⟨i, -⟩, hex, hcomp⟩ := vecG_exists_hom_obj_eq_single_and_comp k
    (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ)
  obtain ⟨f, hf⟩ := hex i (Equiv.swap 0 1)
  obtain ⟨f', hf'⟩ := hex i (Equiv.swap 1 2)
  obtain ⟨e₁⟩ := hcomp i f f' _ _ ⟨eqToIso hf⟩ ⟨eqToIso hf'⟩
  obtain ⟨e₂⟩ := hcomp i f' f _ _ ⟨eqToIso hf'⟩ ⟨eqToIso hf⟩
  exact ⟨i, f, f', ⟨fun e => absurd (VecG.single_iso_iff.1 ⟨e₁.symm ≪≫ e ≪≫ e₂⟩) (by decide)⟩⟩

/-- The idempotents `(1, 0)` and `(0, 1)` of the unit object `(k, k)` are objects of the
unfolded 2-category of the category of pairs of finite dimensional vector spaces. -/
theorem exists_idem_eq_pairUnitIdempotent (j : WalkingPair) :
    ∃ i : Unfolding k (Discrete WalkingPair ⥤ FGModuleCat.{0} k), i.1 = pairUnitIdempotent j :=
  exists_idem_eq k (pairUnitComponent k j)

/-- Every object of the unfolded 2-category of the category of pairs of finite dimensional
vector spaces is one of the idempotents `(1, 0)` and `(0, 1)`. -/
theorem exists_eq_pairUnitIdempotent
    (i : Unfolding k (Discrete WalkingPair ⥤ FGModuleCat.{0} k)) :
    ∃ j, i.1 = pairUnitIdempotent j := by
  obtain ⟨j, hj⟩ := TensorCat.exists_idem_eq_pairUnitIdempotent k i.component
  exact ⟨j, (component_idem k i).symm.trans hj⟩

/-- In the unfolded 2-category of the category of pairs of finite dimensional vector spaces
the endomorphisms of the object at the index `j` are the pairs that are zero at the other
index: the endomorphisms of `(1, 0)` are the pairs `(V, 0)`. -/
theorem exists_end_obj_eq_iff_pairs
    (i : Unfolding k (Discrete WalkingPair ⥤ FGModuleCat.{0} k)) (j : WalkingPair)
    (h : i.1 = pairUnitIdempotent j) (X : Discrete WalkingPair ⥤ FGModuleCat.{0} k) :
    (∃ f : i ⟶ i, f.obj = X) ↔ IsZero (X.obj ⟨WalkingPair.swap j⟩) := by
  rw [exists_end_obj_eq_iff, DiagonalComponentSanity.diagonal_iff_componentSubcategory,
    component_idem, h, componentSubcategory_pairUnitIdempotent_iff, and_self]

/-- The unfolded 2-category of the category of pairs of finite dimensional vector spaces has
two different objects. -/
theorem exists_ne_pairs :
    ∃ i j : Unfolding k (Discrete WalkingPair ⥤ FGModuleCat.{0} k), i ≠ j := by
  obtain ⟨c, d, h⟩ := MultifusionComponentSanity.exists_idem_ne_pairs k
  exact ⟨⟨c.idem, c, rfl⟩, ⟨d.idem, d, rfl⟩, fun h' => h (congrArg Subtype.val h')⟩

/-- In the unfolded 2-category of the category of pairs of finite dimensional vector spaces
the 1-morphisms between two different objects are zero objects. -/
theorem isZero_hom_obj_pairs (i j : Unfolding k (Discrete WalkingPair ⥤ FGModuleCat.{0} k))
    (h : i ≠ j) (f : i ⟶ j) : IsZero f.obj :=
  MultifusionComponentSanity.isZero_of_componentCategory_pairs k j.component i.component
    (fun h' => h (Subtype.ext (((component_idem k i).symm.trans h'.symm).trans
      (component_idem k j)))) f.obj f.property

/-- The unfolded 2-category of the category of pairs of finite dimensional vector spaces has
two objects between which every 1-morphism is zero. -/
theorem exists_forall_isZero_hom_obj_pairs :
    ∃ i j : Unfolding k (Discrete WalkingPair ⥤ FGModuleCat.{0} k),
      ∀ f : i ⟶ j, IsZero f.obj := by
  obtain ⟨i, j, h⟩ := exists_ne_pairs k
  exact ⟨i, j, isZero_hom_obj_pairs k i j h⟩

end Examples

end UnfoldingSanity

end TensorCat
