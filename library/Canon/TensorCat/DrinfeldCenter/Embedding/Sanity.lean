import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.Lemmas.TensorCat.Pointed
import Canon.Lemmas.TensorCat.ProdBraided

/-!
# Tests for the two embeddings of a braided category into its Drinfeld centre

For a braided monoidal category `C` the tests establish, for `ofBraided C` and for
`ofReverseBraided C`:

* the half-braidings of their values, `c_{X,U}` and `c_{U,Y}⁻¹`, and the braiding of the centre
  between two values, `c_{X,Y}` and `c_{Y,X}⁻¹`;
* that each is full, faithful and injective on objects, with an image closed under
  isomorphisms: an object of the centre lies in the image exactly when its half-braiding is the
  braiding, respectively the inverse braiding, on its underlying object;
* that each is strict monoidal: tensor products and the unit are preserved as objects of the
  centre, and the tensorators are the identities given by these equalities;
* that the two images centralize each other, that each is exactly the centralizer of the
  other in the centre, and hence its own second centralizer;
* that the first is braided, the second is braided for the reversed braiding of `C`, and the
  functor `(X, Y) ↦ (X, c_{X,–}) ⊗ (Y, c_{–,Y}⁻¹)` on `C × C` is braided for the pair of these
  braidings;
* that the two functors agree on an object `X` exactly when `X` is transparent in `C`, so that
  the two images meet in the image of the transparent objects, and that they are equal exactly
  when the braiding of `C` is symmetric.

In the pointed category of the bicharacter `2 ^ (m n)` on the integers the two functors differ
on the object of degree one, whose two images are not even isomorphic, and the unit object with
the half-braiding `3 ^ n` is an object of the centre outside both images.
-/

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v u

section General

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-! ### Values of the half-braidings -/

/-- The half-braiding of the image of `X` under `ofBraided` is the braiding `c_{X,U}`. -/
theorem halfBraiding_ofBraided (X U : C) : halfBraiding ((ofBraided C).obj X) U = β_ X U :=
  rfl

/-- The half-braiding of the image of `Y` under `ofReverseBraided` is the inverse of the
braiding `c_{U,Y}`. -/
theorem halfBraiding_ofReverseBraided (Y U : C) :
    halfBraiding ((ofReverseBraided C).obj Y) U = (β_ U Y).symm :=
  rfl

/-- The functor `ofBraided C` sends a morphism to itself: followed by the forgetful functor of
the centre it is the identity functor of `C`. -/
theorem ofBraided_comp_forget : ofBraided C ⋙ forget C = 𝟭 C :=
  rfl

/-- The functor `ofReverseBraided C` sends a morphism to itself: followed by the forgetful
functor of the centre it is the identity functor of `C`. -/
theorem ofReverseBraided_comp_forget : ofReverseBraided C ⋙ forget C = 𝟭 C :=
  rfl

omit [BraidedCategory C] in
/-- Mathlib's functor from a braided category to its centre, with the braiding `b` of `C` as
an explicit argument. -/
def centerOfBraided (b : BraidedCategory C) : C ⥤ DrinfeldCenter C :=
  @Center.ofBraided C _ _ b

omit [BraidedCategory C] in
/-- The functor `ofBraided C` is Mathlib's functor from a braided category to its centre, for
the braiding of `C`. -/
theorem ofBraided_eq_centerOfBraided (b : BraidedCategory C) :
    ofBraided C = centerOfBraided C b :=
  rfl

/-- The functor `ofReverseBraided C` is Mathlib's functor from a braided category to its
centre, for the category `C` with the reversed braiding. -/
theorem ofReverseBraided_eq_centerOfBraided :
    ofReverseBraided C = centerOfBraided C (reverseBraiding C) :=
  rfl

omit [BraidedCategory C] in
/-- An object of the centre is determined by its underlying object and its half-braiding. -/
theorem eq_mk_of_halfBraiding_eq (Z : DrinfeldCenter C) (b : HalfBraiding ((forget C).obj Z))
    (h : ∀ U : C, halfBraiding Z U = b.β U) : Z = mk ((forget C).obj Z) b := by
  obtain ⟨X, bZ⟩ := Z
  obtain ⟨β, h1, h2⟩ := bZ
  obtain ⟨β', h1', h2'⟩ := b
  have : β = β' := funext h
  subst this
  rfl

/-- An object of the centre is a value of `ofBraided` exactly when its half-braiding is the
braiding of `C` on its underlying object. -/
theorem mem_range_ofBraided_iff (Z : DrinfeldCenter C) :
    Z ∈ Set.range (ofBraided C).obj ↔
      ∀ U : C, halfBraiding Z U = β_ ((forget C).obj Z) U := by
  constructor
  · rintro ⟨X, rfl⟩ U
    exact halfBraiding_ofBraided C X U
  · intro h
    exact ⟨(forget C).obj Z, (eq_mk_of_halfBraiding_eq C Z
      (Sigma.snd (show Center C from (ofBraided C).obj ((forget C).obj Z))) h).symm⟩

/-- An object of the centre is a value of `ofReverseBraided` exactly when its half-braiding is
the inverse braiding of `C` on its underlying object. -/
theorem mem_range_ofReverseBraided_iff (Z : DrinfeldCenter C) :
    Z ∈ Set.range (ofReverseBraided C).obj ↔
      ∀ U : C, halfBraiding Z U = (β_ U ((forget C).obj Z)).symm := by
  constructor
  · rintro ⟨X, rfl⟩ U
    exact halfBraiding_ofReverseBraided C X U
  · intro h
    exact ⟨(forget C).obj Z, (eq_mk_of_halfBraiding_eq C Z
      (Sigma.snd (show Center C from (ofReverseBraided C).obj ((forget C).obj Z))) h).symm⟩

/-! ### Both functors are embeddings with replete image -/

/-- The functor `ofBraided C` is faithful. -/
theorem ofBraided_faithful : (ofBraided C).Faithful where
  map_injective h := congrArg (forget C).map h

/-- The functor `ofBraided C` is full: every morphism of `C` commutes with the braiding. -/
theorem ofBraided_full : (ofBraided C).Full where
  map_surjective g := ⟨(forget C).map g, hom_ext rfl⟩

/-- The functor `ofBraided C` is injective on objects. -/
theorem ofBraided_obj_injective : Function.Injective (ofBraided C).obj := fun _ _ h =>
  congrArg (forget C).obj h

/-- The functor `ofReverseBraided C` is faithful. -/
theorem ofReverseBraided_faithful : (ofReverseBraided C).Faithful where
  map_injective h := congrArg (forget C).map h

/-- The functor `ofReverseBraided C` is full. -/
theorem ofReverseBraided_full : (ofReverseBraided C).Full where
  map_surjective g := ⟨(forget C).map g, hom_ext rfl⟩

/-- The functor `ofReverseBraided C` is injective on objects. -/
theorem ofReverseBraided_obj_injective : Function.Injective (ofReverseBraided C).obj :=
  fun _ _ h => congrArg (forget C).obj h

/-- The image of `ofBraided C` is closed under isomorphisms of the centre: an object
isomorphic to a value is a value. -/
theorem mem_range_ofBraided_of_iso {Z : DrinfeldCenter C} {X : C}
    (e : Z ≅ (ofBraided C).obj X) : Z ∈ Set.range (ofBraided C).obj := by
  rw [mem_range_ofBraided_iff]
  intro U
  apply Iso.ext
  have h1 := halfBraiding_comm e.hom U
  have h2 : (forget C).map e.hom ▷ U ≫ (β_ X U).hom =
      (β_ ((forget C).obj Z) U).hom ≫ U ◁ (forget C).map e.hom :=
    BraidedCategory.braiding_naturality_left _ U
  have h3 : (halfBraiding Z U).hom ≫ U ◁ (forget C).map e.hom =
      (β_ ((forget C).obj Z) U).hom ≫ U ◁ (forget C).map e.hom := by
    rw [← h1, ← h2]
    rfl
  exact (cancel_mono _).mp h3

/-- The image of `ofReverseBraided C` is closed under isomorphisms of the centre. -/
theorem mem_range_ofReverseBraided_of_iso {Z : DrinfeldCenter C} {Y : C}
    (e : Z ≅ (ofReverseBraided C).obj Y) : Z ∈ Set.range (ofReverseBraided C).obj := by
  rw [mem_range_ofReverseBraided_iff]
  intro U
  apply Iso.ext
  have h1 := halfBraiding_comm e.hom U
  have h2 : (forget C).map e.hom ▷ U ≫ (β_ U Y).inv =
      (β_ U ((forget C).obj Z)).inv ≫ U ◁ (forget C).map e.hom :=
    BraidedCategory.braiding_inv_naturality_left _ U
  have h3 : (halfBraiding Z U).hom ≫ U ◁ (forget C).map e.hom =
      (β_ U ((forget C).obj Z)).inv ≫ U ◁ (forget C).map e.hom := by
    rw [← h1, ← h2]
    rfl
  exact (cancel_mono _).mp h3

/-! ### Both functors are strict monoidal -/

/-- The functor `ofBraided C` preserves tensor products as objects of the centre: by the
hexagon identity the half-braiding of a tensor product in the centre is the braiding of `C`. -/
theorem ofBraided_obj_tensor (X Y : C) :
    (ofBraided C).obj X ⊗ (ofBraided C).obj Y = (ofBraided C).obj (X ⊗ Y) := by
  refine eq_mk_of_halfBraiding_eq C ((ofBraided C).obj X ⊗ (ofBraided C).obj Y)
    (Sigma.snd (show Center C from (ofBraided C).obj (X ⊗ Y))) fun U => Iso.ext ?_
  rw [halfBraiding_tensorObj]
  change (α_ X Y U).hom ≫ X ◁ (β_ Y U).hom ≫ (α_ X U Y).inv ≫ (β_ X U).hom ▷ Y ≫
    (α_ U X Y).hom = (β_ (X ⊗ Y) U).hom
  simp

/-- The functor `ofBraided C` preserves the unit object. -/
theorem ofBraided_obj_unit : (ofBraided C).obj (𝟙_ C) = 𝟙_ (DrinfeldCenter C) := by
  symm
  refine eq_mk_of_halfBraiding_eq C (𝟙_ (DrinfeldCenter C))
    (Sigma.snd (show Center C from (ofBraided C).obj (𝟙_ C))) fun U => Iso.ext ?_
  rw [halfBraiding_unit]
  change (λ_ U).hom ≫ (ρ_ U).inv = (β_ (𝟙_ C) U).hom
  simp

/-- The tensorator of `ofBraided C` is the identity. -/
theorem μ_ofBraided (X Y : C) :
    μ (ofBraided C) X Y = eqToHom (ofBraided_obj_tensor C X Y) := by
  apply hom_ext
  rw [eqToHom_map]
  rfl

/-- The unit comparison of `ofBraided C` is the identity. -/
theorem ε_ofBraided : ε (ofBraided C) = eqToHom (ofBraided_obj_unit C).symm := by
  apply hom_ext
  rw [eqToHom_map]
  rfl

/-- The functor `ofReverseBraided C` preserves tensor products as objects of the centre. -/
theorem ofReverseBraided_obj_tensor (X Y : C) :
    (ofReverseBraided C).obj X ⊗ (ofReverseBraided C).obj Y =
      (ofReverseBraided C).obj (X ⊗ Y) := by
  refine eq_mk_of_halfBraiding_eq C ((ofReverseBraided C).obj X ⊗ (ofReverseBraided C).obj Y)
    (Sigma.snd (show Center C from (ofReverseBraided C).obj (X ⊗ Y))) fun U => Iso.ext ?_
  rw [halfBraiding_tensorObj]
  change (α_ X Y U).hom ≫ X ◁ (β_ U Y).inv ≫ (α_ X U Y).inv ≫ (β_ U X).inv ▷ Y ≫
    (α_ U X Y).hom = (β_ U (X ⊗ Y)).inv
  simp

/-- The functor `ofReverseBraided C` preserves the unit object. -/
theorem ofReverseBraided_obj_unit :
    (ofReverseBraided C).obj (𝟙_ C) = 𝟙_ (DrinfeldCenter C) := by
  symm
  refine eq_mk_of_halfBraiding_eq C (𝟙_ (DrinfeldCenter C))
    (Sigma.snd (show Center C from (ofReverseBraided C).obj (𝟙_ C))) fun U => Iso.ext ?_
  rw [halfBraiding_unit]
  change (λ_ U).hom ≫ (ρ_ U).inv = (β_ U (𝟙_ C)).inv
  simp

/-- The tensorator of `ofReverseBraided C` is the identity. -/
theorem μ_ofReverseBraided (X Y : C) :
    μ (ofReverseBraided C) X Y = eqToHom (ofReverseBraided_obj_tensor C X Y) := by
  apply hom_ext
  rw [eqToHom_map]
  rfl

/-- The unit comparison of `ofReverseBraided C` is the identity. -/
theorem ε_ofReverseBraided :
    ε (ofReverseBraided C) = eqToHom (ofReverseBraided_obj_unit C).symm := by
  apply hom_ext
  rw [eqToHom_map]
  rfl

/-! ### Braidings between the values -/

/-- The braiding of the centre between two values of `ofBraided` is the braiding of `C`. -/
theorem braiding_ofBraided (X Y : C) :
    (β_ ((ofBraided C).obj X) ((ofBraided C).obj Y)).hom =
      eqToHom (ofBraided_obj_tensor C X Y) ≫ (ofBraided C).map (β_ X Y).hom ≫
        eqToHom (ofBraided_obj_tensor C Y X).symm := by
  apply hom_ext
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)

/-- The braiding of the centre between two values of `ofReverseBraided`, at `X` and `Y`, is
the inverse of the braiding of `C` at `Y` and `X`: the reversed braiding of `C`. -/
theorem braiding_ofReverseBraided (X Y : C) :
    (β_ ((ofReverseBraided C).obj X) ((ofReverseBraided C).obj Y)).hom =
      eqToHom (ofReverseBraided_obj_tensor C X Y) ≫ (ofReverseBraided C).map (β_ Y X).inv ≫
        eqToHom (ofReverseBraided_obj_tensor C Y X).symm := by
  apply hom_ext
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)

/-- The double braiding of a value of `ofBraided` with a value of `ofReverseBraided` is the
identity. -/
theorem braiding_ofBraided_ofReverseBraided (X Y : C) :
    (β_ ((ofBraided C).obj X) ((ofReverseBraided C).obj Y)).hom ≫
      (β_ ((ofReverseBraided C).obj Y) ((ofBraided C).obj X)).hom = 𝟙 _ :=
  hom_ext (β_ X Y).hom_inv_id

/-- The double braiding of a value of `ofReverseBraided` with a value of `ofBraided` is the
identity. -/
theorem braiding_ofReverseBraided_ofBraided (X Y : C) :
    (β_ ((ofReverseBraided C).obj Y) ((ofBraided C).obj X)).hom ≫
      (β_ ((ofBraided C).obj X) ((ofReverseBraided C).obj Y)).hom = 𝟙 _ :=
  hom_ext (β_ X Y).inv_hom_id

/-- The objects of the centre whose double braiding with every value of `ofBraided` is the
identity are exactly the values of `ofReverseBraided`. -/
theorem centralize_ofBraided_iff (Z : DrinfeldCenter C) :
    (∀ X : C, (β_ ((ofBraided C).obj X) Z).hom ≫ (β_ Z ((ofBraided C).obj X)).hom = 𝟙 _) ↔
      Z ∈ Set.range (ofReverseBraided C).obj := by
  constructor
  · intro h
    rw [mem_range_ofReverseBraided_iff]
    intro U
    apply Iso.ext
    have h1 : (β_ U ((forget C).obj Z)).hom ≫ (halfBraiding Z U).hom = 𝟙 _ :=
      congrArg (forget C).map (h U)
    change (halfBraiding Z U).hom = (β_ U ((forget C).obj Z)).inv
    rw [← Category.comp_id (β_ U ((forget C).obj Z)).inv, ← h1, Iso.inv_hom_id_assoc]
  · rintro ⟨Y, rfl⟩ X
    exact braiding_ofBraided_ofReverseBraided C X Y

/-- The objects of the centre whose double braiding with every value of `ofReverseBraided` is
the identity are exactly the values of `ofBraided`. -/
theorem centralize_ofReverseBraided_iff (Z : DrinfeldCenter C) :
    (∀ Y : C, (β_ ((ofReverseBraided C).obj Y) Z).hom ≫
        (β_ Z ((ofReverseBraided C).obj Y)).hom = 𝟙 _) ↔
      Z ∈ Set.range (ofBraided C).obj := by
  constructor
  · intro h
    rw [mem_range_ofBraided_iff]
    intro U
    apply Iso.ext
    have h1 : (β_ ((forget C).obj Z) U).inv ≫ (halfBraiding Z U).hom = 𝟙 _ :=
      congrArg (forget C).map (h U)
    rw [← Category.comp_id (β_ ((forget C).obj Z) U).hom, ← h1, Iso.hom_inv_id_assoc]
  · rintro ⟨X, rfl⟩ Y
    exact braiding_ofReverseBraided_ofBraided C X Y

/-- The image of `ofBraided` is its own second centralizer: an object of the centre is a value
of `ofBraided` exactly when its double braiding is the identity with every object of the centre
whose double braiding with all values of `ofBraided` is the identity. -/
theorem mem_range_ofBraided_iff_centralize (Z : DrinfeldCenter C) :
    Z ∈ Set.range (ofBraided C).obj ↔
      ∀ W : DrinfeldCenter C,
        (∀ X : C, (β_ ((ofBraided C).obj X) W).hom ≫ (β_ W ((ofBraided C).obj X)).hom = 𝟙 _) →
          (β_ W Z).hom ≫ (β_ Z W).hom = 𝟙 _ := by
  constructor
  · rintro ⟨X, rfl⟩ W hW
    have h2 : (β_ W ((ofBraided C).obj X)).hom = (β_ ((ofBraided C).obj X) W).inv := by
      rw [← Category.id_comp (β_ W ((ofBraided C).obj X)).hom,
        ← Iso.inv_hom_id (β_ ((ofBraided C).obj X) W), Category.assoc, hW X, Category.comp_id]
    rw [h2, Iso.inv_hom_id]
  · intro h
    rw [← centralize_ofReverseBraided_iff]
    intro Y
    exact h _ fun X => braiding_ofBraided_ofReverseBraided C X Y

/-- The image of `ofReverseBraided` is its own second centralizer. -/
theorem mem_range_ofReverseBraided_iff_centralize (Z : DrinfeldCenter C) :
    Z ∈ Set.range (ofReverseBraided C).obj ↔
      ∀ W : DrinfeldCenter C,
        (∀ Y : C, (β_ ((ofReverseBraided C).obj Y) W).hom ≫
            (β_ W ((ofReverseBraided C).obj Y)).hom = 𝟙 _) →
          (β_ W Z).hom ≫ (β_ Z W).hom = 𝟙 _ := by
  constructor
  · rintro ⟨Y, rfl⟩ W hW
    have h2 : (β_ W ((ofReverseBraided C).obj Y)).hom =
        (β_ ((ofReverseBraided C).obj Y) W).inv := by
      rw [← Category.id_comp (β_ W ((ofReverseBraided C).obj Y)).hom,
        ← Iso.inv_hom_id (β_ ((ofReverseBraided C).obj Y) W), Category.assoc, hW Y,
        Category.comp_id]
    rw [h2, Iso.inv_hom_id]
  · intro h
    rw [← centralize_ofBraided_iff]
    intro X
    exact h _ fun Y => braiding_ofReverseBraided_ofBraided C X Y

/-! ### The two functors are braided, and so is their product -/

/-- The functor `ofBraided C` is braided: its tensorator intertwines the image of the braiding
of `C` with the braiding of the centre. -/
theorem μ_ofBraided_comp_map_braiding (X Y : C) :
    μ (ofBraided C) X Y ≫ (ofBraided C).map (β_ X Y).hom =
      (β_ ((ofBraided C).obj X) ((ofBraided C).obj Y)).hom ≫ μ (ofBraided C) Y X := by
  rw [braiding_ofBraided, μ_ofBraided, μ_ofBraided, Category.assoc, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- With the structure of a braided functor declared on it, `ofBraided C` sends the braiding
of `C` to the braiding of the centre between its two tensorators: Mathlib's form of the law. -/
theorem map_braiding_ofBraided (X Y : C) :
    (ofBraided C).map (β_ X Y).hom =
      Functor.OplaxMonoidal.δ (ofBraided C) X Y ≫
        (β_ ((ofBraided C).obj X) ((ofBraided C).obj Y)).hom ≫ μ (ofBraided C) Y X :=
  Functor.map_braiding (ofBraided C) X Y

/-- The functor `ofReverseBraided C` is braided for the reversed braiding of `C`: its
tensorator intertwines the image of `c_{Y,X}⁻¹` with the braiding of the centre. -/
theorem μ_ofReverseBraided_comp_map_braiding (X Y : C) :
    μ (ofReverseBraided C) X Y ≫ (ofReverseBraided C).map (β_ Y X).inv =
      (β_ ((ofReverseBraided C).obj X) ((ofReverseBraided C).obj Y)).hom ≫
        μ (ofReverseBraided C) Y X := by
  rw [braiding_ofReverseBraided, μ_ofReverseBraided, μ_ofReverseBraided, Category.assoc,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The functor `(X, Y) ↦ (X, c_{X,–}) ⊗ (Y, c_{–,Y}⁻¹)` from `C × C` to the centre is braided
when the first factor carries the braiding of `C` and the second the reversed braiding: its
tensorator intertwines the image of the pair `(c_{X,X'}, c_{Y',Y}⁻¹)` with the braiding of the
centre.  The two structures of a braided functor used are the ones declared with the two
functors. -/
theorem μ_prod_comp_map_braiding (X X' Y Y' : C) :
    μ ((ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C)) (X, Y) (X', Y') ≫
        ((ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C)).map
          (Prod.mkHom (β_ X X').hom (β_ Y' Y).inv) =
      (β_ (((ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C)).obj (X, Y))
          (((ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C)).obj
            (X', Y'))).hom ≫
        μ ((ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C)) (X', Y') (X, Y) :=
  (@prod_comp_tensor_braiding_iff C _ _ C _ _ (DrinfeldCenter C) _ _ _ (reverseBraiding C) _
    (ofBraided C) (ofReverseBraided C) (ofBraidedBraided C) (ofReverseBraidedBundle C).2).mpr
    (braiding_ofBraided_ofReverseBraided C) X X' Y Y'

/-! ### Where the two functors agree -/

/-- The two images of an object `X` are isomorphic in the centre exactly when `X` is
transparent: its double braiding with every object of `C` is the identity. -/
theorem nonempty_iso_ofBraided_ofReverseBraided_iff (X : C) :
    Nonempty ((ofBraided C).obj X ≅ (ofReverseBraided C).obj X) ↔
      ∀ U : C, (β_ X U).hom ≫ (β_ U X).hom = 𝟙 (X ⊗ U) := by
  constructor
  · rintro ⟨e⟩ U
    have h1 : (forget C).map e.hom ▷ U ≫ (β_ U X).inv =
        (β_ X U).hom ≫ U ◁ (forget C).map e.hom := halfBraiding_comm e.hom U
    have h2 : (forget C).map e.hom ▷ U ≫ (β_ U X).inv =
        (β_ U X).inv ≫ U ◁ (forget C).map e.hom :=
      BraidedCategory.braiding_inv_naturality_left _ U
    have hf : IsIso (U ◁ (forget C).map e.hom) := inferInstance
    have h3 : (β_ X U).hom = (β_ U X).inv :=
      (@cancel_mono _ _ _ _ _ (U ◁ (forget C).map e.hom) (@IsIso.mono_of_iso _ _ _ _ _ hf)
        _ _).mp (h1.symm.trans h2)
    rw [h3, Iso.inv_hom_id]
  · intro h
    have h1 : (ofBraided C).obj X ∈ Set.range (ofReverseBraided C).obj := by
      rw [mem_range_ofReverseBraided_iff]
      intro U
      apply Iso.ext
      change (β_ X U).hom = (β_ U X).inv
      rw [← Category.id_comp (β_ U X).inv, ← h U, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    obtain ⟨Y, hY⟩ := h1
    obtain rfl : Y = X := congrArg (forget C).obj hY
    exact ⟨eqToIso hY.symm⟩

/-- The two functors take the same value at an object `X` exactly when `X` is transparent. -/
theorem ofBraided_obj_eq_ofReverseBraided_obj_iff (X : C) :
    (ofBraided C).obj X = (ofReverseBraided C).obj X ↔
      ∀ U : C, (β_ X U).hom ≫ (β_ U X).hom = 𝟙 (X ⊗ U) := by
  rw [← nonempty_iso_ofBraided_ofReverseBraided_iff]
  constructor
  · intro h
    exact ⟨eqToIso h⟩
  · rintro ⟨e⟩
    obtain ⟨Y, hY⟩ := mem_range_ofReverseBraided_of_iso C e
    obtain rfl : Y = X := congrArg (forget C).obj hY
    exact hY.symm

/-- The objects of the centre that are values of both functors are exactly the values of
`ofBraided` at the transparent objects of `C`. -/
theorem mem_range_ofBraided_and_ofReverseBraided_iff (Z : DrinfeldCenter C) :
    Z ∈ Set.range (ofBraided C).obj ∧ Z ∈ Set.range (ofReverseBraided C).obj ↔
      ∃ X : C, (∀ U : C, (β_ X U).hom ≫ (β_ U X).hom = 𝟙 (X ⊗ U)) ∧
        (ofBraided C).obj X = Z := by
  constructor
  · rintro ⟨⟨X, rfl⟩, ⟨Y, hY⟩⟩
    obtain rfl : Y = X := congrArg (forget C).obj hY
    exact ⟨Y, (ofBraided_obj_eq_ofReverseBraided_obj_iff C Y).mp hY.symm, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨⟨X, rfl⟩, ⟨X, ((ofBraided_obj_eq_ofReverseBraided_obj_iff C X).mpr hX).symm⟩⟩

/-- The two functors are equal exactly when the braiding of `C` is symmetric. -/
theorem ofReverseBraided_eq_ofBraided_iff :
    ofReverseBraided C = ofBraided C ↔
      ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  constructor
  · intro h X
    exact (ofBraided_obj_eq_ofReverseBraided_obj_iff C X).mp
      (congrArg (fun F => F.obj X) h).symm
  · intro h
    let i : SymmetricCategory C := { symmetry := h }
    rw [ofReverseBraided_eq_centerOfBraided, ofBraided_eq_centerOfBraided]
    exact congrArg (centerOfBraided C) (SymmetricCategory.reverseBraiding_eq C)

end General

section Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] (b : Bicharacter G R)

/-- In the pointed category of a bicharacter `b` the half-braiding of the image of `x` under
`ofBraided`, at `y`, is the scalar `b(x, y)`. -/
theorem scalar_halfBraiding_ofBraided (x y : Pointed b) :
    Pointed.scalar (halfBraiding ((ofBraided (Pointed b)).obj x) y).hom =
      b.toFun x.deg y.deg :=
  rfl

/-- In the pointed category of a bicharacter `b` the half-braiding of the image of `x` under
`ofReverseBraided`, at `y`, is the scalar `b(y, x)⁻¹`. -/
theorem scalar_halfBraiding_ofReverseBraided (x y : Pointed b) :
    Pointed.scalar (halfBraiding ((ofReverseBraided (Pointed b)).obj x) y).hom =
      ((b.toFun y.deg x.deg)⁻¹ : Rˣ) :=
  rfl

/-- In the pointed category of a bicharacter `b` the two functors agree on the object `x`
exactly when `b(x, y) b(y, x) = 1` for all `y`. -/
theorem ofBraided_obj_eq_ofReverseBraided_obj_pointed_iff (x : Pointed b) :
    (ofBraided (Pointed b)).obj x = (ofReverseBraided (Pointed b)).obj x ↔
      ∀ y : G, b.toFun x.deg y * b.toFun y x.deg = 1 := by
  rw [ofBraided_obj_eq_ofReverseBraided_obj_iff]
  constructor
  · intro h y
    have h1 := congrArg Pointed.scalar (h ⟨y⟩)
    rw [Pointed.scalar_comp, Pointed.scalar_braiding_hom, Pointed.scalar_braiding_hom,
      Pointed.scalar_id] at h1
    exact Units.ext h1
  · intro h y
    apply Pointed.hom_ext
    rw [Pointed.scalar_comp, Pointed.scalar_braiding_hom, Pointed.scalar_braiding_hom,
      Pointed.scalar_id, ← Units.val_mul, h y.deg, Units.val_one]

end Pointed

section PowTwo

/-- The bicharacter `b(m, n) = 2 ^ (m n)` on the integers, with values in the nonzero rational
numbers.  It is not symmetric up to inverse: `b(1, 1) * b(1, 1) = 4`. -/
def powTwo : Bicharacter ℤ ℚ where
  toFun m n := Units.mk0 (2 : ℚ) two_ne_zero ^ (m * n)
  map_add_left x y z := by rw [add_mul, zpow_add]
  map_add_right x y z := by rw [mul_add, zpow_add]

/-- The value of the bicharacter `powTwo` at `(1, 1)` is `2`. -/
theorem powTwo_one_one : ((powTwo.toFun 1 1 : ℚˣ) : ℚ) = 2 := by
  simp [powTwo]

/-- For the bicharacter `powTwo` the half-braiding of the image under `ofBraided` of the
object of degree one, at that object, is the scalar `2`. -/
theorem scalar_halfBraiding_ofBraided_powTwo :
    Pointed.scalar (halfBraiding ((ofBraided (Pointed powTwo)).obj ⟨1⟩) ⟨1⟩).hom = 2 := by
  rw [scalar_halfBraiding_ofBraided, powTwo_one_one]

/-- For the bicharacter `powTwo` the half-braiding of the image under `ofReverseBraided` of
the object of degree one, at that object, is the scalar `1 / 2`. -/
theorem scalar_halfBraiding_ofReverseBraided_powTwo :
    Pointed.scalar (halfBraiding ((ofReverseBraided (Pointed powTwo)).obj ⟨1⟩) ⟨1⟩).hom =
      2⁻¹ := by
  rw [scalar_halfBraiding_ofReverseBraided, Units.val_inv_eq_inv_val, powTwo_one_one]

/-- For the bicharacter `powTwo` the two images of the object of degree one are not isomorphic
in the centre. -/
theorem isEmpty_iso_ofBraided_ofReverseBraided_powTwo :
    IsEmpty ((ofBraided (Pointed powTwo)).obj ⟨1⟩ ≅
      (ofReverseBraided (Pointed powTwo)).obj ⟨1⟩) := by
  refine ⟨fun e => ?_⟩
  have h := (nonempty_iso_ofBraided_ofReverseBraided_iff (Pointed powTwo) ⟨1⟩).mp ⟨e⟩ ⟨1⟩
  have h1 := congrArg Pointed.scalar h
  rw [Pointed.scalar_comp, Pointed.scalar_braiding_hom, Pointed.scalar_id] at h1
  change ((powTwo.toFun 1 1 : ℚˣ) : ℚ) * ((powTwo.toFun 1 1 : ℚˣ) : ℚ) = 1 at h1
  rw [powTwo_one_one] at h1
  norm_num at h1

/-- For the bicharacter `powTwo` the two functors are different. -/
theorem ofReverseBraided_ne_ofBraided_powTwo :
    ofReverseBraided (Pointed powTwo) ≠ ofBraided (Pointed powTwo) := by
  intro h
  exact isEmpty_iso_ofBraided_ofReverseBraided_powTwo.false
    (eqToIso (congrArg (fun F => F.obj (⟨1⟩ : Pointed powTwo)) h).symm)

/-- The unit object of the pointed category of `powTwo` with the half-braiding whose value at
the object of degree `n` is the scalar `3 ^ n`. -/
def unitPowThree : DrinfeldCenter (Pointed powTwo) :=
  mk (𝟙_ (Pointed powTwo))
    { β := fun U => Pointed.isoOfUnit (Units.mk0 (3 : ℚ) three_ne_zero ^ U.deg)
        (by simp [add_comm])
      monoidal := fun U U' => Pointed.hom_ext (by
        simp [zpow_add])
      naturality := fun {U U'} f => Pointed.hom_ext (by
        by_cases h : U.deg = U'.deg
        · simp [h, mul_comm]
        · simp [Pointed.scalar_eq_zero f h]) }

/-- The object `unitPowThree` of the centre is not a value of `ofBraided`. -/
theorem unitPowThree_not_mem_range_ofBraided :
    unitPowThree ∉ Set.range (ofBraided (Pointed powTwo)).obj := by
  intro h
  have h1 := (mem_range_ofBraided_iff (Pointed powTwo) unitPowThree).mp h ⟨1⟩
  have h2 := congrArg (fun e => Pointed.scalar e.hom) h1
  change ((Units.mk0 (3 : ℚ) three_ne_zero ^ (1 : ℤ) : ℚˣ) : ℚ) =
    ((powTwo.toFun 0 1 : ℚˣ) : ℚ) at h2
  rw [Pointed.Bicharacter.zero_left powTwo 1] at h2
  norm_num at h2

/-- The object `unitPowThree` of the centre is not a value of `ofReverseBraided`. -/
theorem unitPowThree_not_mem_range_ofReverseBraided :
    unitPowThree ∉ Set.range (ofReverseBraided (Pointed powTwo)).obj := by
  intro h
  have h1 := (mem_range_ofReverseBraided_iff (Pointed powTwo) unitPowThree).mp h ⟨1⟩
  have h2 := congrArg (fun e => Pointed.scalar e.hom) h1
  change ((Units.mk0 (3 : ℚ) three_ne_zero ^ (1 : ℤ) : ℚˣ) : ℚ) =
    (((powTwo.toFun 1 0)⁻¹ : ℚˣ) : ℚ) at h2
  rw [Pointed.Bicharacter.zero_right powTwo 1] at h2
  norm_num at h2

/-- The object `unitPowThree` is not isomorphic to any value of `ofBraided`: the functor is
not essentially surjective for the bicharacter `powTwo`. -/
theorem not_essImage_ofBraided_unitPowThree :
    ¬ (ofBraided (Pointed powTwo)).essImage unitPowThree := by
  rintro ⟨x, ⟨e⟩⟩
  exact unitPowThree_not_mem_range_ofBraided (mem_range_ofBraided_of_iso _ e.symm)

/-- The object `unitPowThree` is not isomorphic to any value of `ofReverseBraided`. -/
theorem not_essImage_ofReverseBraided_unitPowThree :
    ¬ (ofReverseBraided (Pointed powTwo)).essImage unitPowThree := by
  rintro ⟨x, ⟨e⟩⟩
  exact unitPowThree_not_mem_range_ofReverseBraided
    (mem_range_ofReverseBraided_of_iso _ e.symm)

end PowTwo

end DrinfeldCenter

end TensorCat
