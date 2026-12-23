import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The relative centre of a bimodule category

Let `C` be a monoidal category with a functor `T` from a category `B` to its Drinfeld centre, as
for a tensor category that is central over a braided tensor category `B`, and let `M` be a
`C`-bimodule category on which the objects `T b` act in the same way from both sides. An object of
the relative centre of `M` over `B` is an object of `M` that all objects of `C` pass, where the
objects `T b` pass it in the given way.

## Main definitions

* `Published5.RelativeCentre`: the objects of the relative centre of a bimodule category.
-/

namespace Published5

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable {B : Type*} [Category B] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction C M]
  [TensorCat.BimoduleCategory C C M]

/-- An object of the relative centre of the `C`-bimodule category `M`, for a functor `T` from `B`
to the Drinfeld centre of `C` and isomorphisms `τ_{b,m} : T b ⊙ₗ m ≅ m ⊙ᵣ T b` (the centred
structure of `M`). It is an object `m` of `M` with a half-braiding, isomorphisms
`γ_c : c ⊙ₗ m ≅ m ⊙ᵣ c` that are natural in `c` and compatible with the tensor product of `C`, such
that `γ_{T b} = τ_{b,m}` for every object `b` of `B`. The morphisms between these objects are the
morphisms of `M` that commute with the half-braidings.

See more: bjss-invertible-braided-tensor-categories p.17
See more: hrw-kirby-color-khovanov p.47
See more: R. Laugwitz, The relative monoidal center and tensor products of monoidal categories, Proposition 3.34
Convention: the first source has `M = C`, with `τ_{b,m}` the half-braiding of `T b` with `m`; here `M` is any `C`-bimodule category and `τ` any family of isomorphisms, of which only the values at `m` matter. Compatibility with the unit follows (`RelativeCentre.braiding_unit`). -/
structure RelativeCentre (T : B ⥤ Center C)
    (τ : (b : B) → (m : M) → ((T.obj b).1 ⊙ₗ m ≅ m ⊙ᵣ (T.obj b).1)) where
  /-- The underlying object `m`. -/
  obj : M
  /-- The isomorphisms `γ_c : c ⊙ₗ m ≅ m ⊙ᵣ c`. -/
  braiding (c : C) : c ⊙ₗ obj ≅ obj ⊙ᵣ c
  /-- The isomorphisms are natural. -/
  naturality {c d : C} (f : c ⟶ d) :
    (f ⊵ₗ obj) ≫ (braiding d).hom = (braiding c).hom ≫ (obj ⊴ᵣ f)
  /-- The isomorphism of `c ⊗ d` is that of `d` followed by that of `c`. -/
  tensor (c d : C) : (braiding (c ⊗ d)).hom =
    (αₗ c d obj).hom ≫ (c ⊴ₗ (braiding d).hom) ≫
      (TensorCat.BimoduleCategory.middleAssocIso c obj d).inv ≫ ((braiding c).hom ⊵ᵣ d) ≫
        (αᵣ obj c d).inv
  /-- On the objects `T b` the isomorphism is the given one. -/
  central (b : B) : braiding (T.obj b).1 = τ b obj

variable {T : B ⥤ Center C} {τ : (b : B) → (m : M) → ((T.obj b).1 ⊙ₗ m ≅ m ⊙ᵣ (T.obj b).1)}

/-- The isomorphism of the unit of `C` is given by the unitors of the two actions. -/
theorem RelativeCentre.braiding_unit (x : RelativeCentre T τ) :
    (x.braiding (𝟙_ C)).hom = (λₗ x.obj).hom ≫ (ρᵣ x.obj).inv := by
  have h := x.naturality (λ_ (𝟙_ C)).hom
  rw [x.tensor, MonoidalLeftAction.leftUnitor_actionHom, MonoidalRightAction.actionHom_leftUnitor,
    Category.assoc, MonoidalLeftAction.actionUnitIso_hom_naturality] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, cancel_epi] at h
  have h3 : ((x.braiding (𝟙_ C)).hom ≫ (ρᵣ x.obj).hom) ⊵ᵣ 𝟙_ C = (λₗ x.obj).hom ⊵ᵣ 𝟙_ C := by
    rw [MonoidalRightAction.comp_actionHomLeft,
      ← TensorCat.BimoduleCategory.triangle_left (C := C) (D := C), h, Iso.hom_inv_id_assoc]
  have h4 := MonoidalRightAction.actionUnitIso_hom_naturality (C := C)
    ((x.braiding (𝟙_ C)).hom ≫ (ρᵣ x.obj).hom)
  rw [h3, ← MonoidalRightAction.actionUnitIso_hom_naturality, cancel_epi] at h4
  rw [← h4, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Published5
