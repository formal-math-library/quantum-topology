/-
Right module categories with a left action through the Drinfeld centre, as bimodule categories.
-/
import Canon.Lemmas.Links3.BraidedMorita.CenterAction
import Canon.TensorCat.Bimodule

/-!
# Left actions through the Drinfeld centre

Let a monoidal category `C` act on `M` from the right. An object `z` of the Drinfeld centre of
`C` acts on `M` by `m ↦ m ⊙ᵣ z`, and its half-braiding makes this functor commute with the
action of `C`. When the left action of a monoidal category `A` on `M` is of this form, for a
monoidal functor `F` from `A` to the centre, `M` is an `A`–`C`-bimodule category.

* `Published3.CentralComparison F M`: isomorphisms `a ⊙ₗ m ≅ m ⊙ᵣ F a`.
* `Published3.CentralComparison.bimoduleCategory`: the bimodule category.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

open Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {C : Type u} [Category.{v} C]
  [MonoidalCategory C]

/-- A comparison of a left action of a monoidal category `A` on a right module category `M` over
`C` with the action of `C` through a monoidal functor `F` from `A` to the Drinfeld centre of `C`:
natural isomorphisms `a ⊙ₗ m ≅ m ⊙ᵣ F a`, compatible with the tensor product and the unit object
of `A`.

See more: standard notion (central functors acting on module categories, as in Davydov–Nikshych, The Picard crossed module of a braided tensor category) -/
structure CentralComparison (F : A ⥤ Center C) [F.Monoidal] (M : Type u) [Category.{v} M]
    [MonoidalLeftAction A M] [MonoidalRightAction C M] where
  /-- The isomorphism `a ⊙ₗ m ≅ m ⊙ᵣ F a`. -/
  iso (a : A) (m : M) : a ⊙ₗ m ≅ m ⊙ᵣ (F.obj a).1
  /-- The isomorphisms are natural in both variables. -/
  naturality {a a' : A} {m m' : M} (f : a ⟶ a') (g : m ⟶ m') :
    (f ⊙ₗₘ g) ≫ (iso a' m').hom = (iso a m).hom ≫ (g ⊙ᵣₘ (F.map f).f)
  /-- The action of `a ⊗ b` on the left is that of `b` followed by that of `a`; on the right the
  half-braiding of `F a` with `F b` puts the factors in this order. -/
  tensor (a b : A) (m : M) :
    (αₗ a b m).hom ≫ a ⊴ₗ (iso b m).hom ≫ (iso a (m ⊙ᵣ (F.obj b).1)).hom =
      (iso (a ⊗ b) m).hom ≫ m ⊴ᵣ (δ F a b ≫ (β_ (F.obj a) (F.obj b)).hom).f ≫
        (αᵣ m (F.obj b).1 (F.obj a).1).hom
  /-- The unit object acts by the unit constraints. -/
  unit (m : M) : (iso (𝟙_ A) m).hom ≫ m ⊴ᵣ (η F).f ≫ (ρᵣ m).hom = (λₗ m).hom

namespace CentralComparison

variable {F : A ⥤ Center C} [F.Monoidal] {M : Type u} [Category.{v} M] [MonoidalLeftAction A M]
  [MonoidalRightAction C M] (κ : CentralComparison F M)

/-- The isomorphisms are natural in the object of `M`. -/
@[reassoc]
theorem actionHomRight_comp_iso (a : A) {m m' : M} (g : m ⟶ m') :
    a ⊴ₗ g ≫ (κ.iso a m').hom = (κ.iso a m).hom ≫ g ⊵ᵣ (F.obj a).1 := by
  have h := κ.naturality (𝟙 a) g
  rw [MonoidalLeftAction.id_actionHom, F.map_id, Center.id_f,
    MonoidalRightAction.actionHom_id] at h
  exact h

/-- The middle associator
`(a ⊙ₗ m) ⊙ᵣ c ≅ (m ⊙ᵣ F a) ⊙ᵣ c ≅ (m ⊙ᵣ c) ⊙ᵣ F a ≅ a ⊙ₗ (m ⊙ᵣ c)` given by the half-braiding
of `F a` with `c`. -/
def middleAssocIso (a : A) (m : M) (c : C) : (a ⊙ₗ m) ⊙ᵣ c ≅ a ⊙ₗ (m ⊙ᵣ c) where
  hom := (κ.iso a m).hom ⊵ᵣ c ≫ (centerActionRight (F.obj a) m c).hom ≫ (κ.iso a (m ⊙ᵣ c)).inv
  inv := (κ.iso a (m ⊙ᵣ c)).hom ≫ (centerActionRight (F.obj a) m c).inv ≫ (κ.iso a m).inv ⊵ᵣ c
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The middle associator, followed by the comparison. -/
@[reassoc]
theorem middleAssocIso_hom_comp_iso (a : A) (m : M) (c : C) :
    (κ.middleAssocIso a m c).hom ≫ (κ.iso a (m ⊙ᵣ c)).hom =
      (κ.iso a m).hom ⊵ᵣ c ≫ (centerActionRight (F.obj a) m c).hom := by
  simp [middleAssocIso]

/-- The `A`–`C`-bimodule category `M` of a left action of `A` that is compared with the right action
of `C` through a functor `F` from `A` to the Drinfeld centre of `C`: the middle associator moves
`F a` past the objects of `C` by its half-braiding. For a braided category `C`, embedded in its
centre, this makes a one-sided module category a bimodule category.

See more: egno-tensor-categories p.227
Convention: the half-braiding of an object `z` of the centre goes from `z ⊗ c` to `c ⊗ z`. -/
@[implicit_reducible]
def bimoduleCategory : BimoduleCategory A C M where
  middleAssocIso := κ.middleAssocIso
  middleAssocIso_hom_naturality {a a' m m' c c'} f g h := by
    have h1 : ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (κ.iso a' m').hom ⊵ᵣ c' =
        (κ.iso a m).hom ⊵ᵣ c ≫ ((g ⊙ᵣₘ (F.map f).f) ⊙ᵣₘ h) := by
      rw [← MonoidalRightAction.actionHom_id, ← MonoidalRightAction.actionHom_comp, κ.naturality,
        ← MonoidalRightAction.actionHom_id, ← MonoidalRightAction.actionHom_comp,
        Category.comp_id, Category.id_comp]
    rw [← cancel_mono (κ.iso a' (m' ⊙ᵣ c')).hom, Category.assoc, Category.assoc, κ.naturality,
      κ.middleAssocIso_hom_comp_iso, κ.middleAssocIso_hom_comp_iso_assoc, reassoc_of% h1,
      BraidedMorita.centerActionRight_naturality]
  pentagon_left a b m c := by
    obtain ⟨t, h1, h2⟩ : ∃ t : (F.obj (a ⊗ b)).1 ⟶ (F.obj b).1 ⊗ (F.obj a).1,
        (∀ m : M, (αₗ a b m).hom ≫ a ⊴ₗ (κ.iso b m).hom ≫ (κ.iso a (m ⊙ᵣ (F.obj b).1)).hom =
          (κ.iso (a ⊗ b) m).hom ≫ m ⊴ᵣ t ≫ (αᵣ m (F.obj b).1 (F.obj a).1).hom) ∧
        (centerActionRight (F.obj (a ⊗ b)) m c).hom ≫ (m ⊙ᵣ c) ⊴ᵣ t ≫
            (αᵣ (m ⊙ᵣ c) (F.obj b).1 (F.obj a).1).hom =
          (m ⊴ᵣ t) ⊵ᵣ c ≫ (αᵣ m (F.obj b).1 (F.obj a).1).hom ⊵ᵣ c ≫
            (centerActionRight (F.obj a) (m ⊙ᵣ (F.obj b).1) c).hom ≫
              (centerActionRight (F.obj b) m c).hom ⊵ᵣ (F.obj a).1 :=
      ⟨(δ F a b ≫ (β_ (F.obj a) (F.obj b)).hom).f, κ.tensor a b,
        BraidedMorita.centerActionRight_map _ _ rfl m c⟩
    have h3 := congrArg (· ⊵ᵣ c) (h1 m)
    simp only [κ.actionHomRight_comp_iso, MonoidalRightAction.comp_actionHomLeft] at h3
    rw [← cancel_mono (a ⊴ₗ (κ.iso b (m ⊙ᵣ c)).hom ≫ (κ.iso a ((m ⊙ᵣ c) ⊙ᵣ (F.obj b).1)).hom)]
    simp only [Category.assoc]
    rw [h1 (m ⊙ᵣ c), κ.middleAssocIso_hom_comp_iso_assoc, h2, ← reassoc_of% h3,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, κ.middleAssocIso_hom_comp_iso,
      κ.actionHomRight_comp_iso, κ.middleAssocIso_hom_comp_iso_assoc,
      MonoidalRightAction.comp_actionHomLeft,
      reassoc_of% (centerActionRight_naturality_left (F.obj a) (κ.iso b m).hom c)]
  pentagon_right a m c d := by
    rw [← cancel_mono (κ.iso a ((m ⊙ᵣ c) ⊙ᵣ d)).hom, Category.assoc, Category.assoc,
      Category.assoc, κ.actionHomRight_comp_iso, κ.middleAssocIso_hom_comp_iso_assoc,
      κ.middleAssocIso_hom_comp_iso, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      κ.middleAssocIso_hom_comp_iso, centerActionRight_associativity]
    simp
  triangle_left m c := by
    obtain ⟨t, h1, h2⟩ : ∃ t : (F.obj (𝟙_ A)).1 ⟶ 𝟙_ C,
        (∀ m : M, (κ.iso (𝟙_ A) m).hom ≫ m ⊴ᵣ t ≫ (ρᵣ m).hom = (λₗ m).hom) ∧
        (centerActionRight (F.obj (𝟙_ A)) m c).hom ≫ (m ⊙ᵣ c) ⊴ᵣ t ≫ (ρᵣ (m ⊙ᵣ c)).hom =
          (m ⊴ᵣ t) ⊵ᵣ c ≫ (ρᵣ m).hom ⊵ᵣ c :=
      ⟨_, κ.unit, BraidedMorita.centerActionRight_map_unit _ _ rfl m c⟩
    rw [← h1 (m ⊙ᵣ c), κ.middleAssocIso_hom_comp_iso_assoc, h2, ← h1 m]
    simp only [MonoidalRightAction.comp_actionHomLeft]
  triangle_right a m := by
    rw [← cancel_mono (κ.iso a m).hom, Category.assoc, κ.actionHomRight_comp_iso,
      κ.middleAssocIso_hom_comp_iso_assoc, ← centerActionRight_unitality]
    simp

end CentralComparison

end Published3
