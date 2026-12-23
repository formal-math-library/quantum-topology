import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.Lemmas.TensorCat.FiniteModules.VectActionBasic
import Canon.Lemmas.TensorCat.IndiscreteAction
import Canon.Lemmas.TensorCat.PointedAction
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.Bimodule
import Canon.TensorCat.LinearFunctor.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Tests for bimodule categories

* General properties: the middle associator and its inverse are natural in each variable;
  the two pentagons hold for the inverse; the middle associator at a unit object is
  determined by the unit isomorphisms of the actions; a bimodule category structure is
  determined by its middle associator.
* The two triangles follow from naturality and the two pentagons, so a bimodule category
  can be built from a natural family of isomorphisms satisfying the pentagons alone
  (`BimoduleCategory.ofPentagons`).
* The mirror image: a `C`–`D`-bimodule category is a bimodule category over the monoidal
  opposites of `D` and `C`, the two pentagons exchanging their roles.
* The two actions commute: acting on the right by an object of `D` is a module functor for
  the left action of `C`, and acting on the left by an object of `C` is a module functor
  for the right action of `D`.
* Modules over an algebra: for an algebra `A` of `C`, the `A`-module objects of a
  `C`–`D`-bimodule category form a right `D`-module category
  (`BimoduleCategory.modRightAction`). For `C` over itself these are the left `A`-modules in
  `C` with the right action of `C`.
* The linear notion. Douglas, Schommer-Pries and Snyder define bimodule categories between
  linear monoidal categories: the actions are functors `C × M ⥤ M` and `M × D ⥤ M` that are
  right exact and linear in each variable, with associativity and unit constraints and an
  associator `(c ⊗ m) ⊗ d ≅ c ⊗ (m ⊗ d)` (`LinearBimoduleData`). Such a structure is the
  same as a `BimoduleCategory` whose two actions are right exact and linear in each
  variable: the two passages are inverse to each other.
* Examples: a monoidal category over itself, linear when its tensor product is right exact
  and linear in each variable; vector spaces over themselves; the finitely generated
  modules over a finite-dimensional algebra, with finite-dimensional vector spaces acting on
  both sides, to which every finite linear category is equivalent; functors from `M` to
  `N`, with the endofunctors of `M` and of `N` acting by composition, an example that is not
  linear.
* Module functors between left module categories over `C`, with their transformations: the
  module endofunctors of `M` form a monoidal category under composition, and the module
  functors from `M` to `N` form a bimodule category over the module endofunctors of `M` and
  those of `N`, acting by composition (`ModuleFunctor.bimoduleCategory`).
* In a bimodule category the right action of each object of `D` is a module functor for the
  left action of `C`, and the associativity and unit isomorphisms of the right action are
  isomorphisms of module functors: this is what the naturality of the middle associator, the
  two pentagons and the two triangles say.
* Uniqueness over vector spaces: for actions of finite-dimensional vector spaces that are
  right exact and linear in each variable there is at most one bimodule category structure.
* The pointed category of a bicharacter, acted on by itself: its bimodule structures with
  given scalars `ω c m d` of the middle associator are classified by two cocycle conditions,
  one for each pentagon. Bicharacters give examples with a non-trivial middle associator; a
  constant other than `1`, and two families of signs on the integers that satisfy only one
  of the two conditions, are not middle associators.
* Naturality: over the indiscrete monoidal category on the integers, acting trivially, every
  middle associator is trivial, and a family of signs that satisfies the pentagons but is not
  natural is not one.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

universe w v u

section General

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- The inverse of the middle associator is natural in the three variables. -/
theorem BimoduleCategory.middleAssocIso_inv_naturality {c c' : C} {m m' : M} {d d' : D}
    (f : c ⟶ c') (g : m ⟶ m') (h : d ⟶ d') :
    (f ⊙ₗₘ (g ⊙ᵣₘ h)) ≫ (BimoduleCategory.middleAssocIso c' m' d').inv =
      (BimoduleCategory.middleAssocIso c m d).inv ≫ ((f ⊙ₗₘ g) ⊙ᵣₘ h) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
    BimoduleCategory.middleAssocIso_hom_naturality]

/-- The pentagon of the left action, for the inverse of the middle associator. -/
theorem BimoduleCategory.pentagon_left_inv (c c' : C) (m : M) (d : D) :
    (BimoduleCategory.middleAssocIso (c ⊗ c') m d).inv ≫ ((αₗ c c' m).hom ⊵ᵣ d) =
      (αₗ c c' (m ⊙ᵣ d)).hom ≫ (c ⊴ₗ (BimoduleCategory.middleAssocIso c' m d).inv) ≫
        (BimoduleCategory.middleAssocIso c (c' ⊙ₗ m) d).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv,
    ← BimoduleCategory.pentagon_left]
  simp [← MonoidalLeftAction.actionHomRight_comp]

/-- The pentagon of the right action, for the inverse of the middle associator. -/
theorem BimoduleCategory.pentagon_right_inv (c : C) (m : M) (d d' : D) :
    (c ⊴ₗ (αᵣ m d d').hom) ≫ (BimoduleCategory.middleAssocIso c (m ⊙ᵣ d) d').inv ≫
        ((BimoduleCategory.middleAssocIso c m d).inv ⊵ᵣ d') =
      (BimoduleCategory.middleAssocIso c m (d ⊗ d')).inv ≫ (αᵣ (c ⊙ₗ m) d d').hom := by
  rw [Iso.eq_inv_comp, ← Category.assoc, BimoduleCategory.pentagon_right]
  simp [← MonoidalRightAction.comp_actionHomLeft]

/-- The middle associator at the unit object of the left action is determined by the unit
isomorphisms of the left action. -/
theorem BimoduleCategory.middleAssocIso_unit_left (m : M) (d : D) :
    (BimoduleCategory.middleAssocIso (𝟙_ C) m d).hom =
      ((λₗ m).hom ⊵ᵣ d) ≫ (λₗ (m ⊙ᵣ d)).inv := by
  rw [Iso.eq_comp_inv, BimoduleCategory.triangle_left]

/-- The middle associator at the unit object of the right action is determined by the unit
isomorphisms of the right action. -/
theorem BimoduleCategory.middleAssocIso_unit_right (c : C) (m : M) :
    (BimoduleCategory.middleAssocIso c m (𝟙_ D)).hom =
      (ρᵣ (c ⊙ₗ m)).hom ≫ (c ⊴ₗ (ρᵣ m).inv) := by
  rw [← BimoduleCategory.triangle_right, Category.assoc,
    ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
    MonoidalLeftAction.actionHomRight_id, Category.comp_id]

/-- The middle associator is natural in the object acting on the left. -/
theorem BimoduleCategory.middleAssocIso_hom_naturality_left {c c' : C} (f : c ⟶ c') (m : M)
    (d : D) :
    (f ⊵ₗ m) ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c' m d).hom =
      (BimoduleCategory.middleAssocIso c m d).hom ≫ f ⊵ₗ (m ⊙ᵣ d) := by
  simpa using BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)

/-- The middle associator is natural in the object acted on. -/
theorem BimoduleCategory.middleAssocIso_hom_naturality_middle (c : C) {m m' : M} (g : m ⟶ m')
    (d : D) :
    (c ⊴ₗ g) ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c m' d).hom =
      (BimoduleCategory.middleAssocIso c m d).hom ≫ c ⊴ₗ (g ⊵ᵣ d) := by
  simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) g (𝟙 d)

/-- The middle associator is natural in the object acting on the right. -/
theorem BimoduleCategory.middleAssocIso_hom_naturality_right (c : C) (m : M) {d d' : D}
    (h : d ⟶ d') :
    (c ⊙ₗ m) ⊴ᵣ h ≫ (BimoduleCategory.middleAssocIso c m d').hom =
      (BimoduleCategory.middleAssocIso c m d).hom ≫ c ⊴ₗ (m ⊴ᵣ h) := by
  simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) h

/-- The inverse of the middle associator is natural in the object acting on the left. -/
theorem BimoduleCategory.middleAssocIso_inv_naturality_left {c c' : C} (f : c ⟶ c') (m : M)
    (d : D) :
    f ⊵ₗ (m ⊙ᵣ d) ≫ (BimoduleCategory.middleAssocIso c' m d).inv =
      (BimoduleCategory.middleAssocIso c m d).inv ≫ (f ⊵ₗ m) ⊵ᵣ d := by
  simpa using BimoduleCategory.middleAssocIso_inv_naturality f (𝟙 m) (𝟙 d)

/-- The inverse of the middle associator is natural in the object acted on. -/
theorem BimoduleCategory.middleAssocIso_inv_naturality_middle (c : C) {m m' : M} (g : m ⟶ m')
    (d : D) :
    c ⊴ₗ (g ⊵ᵣ d) ≫ (BimoduleCategory.middleAssocIso c m' d).inv =
      (BimoduleCategory.middleAssocIso c m d).inv ≫ (c ⊴ₗ g) ⊵ᵣ d := by
  simpa using BimoduleCategory.middleAssocIso_inv_naturality (𝟙 c) g (𝟙 d)

/-- The inverse of the middle associator is natural in the object acting on the right. -/
theorem BimoduleCategory.middleAssocIso_inv_naturality_right (c : C) (m : M) {d d' : D}
    (h : d ⟶ d') :
    c ⊴ₗ (m ⊴ᵣ h) ≫ (BimoduleCategory.middleAssocIso c m d').inv =
      (BimoduleCategory.middleAssocIso c m d).inv ≫ (c ⊙ₗ m) ⊴ᵣ h := by
  simpa using BimoduleCategory.middleAssocIso_inv_naturality (𝟙 c) (𝟙 m) h

end General

section Extensionality

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- A bimodule category structure for two given actions is determined by its middle
associator: its other fields are equations. -/
theorem BimoduleCategory.ext_middleAssocIso {B B' : BimoduleCategory C D M}
    (h : ∀ (c : C) (m : M) (d : D), B.middleAssocIso c m d = B'.middleAssocIso c m d) :
    B = B' := by
  obtain ⟨mid, _, _, _, _, _⟩ := B
  obtain ⟨mid', _, _, _, _, _⟩ := B'
  obtain rfl : mid = mid' := funext fun c => funext fun m => funext fun d => h c m d
  rfl

end Extensionality

section Pentagons

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- For a natural family of isomorphisms `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)`, the pentagon
for the left action implies the triangle for the unit isomorphisms of the left action. -/
theorem triangle_left_of_pentagon_left
    (mid : ∀ (c : C) (m : M) (d : D), (c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d))
    (nat : ∀ {c c' : C} {m m' : M} {d d' : D} (f : c ⟶ c') (g : m ⟶ m') (h : d ⟶ d'),
      ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (mid c' m' d').hom = (mid c m d).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h)))
    (pent : ∀ (c c' : C) (m : M) (d : D),
      ((αₗ c c' m).hom ⊵ᵣ d) ≫ (mid c (c' ⊙ₗ m) d).hom ≫ (c ⊴ₗ (mid c' m d).hom) =
        (mid (c ⊗ c') m d).hom ≫ (αₗ c c' (m ⊙ᵣ d)).hom)
    (m : M) (d : D) :
    (mid (𝟙_ C) m d).hom ≫ (λₗ (m ⊙ᵣ d)).hom = (λₗ m).hom ⊵ᵣ d := by
  -- naturality in the first and in the second variable alone
  have nat₁ : ∀ {c c' : C} (f : c ⟶ c') (m : M) (d : D),
      ((f ⊵ₗ m) ⊵ᵣ d) ≫ (mid c' m d).hom = (mid c m d).hom ≫ (f ⊵ₗ (m ⊙ᵣ d)) := by
    intro c c' f m d
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      nat f (𝟙 m) (𝟙 d)
  have nat₂ : ∀ (c : C) {m m' : M} (g : m ⟶ m') (d : D),
      ((c ⊴ₗ g) ⊵ᵣ d) ≫ (mid c m' d).hom = (mid c m d).hom ≫ (c ⊴ₗ (g ⊵ᵣ d)) := by
    intro c m m' g d
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      nat (𝟙 c) g (𝟙 d)
  -- it suffices to prove the equation after acting by the unit object
  have key : (𝟙_ C) ⊴ₗ ((mid (𝟙_ C) m d).hom ≫ (λₗ (m ⊙ᵣ d)).hom) =
      (𝟙_ C) ⊴ₗ ((λₗ m).hom ⊵ᵣ d) := by
    rw [← cancel_epi ((αₗ (𝟙_ C) (𝟙_ C) m).hom ⊵ᵣ d ≫ (mid (𝟙_ C) ((𝟙_ C) ⊙ₗ m) d).hom)]
    calc ((αₗ (𝟙_ C) (𝟙_ C) m).hom ⊵ᵣ d ≫ (mid (𝟙_ C) ((𝟙_ C) ⊙ₗ m) d).hom) ≫
          (𝟙_ C) ⊴ₗ ((mid (𝟙_ C) m d).hom ≫ (λₗ (m ⊙ᵣ d)).hom)
        = ((αₗ (𝟙_ C) (𝟙_ C) m).hom ⊵ᵣ d ≫ (mid (𝟙_ C) ((𝟙_ C) ⊙ₗ m) d).hom ≫
            (𝟙_ C) ⊴ₗ (mid (𝟙_ C) m d).hom) ≫ (𝟙_ C) ⊴ₗ (λₗ (m ⊙ᵣ d)).hom := by
          simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
      _ = (mid ((𝟙_ C) ⊗ (𝟙_ C)) m d).hom ≫ ((ρ_ (𝟙_ C)).hom ⊵ₗ (m ⊙ᵣ d)) := by
          rw [pent, Category.assoc, MonoidalLeftAction.rightUnitor_actionHom]
      _ = (((ρ_ (𝟙_ C)).hom ⊵ₗ m) ⊵ᵣ d) ≫ (mid (𝟙_ C) m d).hom := (nat₁ _ m d).symm
      _ = (αₗ (𝟙_ C) (𝟙_ C) m).hom ⊵ᵣ d ≫ (((𝟙_ C) ⊴ₗ (λₗ m).hom) ⊵ᵣ d) ≫
            (mid (𝟙_ C) m d).hom := by
          rw [MonoidalLeftAction.rightUnitor_actionHom, MonoidalRightAction.comp_actionHomLeft,
            Category.assoc]
      _ = ((αₗ (𝟙_ C) (𝟙_ C) m).hom ⊵ᵣ d ≫ (mid (𝟙_ C) ((𝟙_ C) ⊙ₗ m) d).hom) ≫
            (𝟙_ C) ⊴ₗ ((λₗ m).hom ⊵ᵣ d) := by
          rw [nat₂, Category.assoc]
  have h₁ := MonoidalLeftAction.actionUnitIso_hom_naturality (C := C)
    ((mid (𝟙_ C) m d).hom ≫ (λₗ (m ⊙ᵣ d)).hom)
  have h₂ := MonoidalLeftAction.actionUnitIso_hom_naturality (C := C) ((λₗ[C] m).hom ⊵ᵣ d)
  rw [key] at h₁
  rw [← cancel_epi (λₗ[C] ((𝟙_ C ⊙ₗ m) ⊙ᵣ d)).hom, h₁, h₂]

/-- For a natural family of isomorphisms `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)`, the pentagon
for the right action implies the triangle for the unit isomorphisms of the right action. -/
theorem triangle_right_of_pentagon_right
    (mid : ∀ (c : C) (m : M) (d : D), (c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d))
    (nat : ∀ {c c' : C} {m m' : M} {d d' : D} (f : c ⟶ c') (g : m ⟶ m') (h : d ⟶ d'),
      ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (mid c' m' d').hom = (mid c m d).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h)))
    (pent : ∀ (c : C) (m : M) (d d' : D),
      (mid c m (d ⊗ d')).hom ≫ (c ⊴ₗ (αᵣ m d d').hom) =
        (αᵣ (c ⊙ₗ m) d d').hom ≫ ((mid c m d).hom ⊵ᵣ d') ≫ (mid c (m ⊙ᵣ d) d').hom)
    (c : C) (m : M) :
    (mid c m (𝟙_ D)).hom ≫ (c ⊴ₗ (ρᵣ m).hom) = (ρᵣ (c ⊙ₗ m)).hom := by
  -- naturality in the second and in the third variable alone
  have nat₂ : ∀ (c : C) {m m' : M} (g : m ⟶ m') (d : D),
      ((c ⊴ₗ g) ⊵ᵣ d) ≫ (mid c m' d).hom = (mid c m d).hom ≫ (c ⊴ₗ (g ⊵ᵣ d)) := by
    intro c m m' g d
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      nat (𝟙 c) g (𝟙 d)
  have nat₃ : ∀ (c : C) (m : M) {d d' : D} (h : d ⟶ d'),
      ((c ⊙ₗ m) ⊴ᵣ h) ≫ (mid c m d').hom = (mid c m d).hom ≫ (c ⊴ₗ (m ⊴ᵣ h)) := by
    intro c m d d' h
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      nat (𝟙 c) (𝟙 m) h
  -- it suffices to prove the equation after acting by the unit object
  have key : ((mid c m (𝟙_ D)).hom ≫ (c ⊴ₗ (ρᵣ m).hom)) ⊵ᵣ (𝟙_ D) =
      (ρᵣ (c ⊙ₗ m)).hom ⊵ᵣ (𝟙_ D) := by
    rw [← cancel_epi (αᵣ (c ⊙ₗ m) (𝟙_ D) (𝟙_ D)).hom, ← cancel_mono (mid c m (𝟙_ D)).hom]
    calc ((αᵣ (c ⊙ₗ m) (𝟙_ D) (𝟙_ D)).hom ≫
            ((mid c m (𝟙_ D)).hom ≫ (c ⊴ₗ (ρᵣ m).hom)) ⊵ᵣ (𝟙_ D)) ≫ (mid c m (𝟙_ D)).hom
        = ((αᵣ (c ⊙ₗ m) (𝟙_ D) (𝟙_ D)).hom ≫ ((mid c m (𝟙_ D)).hom ⊵ᵣ (𝟙_ D)) ≫
            (mid c (m ⊙ᵣ (𝟙_ D)) (𝟙_ D)).hom) ≫ (c ⊴ₗ ((ρᵣ m).hom ⊵ᵣ (𝟙_ D))) := by
          rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc, nat₂,
            Category.assoc, Category.assoc]
      _ = (mid c m ((𝟙_ D) ⊗ (𝟙_ D))).hom ≫ (c ⊴ₗ (m ⊴ᵣ (λ_ (𝟙_ D)).hom)) := by
          rw [← pent, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
            ← MonoidalRightAction.actionHom_leftUnitor]
      _ = ((c ⊙ₗ m) ⊴ᵣ (λ_ (𝟙_ D)).hom) ≫ (mid c m (𝟙_ D)).hom := (nat₃ c m _).symm
      _ = ((αᵣ (c ⊙ₗ m) (𝟙_ D) (𝟙_ D)).hom ≫ (ρᵣ (c ⊙ₗ m)).hom ⊵ᵣ (𝟙_ D)) ≫
            (mid c m (𝟙_ D)).hom := by
          rw [MonoidalRightAction.actionHom_leftUnitor]
  have h₁ := MonoidalRightAction.actionUnitIso_hom_naturality (C := D)
    ((mid c m (𝟙_ D)).hom ≫ (c ⊴ₗ (ρᵣ m).hom))
  have h₂ := MonoidalRightAction.actionUnitIso_hom_naturality (C := D) (ρᵣ[D] (c ⊙ₗ m)).hom
  rw [key] at h₁
  rw [← cancel_epi (ρᵣ[D] ((c ⊙ₗ m) ⊙ᵣ 𝟙_ D)).hom, h₁, h₂]

/-- A bimodule category structure from a natural family of isomorphisms
`(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` that satisfies the two pentagons: the two triangles follow. -/
@[instance_reducible]
def BimoduleCategory.ofPentagons
    (mid : ∀ (c : C) (m : M) (d : D), (c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d))
    (nat : ∀ {c c' : C} {m m' : M} {d d' : D} (f : c ⟶ c') (g : m ⟶ m') (h : d ⟶ d'),
      ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (mid c' m' d').hom = (mid c m d).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h)))
    (pentL : ∀ (c c' : C) (m : M) (d : D),
      ((αₗ c c' m).hom ⊵ᵣ d) ≫ (mid c (c' ⊙ₗ m) d).hom ≫ (c ⊴ₗ (mid c' m d).hom) =
        (mid (c ⊗ c') m d).hom ≫ (αₗ c c' (m ⊙ᵣ d)).hom)
    (pentR : ∀ (c : C) (m : M) (d d' : D),
      (mid c m (d ⊗ d')).hom ≫ (c ⊴ₗ (αᵣ m d d').hom) =
        (αᵣ (c ⊙ₗ m) d d').hom ≫ ((mid c m d).hom ⊵ᵣ d') ≫ (mid c (m ⊙ᵣ d) d').hom) :
    BimoduleCategory C D M where
  middleAssocIso := mid
  middleAssocIso_hom_naturality := nat
  pentagon_left := pentL
  pentagon_right := pentR
  triangle_left := triangle_left_of_pentagon_left mid nat pentL
  triangle_right := triangle_right_of_pentagon_right mid nat pentR

/-- The middle associator of the bimodule category built from a family of isomorphisms
satisfying the two pentagons is that family. -/
theorem BimoduleCategory.ofPentagons_middleAssocIso
    (mid : ∀ (c : C) (m : M) (d : D), (c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d))
    (nat : ∀ {c c' : C} {m m' : M} {d d' : D} (f : c ⟶ c') (g : m ⟶ m') (h : d ⟶ d'),
      ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (mid c' m' d').hom = (mid c m d).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h)))
    (pentL : ∀ (c c' : C) (m : M) (d : D),
      ((αₗ c c' m).hom ⊵ᵣ d) ≫ (mid c (c' ⊙ₗ m) d).hom ≫ (c ⊴ₗ (mid c' m d).hom) =
        (mid (c ⊗ c') m d).hom ≫ (αₗ c c' (m ⊙ᵣ d)).hom)
    (pentR : ∀ (c : C) (m : M) (d d' : D),
      (mid c m (d ⊗ d')).hom ≫ (c ⊴ₗ (αᵣ m d d').hom) =
        (αᵣ (c ⊙ₗ m) d d').hom ≫ ((mid c m d).hom ⊵ᵣ d') ≫ (mid c (m ⊙ᵣ d) d').hom)
    (c : C) (m : M) (d : D) :
    (BimoduleCategory.ofPentagons mid nat pentL pentR).middleAssocIso c m d = mid c m d :=
  rfl

end Pentagons

section Opposite

open MonoidalOpposite

variable (C D M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction

/-- The mirror image of a bimodule category: the monoidal opposite of `D` acts on the left,
that of `C` on the right, and the middle associator is the inverse of the given one. The
two pentagons, and the two triangles, exchange their roles. -/
@[instance_reducible]
def monoidalOppositeBimoduleCategory : BimoduleCategory Dᴹᵒᵖ Cᴹᵒᵖ M where
  middleAssocIso d m c := (BimoduleCategory.middleAssocIso (unmop c) m (unmop d)).symm
  middleAssocIso_hom_naturality f g h :=
    BimoduleCategory.middleAssocIso_inv_naturality h.unmop g f.unmop
  pentagon_left d d' m c := BimoduleCategory.pentagon_right_inv (unmop c) m (unmop d') (unmop d)
  pentagon_right d m c c' := BimoduleCategory.pentagon_left_inv (unmop c') (unmop c) m (unmop d)
  triangle_left m c := by
    change (BimoduleCategory.middleAssocIso (unmop c) m (𝟙_ D)).inv ≫
      (ρᵣ ((unmop c) ⊙ₗ m)).hom = (unmop c) ⊴ₗ (ρᵣ m).hom
    rw [Iso.inv_comp_eq, BimoduleCategory.triangle_right]
  triangle_right d m := by
    change (BimoduleCategory.middleAssocIso (𝟙_ C) m (unmop d)).inv ≫
      ((λₗ m).hom ⊵ᵣ (unmop d)) = (λₗ (m ⊙ᵣ (unmop d))).hom
    rw [Iso.inv_comp_eq, BimoduleCategory.triangle_left]

/-- The middle associator of the mirror image of a bimodule category. -/
theorem monoidalOppositeBimoduleCategory_middleAssocIso (c : C) (m : M) (d : D) :
    (monoidalOppositeBimoduleCategory C D M).middleAssocIso (mop d) m (mop c) =
      (BimoduleCategory.middleAssocIso c m d).symm :=
  rfl

end Opposite

section ModuleFunctors

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- In a bimodule category the two actions commute: the functor `m ↦ m ⊙ᵣ d` is a module
functor for the left action of `C`, with the inverse of the middle associator as the
comparison `c ⊙ₗ (m ⊙ᵣ d) ⟶ (c ⊙ₗ m) ⊙ᵣ d`. Its associativity law is the pentagon for the
left action and its unit law is the triangle for the left action. -/
@[instance_reducible]
def BimoduleCategory.actionRightLaxLeftLinear (d : D) :
    (MonoidalRightAction.actionRight M d).LaxLeftLinear C where
  μₗ c m := (BimoduleCategory.middleAssocIso c m d).inv
  μₗ_naturality_left f m := BimoduleCategory.middleAssocIso_inv_naturality_left f m d
  μₗ_naturality_right c _ _ g := BimoduleCategory.middleAssocIso_inv_naturality_middle c g d
  μₗ_associativity c c' m := BimoduleCategory.pentagon_left_inv c c' m d
  μₗ_unitality m := by
    change (λₗ (m ⊙ᵣ d)).hom = (BimoduleCategory.middleAssocIso (𝟙_ C) m d).inv ≫ (λₗ m).hom ⊵ᵣ d
    rw [← BimoduleCategory.triangle_left (C := C) m d, Iso.inv_hom_id_assoc]

/-- In a bimodule category the two actions commute: the functor `m ↦ c ⊙ₗ m` is a module
functor for the right action of `D`, with the middle associator as the comparison
`(c ⊙ₗ m) ⊙ᵣ d ⟶ c ⊙ₗ (m ⊙ᵣ d)`. Its associativity law is the pentagon for the right
action and its unit law is the triangle for the right action. -/
@[instance_reducible]
def BimoduleCategory.actionLeftLaxRightLinear (c : C) :
    (MonoidalLeftAction.actionLeft M c).LaxRightLinear D where
  μᵣ m d := (BimoduleCategory.middleAssocIso c m d).hom
  μᵣ_naturality_right m _ _ h := BimoduleCategory.middleAssocIso_hom_naturality_right c m h
  μᵣ_naturality_left g d := BimoduleCategory.middleAssocIso_hom_naturality_middle c g d
  μᵣ_associativity m d d' := BimoduleCategory.pentagon_right c m d d'
  μᵣ_unitality m := (BimoduleCategory.triangle_right (D := D) c m).symm

end ModuleFunctors

section ModuleObjects

open MonObj

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M] (A : C) [MonObj A]

/-- In a bimodule category, an action of an algebra `A` of `C` on an object `X` gives an
action of `A` on `X ⊙ᵣ d`, through the inverse of the middle associator. The unit law is
the triangle for the left action and the associativity law is the pentagon for the left
action. -/
@[instance_reducible]
def BimoduleCategory.modObjActionRight (X : M) [ModObj A X] (d : D) : ModObj A (X ⊙ᵣ d) where
  smul := (BimoduleCategory.middleAssocIso A X d).inv ≫ (γ[A, X] ⊵ᵣ d)
  one_smul := by
    rw [reassoc_of% (BimoduleCategory.middleAssocIso_inv_naturality_left η[A] X d),
      ← MonoidalRightAction.comp_actionHomLeft, ModObj.one_smul, Iso.inv_comp_eq,
      BimoduleCategory.triangle_left]
  mul_smul := by
    rw [reassoc_of% (BimoduleCategory.middleAssocIso_inv_naturality_left μ[A] X d),
      ← MonoidalRightAction.comp_actionHomLeft, ModObj.mul_smul,
      MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.comp_actionHomLeft,
      reassoc_of% (BimoduleCategory.pentagon_left_inv A A X d),
      MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      reassoc_of% (BimoduleCategory.middleAssocIso_inv_naturality_middle A γ[A, X] d)]

attribute [local instance] BimoduleCategory.modObjActionRight

/-- The action of `A` on `X ⊙ᵣ d` is the inverse of the middle associator followed by the
action of `A` on `X`. -/
theorem BimoduleCategory.smul_modObjActionRight (X : M) [ModObj A X] (d : D) :
    γ[A, X ⊙ᵣ d] = (BimoduleCategory.middleAssocIso A X d).inv ≫ (γ[A, X] ⊵ᵣ d) :=
  rfl

/-- Acting by `d` on a morphism of `A`-module objects gives a morphism of `A`-module
objects. -/
theorem BimoduleCategory.isModHom_actionHomLeft {X Y : M} [ModObj A X] [ModObj A Y] (f : X ⟶ Y)
    [IsModHom A f] (d : D) : IsModHom A (f ⊵ᵣ d) where
  smul_hom := by
    rw [BimoduleCategory.smul_modObjActionRight, BimoduleCategory.smul_modObjActionRight,
      Category.assoc, ← MonoidalRightAction.comp_actionHomLeft, IsModHom.smul_hom,
      MonoidalRightAction.comp_actionHomLeft,
      reassoc_of% (BimoduleCategory.middleAssocIso_inv_naturality_middle A f d)]

/-- Acting on an `A`-module object by a morphism of `D` gives a morphism of `A`-module
objects. -/
theorem BimoduleCategory.isModHom_actionHomRight (X : M) [ModObj A X] {d d' : D} (h : d ⟶ d') :
    IsModHom A (X ⊴ᵣ h) where
  smul_hom := by
    rw [BimoduleCategory.smul_modObjActionRight, BimoduleCategory.smul_modObjActionRight,
      Category.assoc, ← MonoidalRightAction.action_exchange,
      reassoc_of% (BimoduleCategory.middleAssocIso_inv_naturality_right A X h)]

/-- The associativity isomorphism `X ⊙ᵣ (d ⊗ d') ≅ (X ⊙ᵣ d) ⊙ᵣ d'` of the right action is a
morphism of `A`-module objects: this is the pentagon for the right action. -/
theorem BimoduleCategory.isModHom_actionAssocIso (X : M) [ModObj A X] (d d' : D) :
    IsModHom A (αᵣ X d d').hom where
  smul_hom := by
    have nat := MonoidalRightAction.actionAssocIso_hom_naturality (γ[A, X]) (𝟙 d) (𝟙 d')
    rw [id_tensorHom_id, MonoidalRightAction.actionHom_id, MonoidalRightAction.actionHom_id,
      MonoidalRightAction.actionHom_id] at nat
    rw [BimoduleCategory.smul_modObjActionRight, BimoduleCategory.smul_modObjActionRight,
      BimoduleCategory.smul_modObjActionRight, Category.assoc, nat,
      MonoidalRightAction.comp_actionHomLeft,
      ← reassoc_of% (BimoduleCategory.pentagon_right_inv A X d d')]

/-- The unit isomorphism `X ⊙ᵣ 𝟙 ≅ X` of the right action is a morphism of `A`-module
objects: this is the triangle for the right action. -/
theorem BimoduleCategory.isModHom_actionUnitIso (X : M) [ModObj A X] :
    IsModHom A (ρᵣ[D] X).hom where
  smul_hom := by
    rw [BimoduleCategory.smul_modObjActionRight, Category.assoc,
      ← MonoidalRightAction.actionUnitIso_hom_naturality, Iso.inv_comp_eq,
      ← reassoc_of% (BimoduleCategory.triangle_right (D := D) A X)]

/-- The `A`-module objects of a `C`–`D`-bimodule category `M`, for an algebra `A` of `C`,
form a right `D`-module category: `D` acts on the underlying objects, and the associativity
and unit isomorphisms are those of the action of `D` on `M`. All the laws of a bimodule
category are used. -/
@[instance_reducible]
def BimoduleCategory.modRightAction : MonoidalRightAction D (Mod M A) where
  actionObj X d := ⟨X.X ⊙ᵣ d⟩
  actionHomLeft f d :=
    letI := BimoduleCategory.isModHom_actionHomLeft A f.hom d
    ⟨f.hom ⊵ᵣ d⟩
  actionHomRight X _ _ h :=
    letI := BimoduleCategory.isModHom_actionHomRight A X.X h
    ⟨X.X ⊴ᵣ h⟩
  actionAssocIso X d d' :=
    letI := BimoduleCategory.isModHom_actionAssocIso A X.X d d'
    { hom := ⟨(αᵣ X.X d d').hom⟩
      inv := ⟨(αᵣ X.X d d').inv⟩
      hom_inv_id := Mod.hom_ext _ _ (Iso.hom_inv_id _)
      inv_hom_id := Mod.hom_ext _ _ (Iso.inv_hom_id _) }
  actionUnitIso X :=
    letI := BimoduleCategory.isModHom_actionUnitIso (D := D) A X.X
    { hom := ⟨(ρᵣ[D] X.X).hom⟩
      inv := ⟨(ρᵣ[D] X.X).inv⟩
      hom_inv_id := Mod.hom_ext _ _ (Iso.hom_inv_id _)
      inv_hom_id := Mod.hom_ext _ _ (Iso.inv_hom_id _) }
  actionHom_def f g := rfl
  actionHomRight_id d X := Mod.hom_ext _ _ (MonoidalRightAction.actionHomRight_id d X.X)
  id_actionHomLeft d X := Mod.hom_ext _ _ (MonoidalRightAction.id_actionHomLeft d X.X)
  actionHom_comp f₁ f₂ g₁ g₂ := Mod.hom_ext _ _ (by
    change (f₁.hom ≫ f₂.hom) ⊵ᵣ _ ≫ _ ⊴ᵣ (g₁ ≫ g₂) =
      (f₁.hom ⊵ᵣ _ ≫ _ ⊴ᵣ g₁) ≫ f₂.hom ⊵ᵣ _ ≫ _ ⊴ᵣ g₂
    simp [MonoidalRightAction.action_exchange_assoc])
  actionAssocIso_hom_naturality f g h := Mod.hom_ext _ _ (by
    change (f.hom ⊵ᵣ _ ≫ _ ⊴ᵣ (g ⊗ₘ h)) ≫ (αᵣ _ _ _).hom =
      (αᵣ _ _ _).hom ≫ (f.hom ⊵ᵣ _ ≫ _ ⊴ᵣ g) ⊵ᵣ _ ≫ _ ⊴ᵣ h
    have := MonoidalRightAction.actionAssocIso_hom_naturality f.hom g h
    simpa [MonoidalRightAction.actionHom_def] using this)
  actionUnitIso_hom_naturality f := Mod.hom_ext _ _
    (MonoidalRightAction.actionUnitIso_hom_naturality f.hom)
  actionHomRight_whiskerRight f d X := Mod.hom_ext _ _
    (MonoidalRightAction.actionHomRight_whiskerRight f d X.X)
  whiskerRight_actionHomLeft d _ _ f X := Mod.hom_ext _ _
    (MonoidalRightAction.whiskerRight_actionHomLeft d f X.X)
  actionHom_associator d₁ d₂ d₃ X := Mod.hom_ext _ _
    (MonoidalRightAction.actionHom_associator d₁ d₂ d₃ X.X)
  actionHom_leftUnitor d X := Mod.hom_ext _ _ (MonoidalRightAction.actionHom_leftUnitor d X.X)
  actionHom_rightUnitor d X := Mod.hom_ext _ _ (MonoidalRightAction.actionHom_rightUnitor d X.X)

attribute [local instance] BimoduleCategory.modRightAction

/-- The object underlying `X ⊙ᵣ d`, for an `A`-module object `X`, is the object `X ⊙ᵣ d` of
the bimodule category. -/
theorem BimoduleCategory.modRightAction_actionObj_X (X : Mod M A) (d : D) :
    (X ⊙ᵣ d).X = X.X ⊙ᵣ d :=
  rfl

/-- The associativity isomorphism of the right action on `A`-module objects is that of the
right action on the bimodule category. -/
theorem BimoduleCategory.modRightAction_actionAssocIso_hom_hom (X : Mod M A) (d d' : D) :
    (αᵣ X d d').hom.hom = (αᵣ X.X d d').hom :=
  rfl

/-- The unit isomorphism of the right action on `A`-module objects is that of the right
action on the bimodule category. -/
theorem BimoduleCategory.modRightAction_actionUnitIso_hom_hom (X : Mod M A) :
    (ρᵣ[D] X).hom.hom = (ρᵣ[D] X.X).hom :=
  rfl

end ModuleObjects

section Regular

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The middle associator of a monoidal category, as a bimodule category over itself, is
its associator. -/
theorem regularBimoduleCategory_middleAssocIso (c m d : C) :
    (BimoduleCategory.middleAssocIso c m d : (c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)) = α_ c m d :=
  rfl

end Regular

section RegularModuleObjects

open MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]

attribute [local instance] BimoduleCategory.modObjActionRight BimoduleCategory.modRightAction

/-- For a monoidal category `C` as a bimodule category over itself, the left `A`-modules in
`C` form a right `C`-module category: the algebra `A` acts on `X ⊗ c` through its action
on `X`. -/
theorem regular_smul_modObjActionRight (X : C) [ModObj A X] (c : C) :
    γ[A, X ⊙ᵣ c] = (α_ A X c).inv ≫ γ[A, X] ▷ c :=
  rfl

/-- Acting by `c` on the algebra `A`, as a module over itself, gives the free `A`-module
`A ⊗ c` on `c`: the algebra acts by its multiplication. -/
theorem regular_smul_modRightAction_regular (c : C) :
    γ[A, (Mod.regular A ⊙ᵣ c).X] = (α_ A A c).inv ≫ μ[A] ▷ c :=
  rfl

end RegularModuleObjects

section SourceNotion

open CategoryTheory.Prod

variable (k : Type w) [Field k]

/-- A left module category over a linear monoidal category `C`, as Douglas, Schommer-Pries
and Snyder define it: a functor `C × M ⥤ M` that is right exact and linear in each
variable, with isomorphisms `(c ⊗ c') ⊗ m ≅ c ⊗ (c' ⊗ m)` and `𝟙 ⊗ m ≅ m`, natural in all
variables, that satisfy the pentagon identity and the two triangle identities. -/
structure LinearLeftModuleData (C M : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [Category.{v} M] [Preadditive M] [Linear k M] where
  /-- The action functor `(c, m) ↦ c ⊗ m`. -/
  act : C × M ⥤ M
  /-- The action functor is right exact and linear in each variable. -/
  act_bilinear : IsRightExactBilinear k (Functor.curry.obj act)
  /-- The associativity constraint `(c ⊗ c') ⊗ m ≅ c ⊗ (c' ⊗ m)`. -/
  assoc (c c' : C) (m : M) : act.obj (c ⊗ c', m) ≅ act.obj (c, act.obj (c', m))
  assoc_naturality {c₁ c₂ c₁' c₂' : C} {m m' : M} (f : c₁ ⟶ c₂) (f' : c₁' ⟶ c₂')
      (g : m ⟶ m') :
    act.map ((f ⊗ₘ f') ×ₘ g) ≫ (assoc c₂ c₂' m').hom =
      (assoc c₁ c₁' m).hom ≫ act.map (f ×ₘ act.map (f' ×ₘ g))
  /-- The unit constraint `𝟙 ⊗ m ≅ m`. -/
  unit (m : M) : act.obj (𝟙_ C, m) ≅ m
  unit_naturality {m m' : M} (g : m ⟶ m') :
    act.map (𝟙 (𝟙_ C) ×ₘ g) ≫ (unit m').hom = (unit m).hom ≫ g
  pentagon (c₁ c₂ c₃ : C) (m : M) :
    act.map ((α_ c₁ c₂ c₃).hom ×ₘ 𝟙 m) ≫ (assoc c₁ (c₂ ⊗ c₃) m).hom ≫
        act.map (𝟙 c₁ ×ₘ (assoc c₂ c₃ m).hom) =
      (assoc (c₁ ⊗ c₂) c₃ m).hom ≫ (assoc c₁ c₂ (act.obj (c₃, m))).hom
  triangle (c : C) (m : M) :
    act.map ((ρ_ c).hom ×ₘ 𝟙 m) = (assoc c (𝟙_ C) m).hom ≫ act.map (𝟙 c ×ₘ (unit m).hom)
  triangle' (c : C) (m : M) :
    act.map ((λ_ c).hom ×ₘ 𝟙 m) = (assoc (𝟙_ C) c m).hom ≫ (unit (act.obj (c, m))).hom

/-- A right module category over a linear monoidal category `D`, as Douglas, Schommer-Pries
and Snyder define it: a functor `M × D ⥤ M` that is right exact and linear in each
variable, with isomorphisms `m ⊗ (d ⊗ d') ≅ (m ⊗ d) ⊗ d'` and `m ⊗ 𝟙 ≅ m`, natural in all
variables, that satisfy the pentagon identity and the two triangle identities. -/
structure LinearRightModuleData (D M : Type u) [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [Category.{v} M] [Preadditive M] [Linear k M] where
  /-- The action functor `(m, d) ↦ m ⊗ d`. -/
  act : M × D ⥤ M
  /-- The action functor is right exact and linear in each variable. -/
  act_bilinear : IsRightExactBilinear k (Functor.curry.obj act)
  /-- The associativity constraint `m ⊗ (d ⊗ d') ≅ (m ⊗ d) ⊗ d'`. -/
  assoc (m : M) (d d' : D) : act.obj (m, d ⊗ d') ≅ act.obj (act.obj (m, d), d')
  assoc_naturality {m m' : M} {d₁ d₂ d₁' d₂' : D} (g : m ⟶ m') (f : d₁ ⟶ d₂)
      (f' : d₁' ⟶ d₂') :
    act.map (g ×ₘ (f ⊗ₘ f')) ≫ (assoc m' d₂ d₂').hom =
      (assoc m d₁ d₁').hom ≫ act.map (act.map (g ×ₘ f) ×ₘ f')
  /-- The unit constraint `m ⊗ 𝟙 ≅ m`. -/
  unit (m : M) : act.obj (m, 𝟙_ D) ≅ m
  unit_naturality {m m' : M} (g : m ⟶ m') :
    act.map (g ×ₘ 𝟙 (𝟙_ D)) ≫ (unit m').hom = (unit m).hom ≫ g
  pentagon (m : M) (d₁ d₂ d₃ : D) :
    act.map (𝟙 m ×ₘ (α_ d₁ d₂ d₃).hom) ≫ (assoc m d₁ (d₂ ⊗ d₃)).hom ≫
        (assoc (act.obj (m, d₁)) d₂ d₃).hom =
      (assoc m (d₁ ⊗ d₂) d₃).hom ≫ act.map ((assoc m d₁ d₂).hom ×ₘ 𝟙 d₃)
  triangle (m : M) (d : D) :
    act.map (𝟙 m ×ₘ (λ_ d).hom) = (assoc m (𝟙_ D) d).hom ≫ act.map ((unit m).hom ×ₘ 𝟙 d)
  triangle' (m : M) (d : D) :
    act.map (𝟙 m ×ₘ (ρ_ d).hom) = (assoc m d (𝟙_ D)).hom ≫ (unit (act.obj (m, d))).hom

/-- A bimodule category between linear monoidal categories `C` and `D`, as Douglas,
Schommer-Pries and Snyder define it: a linear category `M` with the structure of a left
`C`-module category and of a right `D`-module category, both with action functors that are
right exact and linear in each variable, and with an associator
`(c ⊗ m) ⊗ d ≅ c ⊗ (m ⊗ d)`, natural in the three variables, that satisfies two pentagon
identities and two triangle identities. -/
structure LinearBimoduleData (C D M : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [Category.{v} M] [Preadditive M] [Linear k M] where
  /-- The left module category structure. -/
  left : LinearLeftModuleData k C M
  /-- The right module category structure. -/
  right : LinearRightModuleData k D M
  /-- The associator `(c ⊗ m) ⊗ d ≅ c ⊗ (m ⊗ d)`. -/
  middle (c : C) (m : M) (d : D) :
    right.act.obj (left.act.obj (c, m), d) ≅ left.act.obj (c, right.act.obj (m, d))
  middle_naturality {c c' : C} {m m' : M} {d d' : D} (f : c ⟶ c') (g : m ⟶ m') (h : d ⟶ d') :
    right.act.map (left.act.map (f ×ₘ g) ×ₘ h) ≫ (middle c' m' d').hom =
      (middle c m d).hom ≫ left.act.map (f ×ₘ right.act.map (g ×ₘ h))
  pentagon_left (c c' : C) (m : M) (d : D) :
    right.act.map ((left.assoc c c' m).hom ×ₘ 𝟙 d) ≫ (middle c (left.act.obj (c', m)) d).hom ≫
        left.act.map (𝟙 c ×ₘ (middle c' m d).hom) =
      (middle (c ⊗ c') m d).hom ≫ (left.assoc c c' (right.act.obj (m, d))).hom
  pentagon_right (c : C) (m : M) (d d' : D) :
    (middle c m (d ⊗ d')).hom ≫ left.act.map (𝟙 c ×ₘ (right.assoc m d d').hom) =
      (right.assoc (left.act.obj (c, m)) d d').hom ≫
        right.act.map ((middle c m d).hom ×ₘ 𝟙 d') ≫ (middle c (right.act.obj (m, d)) d').hom
  triangle_left (m : M) (d : D) :
    (middle (𝟙_ C) m d).hom ≫ (left.unit (right.act.obj (m, d))).hom =
      right.act.map ((left.unit m).hom ×ₘ 𝟙 d)
  triangle_right (c : C) (m : M) :
    (middle c m (𝟙_ D)).hom ≫ left.act.map (𝟙 c ×ₘ (right.unit m).hom) =
      (right.unit (left.act.obj (c, m))).hom

/-- A bimodule category in the sense of `TensorCat.BimoduleCategory` between linear monoidal
categories, on a linear category: a left action, a right action, both right exact and
linear in each variable, and a bimodule category structure for them. -/
structure BilinearBimoduleCategory (C D M : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [Category.{v} M] [Preadditive M] [Linear k M] where
  /-- The left action. -/
  leftAction : MonoidalLeftAction C M
  /-- The right action. -/
  rightAction : MonoidalRightAction D M
  /-- The bimodule category structure. -/
  bimodule : BimoduleCategory C D M
  /-- The left action is right exact and linear in each variable. -/
  left_bilinear : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C M)
  /-- The right action is right exact and linear in each variable. -/
  right_bilinear : IsRightExactBilinear k (MonoidalRightAction.curriedAction D M)

variable {k}
variable {C D M : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [Category.{v} M] [Preadditive M] [Linear k M]

/-- The left action, in the sense of Mathlib, of a left module category given by an action
functor `C × M ⥤ M`. -/
@[instance_reducible]
def LinearLeftModuleData.leftAction (X : LinearLeftModuleData k C M) :
    MonoidalLeftAction C M where
  actionObj c m := X.act.obj (c, m)
  actionHomLeft f m := X.act.map (f ×ₘ 𝟙 m)
  actionHomRight c _ _ g := X.act.map (𝟙 c ×ₘ g)
  actionHom f g := X.act.map (f ×ₘ g)
  actionAssocIso := X.assoc
  actionUnitIso := X.unit
  actionHom_def f g := by
    rw [← X.act.map_comp]
    simp
  actionHomRight_id c m := X.act.map_id (c, m)
  id_actionHomLeft c m := X.act.map_id (c, m)
  actionHom_comp f₁ f₂ g₁ g₂ := by
    rw [← X.act.map_comp]
    rfl
  actionAssocIso_hom_naturality f g h := X.assoc_naturality f g h
  actionUnitIso_hom_naturality g := (X.unit_naturality g).symm
  whiskerLeft_actionHomLeft c _ _ f m := by
    have h := X.assoc_naturality (𝟙 c) f (𝟙 m)
    rw [id_tensorHom] at h
    rw [← Category.assoc, Iso.eq_comp_inv, h]
  whiskerRight_actionHomLeft c'' f m := by
    have h := X.assoc_naturality f (𝟙 c'') (𝟙 m)
    rw [tensorHom_id] at h
    rw [← Category.assoc, Iso.eq_comp_inv, h]
    congr 3
    exact X.act.map_id (c'', m)
  associator_actionHom := X.pentagon
  leftUnitor_actionHom := X.triangle'
  rightUnitor_actionHom := X.triangle

/-- The right action, in the sense of Mathlib, of a right module category given by an action
functor `M × D ⥤ M`. -/
@[instance_reducible]
def LinearRightModuleData.rightAction (X : LinearRightModuleData k D M) :
    MonoidalRightAction D M where
  actionObj m d := X.act.obj (m, d)
  actionHomRight m _ _ f := X.act.map (𝟙 m ×ₘ f)
  actionHomLeft g d := X.act.map (g ×ₘ 𝟙 d)
  actionHom g f := X.act.map (g ×ₘ f)
  actionAssocIso := X.assoc
  actionUnitIso := X.unit
  actionHom_def g f := by
    rw [← X.act.map_comp]
    simp
  actionHomRight_id d m := X.act.map_id (m, d)
  id_actionHomLeft d m := X.act.map_id (m, d)
  actionHom_comp g₁ g₂ f₁ f₂ := by
    rw [← X.act.map_comp]
    rfl
  actionAssocIso_hom_naturality g f f' := X.assoc_naturality g f f'
  actionUnitIso_hom_naturality g := (X.unit_naturality g).symm
  actionHomRight_whiskerRight f d m := by
    have h := X.assoc_naturality (𝟙 m) f (𝟙 d)
    rw [tensorHom_id] at h
    rw [← Category.assoc, Iso.eq_comp_inv, h]
  whiskerRight_actionHomLeft d _ _ f m := by
    have h := X.assoc_naturality (𝟙 m) (𝟙 d) f
    rw [id_tensorHom] at h
    rw [← Category.assoc, Iso.eq_comp_inv, h]
    congr 3
    exact X.act.map_id (m, d)
  actionHom_associator d₁ d₂ d₃ m := X.pentagon m d₁ d₂ d₃
  actionHom_leftUnitor d m := X.triangle m d
  actionHom_rightUnitor d m := X.triangle' m d

/-- The curried left action of a left module category given by an action functor is the
curried form of that functor. -/
theorem LinearLeftModuleData.curriedAction_leftAction (X : LinearLeftModuleData k C M) :
    @MonoidalLeftAction.curriedAction C M _ _ _ X.leftAction = Functor.curry.obj X.act :=
  rfl

/-- The curried right action of a right module category given by an action functor, a
functor of the acting object first, is the curried form of that functor with the two
variables exchanged. -/
theorem LinearRightModuleData.curriedAction_rightAction (X : LinearRightModuleData k D M) :
    @MonoidalRightAction.curriedAction D M _ _ _ X.rightAction = (Functor.curry.obj X.act).flip :=
  rfl

/-- A left action in the sense of Mathlib that is right exact and linear in each variable,
as a left module category given by an action functor `C × M ⥤ M`. -/
def LinearLeftModuleData.ofLeftAction [MonoidalLeftAction C M]
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C M)) :
    LinearLeftModuleData k C M where
  act :=
    { obj := fun p => p.1 ⊙ₗ p.2
      map := fun f => f.1 ⊙ₗₘ f.2
      map_id := fun p => by simp
      map_comp := fun f g => by simp }
  act_bilinear :=
    IsRightExactBilinear.of_iso
      (NatIso.ofComponents (fun c => NatIso.ofComponents (fun m => Iso.refl (c ⊙ₗ m))
        (fun {m m'} g => by
          change c ⊴ₗ g ≫ 𝟙 (c ⊙ₗ m') = 𝟙 (c ⊙ₗ m) ≫ (𝟙 c ⊙ₗₘ g)
          rw [Category.comp_id, Category.id_comp, MonoidalLeftAction.id_actionHom]))
        (fun {c c'} f => by
          ext m
          change f ⊵ₗ m ≫ 𝟙 (c' ⊙ₗ m) = 𝟙 (c ⊙ₗ m) ≫ (f ⊙ₗₘ 𝟙 m)
          rw [Category.comp_id, Category.id_comp, MonoidalLeftAction.actionHom_id])) h
  assoc := fun c c' m => αₗ c c' m
  assoc_naturality := fun f f' g => MonoidalLeftAction.actionAssocIso_hom_naturality f f' g
  unit := fun m => λₗ m
  unit_naturality := fun g => by simp
  pentagon := fun c₁ c₂ c₃ m => by simp
  triangle := fun c m => by simp
  triangle' := fun c m => by simp

/-- A right action in the sense of Mathlib that is right exact and linear in each variable,
as a right module category given by an action functor `M × D ⥤ M`. -/
def LinearRightModuleData.ofRightAction [MonoidalRightAction D M]
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction D M)) :
    LinearRightModuleData k D M where
  act :=
    { obj := fun p => p.1 ⊙ᵣ p.2
      map := fun f => f.1 ⊙ᵣₘ f.2
      map_id := fun p => by simp
      map_comp := fun f g => by simp }
  act_bilinear :=
    IsRightExactBilinear.of_iso
      (NatIso.ofComponents (fun m => NatIso.ofComponents (fun d => Iso.refl (m ⊙ᵣ d))
        (fun {d d'} f => by
          change m ⊴ᵣ f ≫ 𝟙 (m ⊙ᵣ d') = 𝟙 (m ⊙ᵣ d) ≫ (𝟙 m ⊙ᵣₘ f)
          rw [Category.comp_id, Category.id_comp, MonoidalRightAction.id_actionHom]))
        (fun {m m'} g => by
          ext d
          change g ⊵ᵣ d ≫ 𝟙 (m' ⊙ᵣ d) = 𝟙 (m ⊙ᵣ d) ≫ (g ⊙ᵣₘ 𝟙 d)
          rw [Category.comp_id, Category.id_comp, MonoidalRightAction.actionHom_id]))
      ((isRightExactBilinear_flip_iff k _).mpr h)
  assoc := fun m d d' => αᵣ m d d'
  assoc_naturality := fun g f f' => MonoidalRightAction.actionAssocIso_hom_naturality g f f'
  unit := fun m => ρᵣ m
  unit_naturality := fun g => by simp
  pentagon := fun m d₁ d₂ d₃ => by simp
  triangle := fun m d => by simp
  triangle' := fun m d => by simp

/-- The linear notion is recovered: the bimodule categories between linear monoidal
categories in the form of Douglas, Schommer-Pries and Snyder correspond to the bimodule
categories in the sense of `TensorCat.BimoduleCategory` whose two actions are right exact
and linear in each variable. In one direction the action functors `C × M ⥤ M` and
`M × D ⥤ M` give the two actions and the associator gives the middle associator; in the
other the two actions are read as functors of two variables. The two passages are inverse
to each other. -/
def LinearBimoduleData.equiv :
    LinearBimoduleData k C D M ≃ BilinearBimoduleCategory k C D M where
  toFun X :=
    { leftAction := X.left.leftAction
      rightAction := X.right.rightAction
      bimodule :=
        letI := X.left.leftAction
        letI := X.right.rightAction
        { middleAssocIso := X.middle
          middleAssocIso_hom_naturality := X.middle_naturality
          pentagon_left := X.pentagon_left
          pentagon_right := X.pentagon_right
          triangle_left := X.triangle_left
          triangle_right := X.triangle_right }
      left_bilinear := X.left.act_bilinear
      right_bilinear := (isRightExactBilinear_flip_iff k _).mp X.right.act_bilinear }
  invFun Y :=
    letI := Y.leftAction
    letI := Y.rightAction
    letI := Y.bimodule
    { left := LinearLeftModuleData.ofLeftAction Y.left_bilinear
      right := LinearRightModuleData.ofRightAction Y.right_bilinear
      middle := fun c m d => BimoduleCategory.middleAssocIso c m d
      middle_naturality := fun f g h => BimoduleCategory.middleAssocIso_hom_naturality f g h
      pentagon_left := fun c c' m d => by
        simpa [LinearLeftModuleData.ofLeftAction, LinearRightModuleData.ofRightAction] using
          BimoduleCategory.pentagon_left c c' m d
      pentagon_right := fun c m d d' => by
        simpa [LinearLeftModuleData.ofLeftAction, LinearRightModuleData.ofRightAction] using
          BimoduleCategory.pentagon_right c m d d'
      triangle_left := fun m d => by
        simpa [LinearLeftModuleData.ofLeftAction, LinearRightModuleData.ofRightAction] using
          BimoduleCategory.triangle_left (C := C) m d
      triangle_right := fun c m => by
        simpa [LinearLeftModuleData.ofLeftAction, LinearRightModuleData.ofRightAction] using
          BimoduleCategory.triangle_right (D := D) c m }
  left_inv X := rfl
  right_inv Y := by
    obtain ⟨L, R, B, hl, hr⟩ := Y
    obtain @⟨⟨objL, homLL, homLR, homL, assocL, unitL⟩, hdefL, h1L, h2L, _, _, _, _, _, _, _, _⟩ :=
      L
    obtain @⟨⟨objR, homRR, homRL, homR, assocR, unitR⟩, hdefR, h1R, h2R, _, _, _, _, _, _, _, _⟩ :=
      R
    have e₁ : (fun {c c' : C} (f : c ⟶ c') (m : M) => homL f (𝟙 m)) = @homLL := by
      funext c c' f m
      exact (hdefL f (𝟙 m)).trans
        ((congrArg (homLL f m ≫ ·) (h1L c' m)).trans (Category.comp_id _))
    have e₂ : (fun (c : C) {m m' : M} (g : m ⟶ m') => homL (𝟙 c) g) = @homLR := by
      funext c m m' g
      exact (hdefL (𝟙 c) g).trans
        ((congrArg (· ≫ homLR c g) (h2L c m)).trans (Category.id_comp _))
    have e₃ : (fun {m m' : M} (g : m ⟶ m') (d : D) => homR g (𝟙 d)) = @homRL := by
      funext m m' g d
      exact (hdefR g (𝟙 d)).trans
        ((congrArg (homRL g d ≫ ·) (h1R d m')).trans (Category.comp_id _))
    have e₄ : (fun (m : M) {d d' : D} (f : d ⟶ d') => homR (𝟙 m) f) = @homRR := by
      funext m d d' f
      exact (hdefR (𝟙 m) f).trans
        ((congrArg (· ≫ homRR m f) (h2R d m)).trans (Category.id_comp _))
    subst e₁ e₂ e₃ e₄
    rfl

/-- Under the correspondence, the middle associator of the bimodule category is the
associator `(c ⊗ m) ⊗ d ≅ c ⊗ (m ⊗ d)`. -/
theorem LinearBimoduleData.equiv_middleAssocIso (X : LinearBimoduleData k C D M) (c : C) (m : M)
    (d : D) :
    (LinearBimoduleData.equiv X).bimodule.middleAssocIso c m d = X.middle c m d :=
  rfl

/-- Under the correspondence, the left action is given on objects by the action functor
`C × M ⥤ M`. -/
theorem LinearBimoduleData.equiv_leftAction_actionObj (X : LinearBimoduleData k C D M) (c : C)
    (m : M) :
    (LinearBimoduleData.equiv X).leftAction.actionObj c m = X.left.act.obj (c, m) :=
  rfl

/-- Under the correspondence, the right action is given on objects by the action functor
`M × D ⥤ M`. -/
theorem LinearBimoduleData.equiv_rightAction_actionObj (X : LinearBimoduleData k C D M) (m : M)
    (d : D) :
    (LinearBimoduleData.equiv X).rightAction.actionObj m d = X.right.act.obj (m, d) :=
  rfl

/-- In the other direction, the associator is the middle associator. -/
theorem LinearBimoduleData.equiv_symm_middle (Y : BilinearBimoduleCategory k C D M) (c : C)
    (m : M) (d : D) :
    (LinearBimoduleData.equiv.symm Y).middle c m d = Y.bimodule.middleAssocIso c m d :=
  rfl

/-- In the other direction, the action functor `C × M ⥤ M` is the left action. -/
theorem LinearBimoduleData.equiv_symm_left_act_obj (Y : BilinearBimoduleCategory k C D M)
    (c : C) (m : M) :
    (LinearBimoduleData.equiv.symm Y).left.act.obj (c, m) = Y.leftAction.actionObj c m :=
  rfl

/-- In the other direction, the action functor `M × D ⥤ M` is the right action. -/
theorem LinearBimoduleData.equiv_symm_right_act_obj (Y : BilinearBimoduleCategory k C D M)
    (m : M) (d : D) :
    (LinearBimoduleData.equiv.symm Y).right.act.obj (m, d) = Y.rightAction.actionObj m d :=
  rfl

end SourceNotion

section LinearRegular

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A linear monoidal category whose tensor product is right exact and linear in each
variable is a bimodule category over itself with both actions right exact and linear in
each variable. -/
def BilinearBimoduleCategory.regular (h : IsRightExactBilinear k (curriedTensor C)) :
    BilinearBimoduleCategory k C C C where
  leftAction := inferInstance
  rightAction := inferInstance
  bimodule := regularBimoduleCategory C
  left_bilinear := h
  right_bilinear := (isRightExactBilinear_flip_iff k _).mp h

/-- In the form with action functors, the left action of a linear monoidal category on
itself is its tensor product. -/
theorem BilinearBimoduleCategory.regular_left_act_obj
    (h : IsRightExactBilinear k (curriedTensor C)) (c m : C) :
    (LinearBimoduleData.equiv.symm (BilinearBimoduleCategory.regular k C h)).left.act.obj
      (c, m) = c ⊗ m :=
  rfl

/-- In the form with action functors, the right action of a linear monoidal category on
itself is its tensor product. -/
theorem BilinearBimoduleCategory.regular_right_act_obj
    (h : IsRightExactBilinear k (curriedTensor C)) (m d : C) :
    (LinearBimoduleData.equiv.symm (BilinearBimoduleCategory.regular k C h)).right.act.obj
      (m, d) = m ⊗ d :=
  rfl

/-- In the form with action functors, the associator of a linear monoidal category as a
bimodule category over itself is its associator. -/
theorem BilinearBimoduleCategory.regular_middle
    (h : IsRightExactBilinear k (curriedTensor C)) (c m d : C) :
    (LinearBimoduleData.equiv.symm (BilinearBimoduleCategory.regular k C h)).middle c m d =
      α_ c m d :=
  rfl

end LinearRegular

section Vect

open TensorProduct

variable (k : Type u) [Field k]

/-- Vector spaces form a bimodule category over themselves: the middle associator sends
`(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`. -/
theorem moduleCat_middleAssocIso_hom_tmul (X Y Z : ModuleCat.{u} k) (x : X) (y : Y) (z : Z) :
    (BimoduleCategory.middleAssocIso X Y Z).hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      x ⊗ₜ[k] (y ⊗ₜ[k] z) :=
  rfl

/-- Vector spaces over themselves are a bimodule category in the linear sense: both actions
are right exact and linear in each variable. -/
theorem moduleCat_bimoduleCategory_isRightExactBilinear :
    ∃ _ : BimoduleCategory (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k),
      IsRightExactBilinear k (MonoidalLeftAction.curriedAction (ModuleCat.{u} k)
          (ModuleCat.{u} k)) ∧
        IsRightExactBilinear k (MonoidalRightAction.curriedAction (ModuleCat.{u} k)
          (ModuleCat.{u} k)) :=
  ⟨inferInstance, isRightExactBilinear_curriedTensor_moduleCat k,
    (isRightExactBilinear_flip_iff k _).mp (isRightExactBilinear_curriedTensor_moduleCat k)⟩

/-- Uniqueness for vector spaces: every bimodule category structure on vector spaces over
themselves, acting on both sides by the tensor product, has the associator as its middle
associator. By naturality the middle associator is determined by its value on
`(1 ⊗ 1) ⊗ 1`, which the triangle for the left action fixes. -/
theorem moduleCat_middleAssocIso_unique
    (B : BimoduleCategory (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k))
    (X Y Z : ModuleCat.{u} k) : B.middleAssocIso X Y Z = α_ X Y Z := by
  apply Iso.ext
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro x y z
  let fx : 𝟙_ (ModuleCat.{u} k) ⟶ X := ModuleCat.ofHom (LinearMap.toSpanSingleton k X x)
  let fy : 𝟙_ (ModuleCat.{u} k) ⟶ Y := ModuleCat.ofHom (LinearMap.toSpanSingleton k Y y)
  let fz : 𝟙_ (ModuleCat.{u} k) ⟶ Z := ModuleCat.ofHom (LinearMap.toSpanSingleton k Z z)
  have nat := B.middleAssocIso_hom_naturality fx fy fz
  have tri := B.triangle_left (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))
  have h1 := congrArg (fun t => t.hom (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k))) nat
  have h2 := congrArg (fun t => t.hom (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k))) tri
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  have e1 : ((fx ⊙ₗₘ fy) ⊙ᵣₘ fz).hom (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k)) =
      (x ⊗ₜ[k] y) ⊗ₜ[k] z := by
    change (((1 : k) • x) ⊗ₜ[k] ((1 : k) • y)) ⊗ₜ[k] ((1 : k) • z) = _
    rw [one_smul, one_smul, one_smul]
  have e2 : (fx ⊙ₗₘ (fy ⊙ᵣₘ fz)).hom ((1 : k) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k))) =
      x ⊗ₜ[k] (y ⊗ₜ[k] z) := by
    change ((1 : k) • x) ⊗ₜ[k] (((1 : k) • y) ⊗ₜ[k] ((1 : k) • z)) = _
    rw [one_smul, one_smul, one_smul]
  have e3 : (BimoduleCategory.middleAssocIso (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))
      (𝟙_ (ModuleCat.{u} k))).hom.hom (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k)) =
      (1 : k) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k)) := by
    have h3 := congrArg
      (fun t => (λ_ (tensorObj (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)))).inv.hom t) h2
    have h4 : ∀ t, (λ_ (tensorObj (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)))).inv.hom
        ((λ_ (tensorObj (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)))).hom.hom t) = t :=
      fun t => congrArg (fun f => f.hom t)
        (λ_ (tensorObj (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)))).hom_inv_id
    refine (h4 _).symm.trans (h3.trans ?_)
    change (λ_ (tensorObj (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)))).inv.hom
      (((1 : k) • (1 : k)) ⊗ₜ[k] (1 : k)) = _
    rw [one_smul]
    rfl
  rw [e1, e3, e2] at h1
  exact h1

/-- Vector spaces over themselves, as a bimodule category with both actions right exact and
linear in each variable. -/
def BilinearBimoduleCategory.moduleCat :
    BilinearBimoduleCategory k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k) :=
  BilinearBimoduleCategory.regular k (ModuleCat.{u} k)
    (isRightExactBilinear_curriedTensor_moduleCat k)

end Vect

section VectUnique

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} k) M] [MonoidalRightAction (FGModuleCat.{w} k) M]

/-- Uniqueness over vector spaces: on a linear category with a left and a right action of
the finite-dimensional vector spaces, both right exact and linear in each variable, any two
bimodule category structures have the same middle associator. The middle associator is
natural in the vector space acting on the left, so it is determined by its value at the
one-dimensional space, which the triangle for the left action fixes. -/
theorem vect_middleAssocIso_unique
    (hl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
    (hr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (B B' : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M)
    (V : FGModuleCat.{w} k) (m : M) (W : FGModuleCat.{w} k) :
    B.middleAssocIso V m W = B'.middleAssocIso V m W := by
  obtain ⟨hadd, -, hcolim⟩ := (hl.2 m).comp (hr.1 W)
  have key : (⟨fun V => (B.middleAssocIso V m W).hom,
        fun _ _ f => B.middleAssocIso_hom_naturality_left f m W⟩ :
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙
          (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M).obj W ⟶
        (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M).flip.obj (m ⊙ᵣ W)) =
      ⟨fun V => (B'.middleAssocIso V m W).hom,
        fun _ _ f => B'.middleAssocIso_hom_naturality_left f m W⟩ :=
    FiniteModules.natTrans_ext_of_app_ring
      ((B.middleAssocIso_unit_left m W).trans (B'.middleAssocIso_unit_left m W).symm)
  exact Iso.ext (congrArg (fun t => t.app V) key)

/-- For a left and a right action of the finite-dimensional vector spaces on a linear
category, both right exact and linear in each variable, there is at most one bimodule
category structure. -/
theorem vect_bimoduleCategory_subsingleton
    (hl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
    (hr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M)) :
    Subsingleton (BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M) :=
  ⟨fun B B' => BimoduleCategory.ext_middleAssocIso (vect_middleAssocIso_unique hl hr B B')⟩

end VectUnique

section FGModules

open FiniteModules ModuleCat TensorProduct

variable (k : Type w) [Field k] (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A]

attribute [local instance] vectRightAction vectLeftAction

/-- The finitely generated modules over a finite-dimensional algebra `A` form a bimodule
category over the finite-dimensional vector spaces, which act on both sides by
`(M, V) ↦ M ⊗ V`: the middle associator `(M ⊗ V) ⊗ W ≅ (M ⊗ W) ⊗ V` exchanges the two
vector spaces. -/
@[instance_reducible]
noncomputable def fgModuleCatBimoduleCategory :
    BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} A) where
  middleAssocIso V M W := actSwapIso k M V W
  middleAssocIso_hom_naturality _ _ _ := actObj_hom_ext₂ k fun _ _ _ => rfl
  pentagon_left _ _ _ _ := actObj_hom_ext₂_tensor k fun _ _ _ _ => rfl
  pentagon_right _ _ _ _ := actObj_hom_ext_tensor₂ k fun _ _ _ _ => rfl
  triangle_left _ _ := actObj_hom_ext₂ k fun x c w => TensorProduct.smul_tmul' c x w
  triangle_right _ _ := actObj_hom_ext₂ k fun x v c => (TensorProduct.smul_tmul' c x v).symm

/-- The middle associator of the modules over an algebra sends `(x ⊗ v) ⊗ w` to
`(x ⊗ w) ⊗ v`. -/
theorem fgModuleCat_middleAssocIso_hom_tmul (V W : FGModuleCat.{w} k) (M : FGModuleCat.{w} A)
    (x : M) (v : V) (w : W) :
    ((fgModuleCatBimoduleCategory k A).middleAssocIso V M W).hom.hom.hom
        (actObj.tmul k (actObj.tmul k x v) w) =
      actObj.tmul k (actObj.tmul k x w) v :=
  rfl

/-- The modules over a finite-dimensional algebra form a bimodule category over vector
spaces with both actions right exact and linear in each variable. -/
noncomputable def BilinearBimoduleCategory.fgModuleCat :
    BilinearBimoduleCategory k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} A) where
  leftAction := vectLeftAction k A
  rightAction := vectRightAction k A
  bimodule := fgModuleCatBimoduleCategory k A
  left_bilinear := isRightExactBilinear_vectLeftAction k A
  right_bilinear := isRightExactBilinear_vectRightAction k A

/-- In the form with action functors, a vector space `V` acts on a module `M` over the
algebra from the left by `M ⊗ V`. -/
theorem BilinearBimoduleCategory.fgModuleCat_left_act_obj (V : FGModuleCat.{w} k)
    (M : FGModuleCat.{w} A) :
    (LinearBimoduleData.equiv.symm (BilinearBimoduleCategory.fgModuleCat k A)).left.act.obj
      (V, M) = actObj k M V :=
  rfl

/-- Uniqueness for modules over an algebra: with the two actions of vector spaces by
`(M, V) ↦ M ⊗ V`, the bimodule category structure whose middle associator exchanges the two
vector spaces is the only one. -/
theorem fgModuleCat_bimoduleCategory_unique
    (B : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} A)) :
    B = fgModuleCatBimoduleCategory k A :=
  (vect_bimoduleCategory_subsingleton (isRightExactBilinear_vectLeftAction k A)
    (isRightExactBilinear_vectRightAction k A)).elim B (fgModuleCatBimoduleCategory k A)

end FGModules

section FiniteLinear

variable (k : Type w) [Field k] (L : Type u) [Category.{w} L] [Preadditive L] [Linear k L]

/-- Existence over vector spaces, up to equivalence: every finite linear category is
equivalent, by an additive linear functor, to the category of finitely generated modules
over a finite-dimensional algebra, which is a bimodule category over the finite-dimensional
vector spaces with both actions right exact and linear in each variable. -/
theorem exists_equivalence_bilinearBimoduleCategory [IsFiniteAbelian k L] :
    ∃ (A : Type w) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A)
      (e : L ≌ FGModuleCat.{w} A), e.functor.Additive ∧ e.functor.Linear k ∧
        Nonempty (BilinearBimoduleCategory k (FGModuleCat.{w} k) (FGModuleCat.{w} k)
          (FGModuleCat.{w} A)) := by
  obtain ⟨A, hR, hA, hF, e, h1, h2⟩ := IsFiniteAbelian.exists_equivalence_fgModuleCat k L
  exact ⟨A, hR, hA, hF, e, h1, h2, ⟨BilinearBimoduleCategory.fgModuleCat k A⟩⟩

end FiniteLinear

section FunctorCategory

variable (M N : Type u) [Category.{v} M] [Category.{v} N]

attribute [local instance] endofunctorMonoidalCategory

/-- The endofunctors of `M`, with composition as tensor product, act on the left on the
functors from `M` to `N` by composition before the functor. -/
@[instance_reducible]
def precompLeftAction : MonoidalLeftAction (M ⥤ M) (M ⥤ N) where
  actionObj φ F := φ ⋙ F
  actionHomLeft f F := Functor.whiskerRight f F
  actionHomRight φ _ _ g := Functor.whiskerLeft φ g
  actionAssocIso φ φ' F := Functor.associator φ φ' F
  actionUnitIso F := Functor.leftUnitor F
  actionAssocIso_hom_naturality f g h := by
    ext m
    simp [← Functor.map_comp]
  whiskerLeft_actionHomLeft φ _ _ f F := by
    ext m
    simp
  whiskerRight_actionHomLeft φ f F := by
    ext m
    simp

/-- The endofunctors of `N`, with composition as tensor product, act on the right on the
functors from `M` to `N` by composition after the functor. -/
@[instance_reducible]
def postcompRightAction : MonoidalRightAction (N ⥤ N) (M ⥤ N) where
  actionObj F ψ := F ⋙ ψ
  actionHomLeft g ψ := Functor.whiskerRight g ψ
  actionHomRight F _ _ f := Functor.whiskerLeft F f
  actionAssocIso F ψ ψ' := (Functor.associator F ψ ψ').symm
  actionUnitIso F := Functor.rightUnitor F

attribute [local instance] precompLeftAction postcompRightAction

@[local simp] theorem precompLeftAction_actionObj_obj (φ : M ⥤ M) (F : M ⥤ N) (m : M) :
    (φ ⊙ₗ F).obj m = F.obj (φ.obj m) := rfl

@[local simp] theorem precompLeftAction_actionObj_map (φ : M ⥤ M) (F : M ⥤ N) {m m' : M}
    (f : m ⟶ m') : (φ ⊙ₗ F).map f = F.map (φ.map f) := rfl

@[local simp] theorem postcompRightAction_actionObj_obj (F : M ⥤ N) (ψ : N ⥤ N) (m : M) :
    (F ⊙ᵣ ψ).obj m = ψ.obj (F.obj m) := rfl

@[local simp] theorem postcompRightAction_actionObj_map (F : M ⥤ N) (ψ : N ⥤ N) {m m' : M}
    (f : m ⟶ m') : (F ⊙ᵣ ψ).map f = ψ.map (F.map f) := rfl

@[local simp] theorem precompLeftAction_actionHomLeft_app {φ φ' : M ⥤ M} (f : φ ⟶ φ')
    (F : M ⥤ N) (m : M) : (f ⊵ₗ F).app m = F.map (f.app m) := rfl

@[local simp] theorem precompLeftAction_actionHomRight_app (φ : M ⥤ M) {F F' : M ⥤ N}
    (g : F ⟶ F') (m : M) : (φ ⊴ₗ g).app m = g.app (φ.obj m) := rfl

@[local simp] theorem precompLeftAction_actionAssocIso_hom_app (φ φ' : M ⥤ M) (F : M ⥤ N)
    (m : M) : (αₗ φ φ' F).hom.app m = 𝟙 (F.obj (φ'.obj (φ.obj m))) := rfl

@[local simp] theorem precompLeftAction_actionUnitIso_hom_app (F : M ⥤ N) (m : M) :
    (λₗ[M ⥤ M] F).hom.app m = 𝟙 (F.obj m) := rfl

@[local simp] theorem postcompRightAction_actionHomLeft_app {F F' : M ⥤ N} (g : F ⟶ F')
    (ψ : N ⥤ N) (m : M) : (g ⊵ᵣ ψ).app m = ψ.map (g.app m) := rfl

@[local simp] theorem postcompRightAction_actionHomRight_app (F : M ⥤ N) {ψ ψ' : N ⥤ N}
    (f : ψ ⟶ ψ') (m : M) : (F ⊴ᵣ f).app m = f.app (F.obj m) := rfl

@[local simp] theorem postcompRightAction_actionAssocIso_hom_app (F : M ⥤ N) (ψ ψ' : N ⥤ N)
    (m : M) : (αᵣ F ψ ψ').hom.app m = 𝟙 (ψ'.obj (ψ.obj (F.obj m))) := rfl

@[local simp] theorem postcompRightAction_actionUnitIso_hom_app (F : M ⥤ N) (m : M) :
    (ρᵣ[N ⥤ N] F).hom.app m = 𝟙 (F.obj m) := rfl

/-- The functors from `M` to `N` form a bimodule category over the endofunctors of `M`,
acting by composition before, and the endofunctors of `N`, acting by composition after:
the middle associator is the associativity of composition of functors. -/
@[instance_reducible]
def functorBimoduleCategory : BimoduleCategory (M ⥤ M) (N ⥤ N) (M ⥤ N) where
  middleAssocIso φ F ψ := Functor.associator φ F ψ
  middleAssocIso_hom_naturality f g h := by
    ext m
    simp [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def]
  pentagon_left φ φ' F ψ := by
    ext m
    simp
  pentagon_right φ F ψ ψ' := by
    ext m
    simp
  triangle_left F ψ := by
    ext m
    simp
  triangle_right φ F := by
    ext m
    simp

/-- The middle associator of the bimodule category of functors has identity components. -/
theorem functorBimoduleCategory_middleAssocIso_hom_app (φ : M ⥤ M) (F : M ⥤ N) (ψ : N ⥤ N)
    (m : M) :
    ((functorBimoduleCategory M N).middleAssocIso φ F ψ).hom.app m =
      𝟙 (ψ.obj (F.obj (φ.obj m))) :=
  rfl

end FunctorCategory

section FunctorNotLinear

attribute [local instance] endofunctorMonoidalCategory precompLeftAction postcompRightAction

variable (k : Type u) [Field k]

/-- The bimodule category of all functors between vector spaces is not linear: composition
before a functor that is not additive, such as a constant functor, is not additive in the
endofunctor. So the linearity of the actions is a condition in addition to the structure
`TensorCat.BimoduleCategory`. -/
theorem not_isRightExactBilinear_precompLeftAction :
    ¬ IsRightExactBilinear k (MonoidalLeftAction.curriedAction
      (ModuleCat.{u} k ⥤ ModuleCat.{u} k) (ModuleCat.{u} k ⥤ ModuleCat.{u} k)) := by
  rintro ⟨-, h⟩
  obtain ⟨hadd, -, -⟩ := h ((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k k))
  have h0 := ((MonoidalLeftAction.curriedAction (ModuleCat.{u} k ⥤ ModuleCat.{u} k)
    (ModuleCat.{u} k ⥤ ModuleCat.{u} k)).flip.obj
      ((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k k))).map_zero
        (𝟭 (ModuleCat.{u} k)) (𝟭 (ModuleCat.{u} k))
  have h1 : (𝟙 (ModuleCat.of k k) : ModuleCat.of k k ⟶ ModuleCat.of k k) = 0 :=
    congrArg (fun t => t.app (ModuleCat.of k k)) h0
  exact one_ne_zero (congrArg (fun t => t.hom (1 : k)) h1)

/-- No bimodule category with both actions right exact and linear in each variable has
composition before a functor, on all functors between vector spaces, as its left action. -/
theorem not_exists_bilinearBimoduleCategory_precompLeftAction :
    ¬ ∃ Y : BilinearBimoduleCategory k (ModuleCat.{u} k ⥤ ModuleCat.{u} k)
        (ModuleCat.{u} k ⥤ ModuleCat.{u} k) (ModuleCat.{u} k ⥤ ModuleCat.{u} k),
      Y.leftAction = precompLeftAction (ModuleCat.{u} k) (ModuleCat.{u} k) := by
  rintro ⟨Y, hY⟩
  have h := Y.left_bilinear
  rw [hY] at h
  exact not_isRightExactBilinear_precompLeftAction k h

end FunctorNotLinear

section ModuleFunctorCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- A module functor between left module categories over `C`: a functor `F` with
isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`, natural in both variables, compatible with the
associativity and unit isomorphisms of the two actions. -/
structure ModuleFunctor (M N : Type u) [Category.{v} M] [Category.{v} N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] where
  /-- The underlying functor. -/
  functor : M ⥤ N
  /-- The isomorphism `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`. -/
  lin (c : C) (m : M) : functor.obj (c ⊙ₗ m) ≅ c ⊙ₗ functor.obj m
  lin_naturality {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m') :
    functor.map (f ⊙ₗₘ g) ≫ (lin c' m').hom = (lin c m).hom ≫ (f ⊙ₗₘ functor.map g)
  lin_assoc (c c' : C) (m : M) :
    functor.map (αₗ c c' m).hom ≫ (lin c (c' ⊙ₗ m)).hom ≫ (c ⊴ₗ (lin c' m).hom) =
      (lin (c ⊗ c') m).hom ≫ (αₗ c c' (functor.obj m)).hom
  lin_unit (m : M) :
    (lin (𝟙_ C) m).hom ≫ (λₗ[C] (functor.obj m)).hom = functor.map (λₗ[C] m).hom

variable {C}
variable {M N P Q : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P] [Category.{v} Q]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] [MonoidalLeftAction C P]
  [MonoidalLeftAction C Q]

/-- A transformation of module functors: a natural transformation compatible with the
isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`. -/
structure ModuleFunctor.Hom (F G : ModuleFunctor C M N) where
  /-- The underlying natural transformation. -/
  natTrans : F.functor ⟶ G.functor
  comm (c : C) (m : M) :
    natTrans.app (c ⊙ₗ m) ≫ (G.lin c m).hom = (F.lin c m).hom ≫ (c ⊴ₗ natTrans.app m)

theorem ModuleFunctor.lin_naturality_left (F : ModuleFunctor C M N) {c c' : C} (f : c ⟶ c')
    (m : M) :
    F.functor.map (f ⊵ₗ m) ≫ (F.lin c' m).hom = (F.lin c m).hom ≫ (f ⊵ₗ F.functor.obj m) := by
  simpa using F.lin_naturality f (𝟙 m)

theorem ModuleFunctor.lin_naturality_right (F : ModuleFunctor C M N) (c : C) {m m' : M}
    (g : m ⟶ m') :
    F.functor.map (c ⊴ₗ g) ≫ (F.lin c m').hom = (F.lin c m).hom ≫ (c ⊴ₗ F.functor.map g) := by
  simpa using F.lin_naturality (𝟙 c) g

/-- Module functors and their transformations form a category. -/
@[instance_reducible]
def ModuleFunctor.category : Category (ModuleFunctor C M N) where
  Hom := ModuleFunctor.Hom
  id F := ⟨𝟙 F.functor, fun c m => by simp⟩
  comp σ τ := ⟨σ.natTrans ≫ τ.natTrans, fun c m => by
    simp [τ.comm, reassoc_of% σ.comm]⟩

attribute [local instance] ModuleFunctor.category

theorem ModuleFunctor.hom_ext {F G : ModuleFunctor C M N} {σ τ : F ⟶ G}
    (h : ∀ m, σ.natTrans.app m = τ.natTrans.app m) : σ = τ := by
  obtain ⟨σ, hσ⟩ := σ
  obtain ⟨τ, hτ⟩ := τ
  have : σ = τ := NatTrans.ext (funext h)
  subst this
  rfl

@[local simp] theorem ModuleFunctor.id_natTrans_app (F : ModuleFunctor C M N) (m : M) :
    (ModuleFunctor.Hom.natTrans (𝟙 F)).app m = 𝟙 (F.functor.obj m) := rfl

@[local simp] theorem ModuleFunctor.comp_natTrans_app {F G H : ModuleFunctor C M N}
    (σ : F ⟶ G) (τ : G ⟶ H) (m : M) :
    (σ ≫ τ).natTrans.app m = σ.natTrans.app m ≫ τ.natTrans.app m := rfl

/-- An isomorphism of module functors from a natural isomorphism of the underlying functors
that is compatible with the isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`. -/
def ModuleFunctor.isoMk {F G : ModuleFunctor C M N} (e : F.functor ≅ G.functor)
    (h : ∀ (c : C) (m : M),
      e.hom.app (c ⊙ₗ m) ≫ (G.lin c m).hom = (F.lin c m).hom ≫ (c ⊴ₗ e.hom.app m)) :
    F ≅ G where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun c m => by
    rw [← cancel_epi (e.hom.app (c ⊙ₗ m)), reassoc_of% h c m,
      ← MonoidalLeftAction.actionHomRight_comp]
    simp⟩
  hom_inv_id := ModuleFunctor.hom_ext fun m => by simp
  inv_hom_id := ModuleFunctor.hom_ext fun m => by simp

/-- The functor forgetting the module structure of a module functor. -/
def ModuleFunctor.forget : ModuleFunctor C M N ⥤ (M ⥤ N) where
  obj F := F.functor
  map σ := σ.natTrans

/-- A module functor carries the structure of an oplax linear functor in the sense of
Mathlib, with the isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m` as its maps. -/
@[instance_reducible]
def ModuleFunctor.oplaxLeftLinear (F : ModuleFunctor C M N) : F.functor.OplaxLeftLinear C where
  δₗ c m := (F.lin c m).hom
  δₗ_naturality_left f m := F.lin_naturality_left f m
  δₗ_naturality_right c _ _ g := F.lin_naturality_right c g
  δₗ_associativity c c' m := (F.lin_assoc c c' m).symm
  δₗ_unitality_inv m := by
    rw [← F.functor.mapIso_inv, Iso.eq_inv_comp, Functor.mapIso_hom, ← F.lin_unit m,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The composite of two module functors: the isomorphism of the composite is
`G (F (c ⊙ₗ m)) ≅ G (c ⊙ₗ F m) ≅ c ⊙ₗ G (F m)`. -/
def ModuleFunctor.comp (F : ModuleFunctor C M N) (G : ModuleFunctor C N P) :
    ModuleFunctor C M P where
  functor := F.functor ⋙ G.functor
  lin c m := G.functor.mapIso (F.lin c m) ≪≫ G.lin c (F.functor.obj m)
  lin_naturality f g := by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← G.functor.map_comp_assoc, F.lin_naturality, G.functor.map_comp_assoc,
      G.lin_naturality]
  lin_assoc c c' m := by
    have h1 := G.lin_naturality_right c (F.lin c' m).hom
    have h2 := congrArg (fun t => G.functor.map t) (F.lin_assoc c c' m)
    have h3 := G.lin_assoc c c' (F.functor.obj m)
    simp only [Functor.map_comp] at h2
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [← reassoc_of% h1, reassoc_of% h2, h3]
  lin_unit m := by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [G.lin_unit, ← G.functor.map_comp, F.lin_unit]

/-- The identity module functor. -/
def ModuleFunctor.id (C : Type u) [Category.{v} C] [MonoidalCategory C] (M : Type u)
    [Category.{v} M] [MonoidalLeftAction C M] : ModuleFunctor C M M where
  functor := 𝟭 M
  lin c m := Iso.refl _
  lin_naturality f g := by simp
  lin_assoc c c' m := by simp
  lin_unit m := by simp

@[local simp] theorem ModuleFunctor.comp_functor (F : ModuleFunctor C M N)
    (G : ModuleFunctor C N P) : (F.comp G).functor = F.functor ⋙ G.functor := rfl

@[local simp] theorem ModuleFunctor.comp_lin_hom (F : ModuleFunctor C M N)
    (G : ModuleFunctor C N P) (c : C) (m : M) :
    ((F.comp G).lin c m).hom =
      G.functor.map (F.lin c m).hom ≫ (G.lin c (F.functor.obj m)).hom := rfl

@[local simp] theorem ModuleFunctor.id_functor : (ModuleFunctor.id C M).functor = 𝟭 M := rfl

@[local simp] theorem ModuleFunctor.id_lin_hom (c : C) (m : M) :
    ((ModuleFunctor.id C M).lin c m).hom = 𝟙 (c ⊙ₗ m) := rfl

/-- Composition with a module functor before a transformation of module functors. -/
def ModuleFunctor.whiskerLeft (F : ModuleFunctor C M N) {G G' : ModuleFunctor C N P}
    (τ : G ⟶ G') : F.comp G ⟶ F.comp G' :=
  ⟨Functor.whiskerLeft F.functor τ.natTrans, fun c m => by
    simp only [ModuleFunctor.comp_functor, Functor.comp_obj, Functor.whiskerLeft_app,
      ModuleFunctor.comp_lin_hom, Category.assoc]
    rw [← τ.comm c (F.functor.obj m)]
    simp⟩

/-- Composition with a module functor after a transformation of module functors. -/
def ModuleFunctor.whiskerRight {F F' : ModuleFunctor C M N} (σ : F ⟶ F')
    (G : ModuleFunctor C N P) : F.comp G ⟶ F'.comp G :=
  ⟨Functor.whiskerRight σ.natTrans G.functor, fun c m => by
    simp only [ModuleFunctor.comp_functor, Functor.comp_obj, Functor.whiskerRight_app,
      ModuleFunctor.comp_lin_hom, Category.assoc]
    rw [← G.functor.map_comp_assoc, σ.comm c m, G.functor.map_comp_assoc,
      G.lin_naturality_right]⟩

@[local simp] theorem ModuleFunctor.whiskerLeft_natTrans_app (F : ModuleFunctor C M N)
    {G G' : ModuleFunctor C N P} (τ : G ⟶ G') (m : M) :
    (F.whiskerLeft τ).natTrans.app m = τ.natTrans.app (F.functor.obj m) := rfl

@[local simp] theorem ModuleFunctor.whiskerRight_natTrans_app {F F' : ModuleFunctor C M N}
    (σ : F ⟶ F') (G : ModuleFunctor C N P) (m : M) :
    (ModuleFunctor.whiskerRight σ G).natTrans.app m = G.functor.map (σ.natTrans.app m) := rfl

/-- Composition of module functors is associative up to the isomorphism with identity
components. -/
def ModuleFunctor.assocIso (F : ModuleFunctor C M N) (G : ModuleFunctor C N P)
    (H : ModuleFunctor C P Q) : (F.comp G).comp H ≅ F.comp (G.comp H) :=
  ModuleFunctor.isoMk (Functor.associator F.functor G.functor H.functor) fun c m => by simp

/-- The identity module functor is a unit for composition on the left. -/
def ModuleFunctor.leftUnitIso (F : ModuleFunctor C M N) : (ModuleFunctor.id C M).comp F ≅ F :=
  ModuleFunctor.isoMk (Functor.leftUnitor F.functor) fun c m => by simp

/-- The identity module functor is a unit for composition on the right. -/
def ModuleFunctor.rightUnitIso (F : ModuleFunctor C M N) : F.comp (ModuleFunctor.id C N) ≅ F :=
  ModuleFunctor.isoMk (Functor.rightUnitor F.functor) fun c m => by simp

@[local simp] theorem ModuleFunctor.assocIso_hom_natTrans_app (F : ModuleFunctor C M N)
    (G : ModuleFunctor C N P) (H : ModuleFunctor C P Q) (m : M) :
    (F.assocIso G H).hom.natTrans.app m = 𝟙 _ := rfl

@[local simp] theorem ModuleFunctor.assocIso_inv_natTrans_app (F : ModuleFunctor C M N)
    (G : ModuleFunctor C N P) (H : ModuleFunctor C P Q) (m : M) :
    (F.assocIso G H).inv.natTrans.app m = 𝟙 _ := rfl

@[local simp] theorem ModuleFunctor.leftUnitIso_hom_natTrans_app (F : ModuleFunctor C M N)
    (m : M) : F.leftUnitIso.hom.natTrans.app m = 𝟙 _ := rfl

@[local simp] theorem ModuleFunctor.leftUnitIso_inv_natTrans_app (F : ModuleFunctor C M N)
    (m : M) : F.leftUnitIso.inv.natTrans.app m = 𝟙 _ := rfl

@[local simp] theorem ModuleFunctor.rightUnitIso_hom_natTrans_app (F : ModuleFunctor C M N)
    (m : M) : F.rightUnitIso.hom.natTrans.app m = 𝟙 _ := rfl

@[local simp] theorem ModuleFunctor.rightUnitIso_inv_natTrans_app (F : ModuleFunctor C M N)
    (m : M) : F.rightUnitIso.inv.natTrans.app m = 𝟙 _ := rfl

section Monoidal

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]
variable (M N : Type u) [Category.{v} M] [Category.{v} N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]

attribute [local instance] endofunctorMonoidalCategory ModuleFunctor.category

/-- The tensor product of module endofunctors is composition, in the order `F ⊗ G = F ⋙ G`
of the endofunctors of a category. -/
@[instance_reducible]
def ModuleFunctor.monoidalCategoryStruct : MonoidalCategoryStruct (ModuleFunctor C M M) where
  tensorObj F G := F.comp G
  whiskerLeft F _ _ τ := F.whiskerLeft τ
  whiskerRight σ G := ModuleFunctor.whiskerRight σ G
  tensorUnit := ModuleFunctor.id C M
  associator F G H := F.assocIso G H
  leftUnitor F := F.leftUnitIso
  rightUnitor F := F.rightUnitIso

attribute [local instance] ModuleFunctor.monoidalCategoryStruct

@[local simp] theorem ModuleFunctor.tensorObj_eq (F G : ModuleFunctor C M M) :
    F ⊗ G = F.comp G := rfl

@[local simp] theorem ModuleFunctor.tensorUnit_eq :
    𝟙_ (ModuleFunctor C M M) = ModuleFunctor.id C M := rfl

@[local simp] theorem ModuleFunctor.whiskerLeft_eq (F : ModuleFunctor C M M)
    {G G' : ModuleFunctor C M M} (τ : G ⟶ G') : F ◁ τ = F.whiskerLeft τ := rfl

@[local simp] theorem ModuleFunctor.whiskerRight_eq {F F' : ModuleFunctor C M M} (σ : F ⟶ F')
    (G : ModuleFunctor C M M) : σ ▷ G = ModuleFunctor.whiskerRight σ G := rfl

@[local simp] theorem ModuleFunctor.tensorHom_eq {F F' G G' : ModuleFunctor C M M}
    (σ : F ⟶ F') (τ : G ⟶ G') :
    σ ⊗ₘ τ = ModuleFunctor.whiskerRight σ G ≫ F'.whiskerLeft τ := rfl

@[local simp] theorem ModuleFunctor.associator_eq (F G H : ModuleFunctor C M M) :
    α_ F G H = F.assocIso G H := rfl

@[local simp] theorem ModuleFunctor.leftUnitor_eq (F : ModuleFunctor C M M) :
    λ_ F = F.leftUnitIso := rfl

@[local simp] theorem ModuleFunctor.rightUnitor_eq (F : ModuleFunctor C M M) :
    ρ_ F = F.rightUnitIso := rfl

theorem ModuleFunctor.forget_faithful :
    (ModuleFunctor.forget (C := C) (M := M) (N := N)).Faithful where
  map_injective h := ModuleFunctor.hom_ext fun m => congrArg (fun t => t.app m) h

attribute [local instance] ModuleFunctor.forget_faithful

@[local simp] theorem ModuleFunctor.forget_obj (F : ModuleFunctor C M N) :
    (ModuleFunctor.forget (C := C)).obj F = F.functor := rfl

@[local simp] theorem ModuleFunctor.forget_map {F G : ModuleFunctor C M N} (σ : F ⟶ G) :
    (ModuleFunctor.forget (C := C)).map σ = σ.natTrans := rfl

/-- The functor forgetting the module structure carries composition of module endofunctors
to composition of endofunctors. -/
def ModuleFunctor.inducingFunctorData :
    Monoidal.InducingFunctorData (ModuleFunctor.forget (C := C) (M := M) (N := M)) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq F _ _ τ := by
    ext m
    simp
  whiskerRight_eq σ G := by
    ext m
    simp
  tensorHom_eq σ τ := by
    ext m
    simp
  associator_eq F G H := by
    ext m
    simp
  leftUnitor_eq F := by
    ext m
    simp
  rightUnitor_eq F := by
    ext m
    simp

/-- The module endofunctors of a left module category form a monoidal category under
composition. -/
@[instance_reducible]
def ModuleFunctor.monoidalCategory : MonoidalCategory (ModuleFunctor C M M) :=
  Monoidal.induced (ModuleFunctor.forget (C := C) (M := M) (N := M))
    (ModuleFunctor.inducingFunctorData C M)

attribute [local instance] ModuleFunctor.monoidalCategory

/-- The module endofunctors of `M` act on the left on the module functors from `M` to `N`,
by composition before the functor. -/
@[instance_reducible]
def ModuleFunctor.precompLeftAction :
    MonoidalLeftAction (ModuleFunctor C M M) (ModuleFunctor C M N) where
  actionObj φ F := φ.comp F
  actionHomLeft f F := ModuleFunctor.whiskerRight f F
  actionHomRight φ _ _ g := φ.whiskerLeft g
  actionAssocIso φ φ' F := φ.assocIso φ' F
  actionUnitIso F := F.leftUnitIso
  actionHomRight_id φ F := ModuleFunctor.hom_ext fun m => by simp
  id_actionHomLeft φ F := ModuleFunctor.hom_ext fun m => by simp
  actionHom_comp f f' g g' := ModuleFunctor.hom_ext fun m => by simp
  actionAssocIso_hom_naturality f g h := ModuleFunctor.hom_ext fun m => by
    simp [← Functor.map_comp]
  actionUnitIso_hom_naturality g := ModuleFunctor.hom_ext fun m => by simp
  whiskerRight_actionHomLeft φ f F := ModuleFunctor.hom_ext fun m => by simp
  whiskerLeft_actionHomLeft φ _ _ f F := ModuleFunctor.hom_ext fun m => by simp
  associator_actionHom φ φ' φ'' F := ModuleFunctor.hom_ext fun m => by simp
  leftUnitor_actionHom φ F := ModuleFunctor.hom_ext fun m => by simp
  rightUnitor_actionHom φ F := ModuleFunctor.hom_ext fun m => by simp

/-- The module endofunctors of `N` act on the right on the module functors from `M` to `N`,
by composition after the functor. -/
@[instance_reducible]
def ModuleFunctor.postcompRightAction :
    MonoidalRightAction (ModuleFunctor C N N) (ModuleFunctor C M N) where
  actionObj F ψ := F.comp ψ
  actionHomLeft g ψ := ModuleFunctor.whiskerRight g ψ
  actionHomRight F _ _ f := F.whiskerLeft f
  actionAssocIso F ψ ψ' := (F.assocIso ψ ψ').symm
  actionUnitIso F := F.rightUnitIso
  actionHomRight_id ψ F := ModuleFunctor.hom_ext fun m => by simp
  id_actionHomLeft ψ F := ModuleFunctor.hom_ext fun m => by simp
  actionHom_comp f f' g g' := ModuleFunctor.hom_ext fun m => by simp
  actionAssocIso_hom_naturality f g h := ModuleFunctor.hom_ext fun m => by
    simp [← Functor.map_comp]
  actionUnitIso_hom_naturality g := ModuleFunctor.hom_ext fun m => by simp
  actionHomRight_whiskerRight f ψ F := ModuleFunctor.hom_ext fun m => by simp
  whiskerRight_actionHomLeft ψ _ _ f F := ModuleFunctor.hom_ext fun m => by simp
  actionHom_associator ψ ψ' ψ'' F := ModuleFunctor.hom_ext fun m => by simp
  actionHom_leftUnitor ψ F := ModuleFunctor.hom_ext fun m => by simp
  actionHom_rightUnitor ψ F := ModuleFunctor.hom_ext fun m => by simp

attribute [local instance] ModuleFunctor.precompLeftAction ModuleFunctor.postcompRightAction

@[local simp] theorem ModuleFunctor.leftActionObj_eq (φ : ModuleFunctor C M M)
    (F : ModuleFunctor C M N) : φ ⊙ₗ F = φ.comp F := rfl

@[local simp] theorem ModuleFunctor.rightActionObj_eq (F : ModuleFunctor C M N)
    (ψ : ModuleFunctor C N N) : F ⊙ᵣ ψ = F.comp ψ := rfl

@[local simp] theorem ModuleFunctor.leftActionHomLeft_eq {φ φ' : ModuleFunctor C M M}
    (f : φ ⟶ φ') (F : ModuleFunctor C M N) : f ⊵ₗ F = ModuleFunctor.whiskerRight f F := rfl

@[local simp] theorem ModuleFunctor.leftActionHomRight_eq (φ : ModuleFunctor C M M)
    {F F' : ModuleFunctor C M N} (g : F ⟶ F') : φ ⊴ₗ g = φ.whiskerLeft g := rfl

@[local simp] theorem ModuleFunctor.rightActionHomLeft_eq {F F' : ModuleFunctor C M N}
    (g : F ⟶ F') (ψ : ModuleFunctor C N N) : g ⊵ᵣ ψ = ModuleFunctor.whiskerRight g ψ := rfl

@[local simp] theorem ModuleFunctor.rightActionHomRight_eq (F : ModuleFunctor C M N)
    {ψ ψ' : ModuleFunctor C N N} (h : ψ ⟶ ψ') : F ⊴ᵣ h = F.whiskerLeft h := rfl

@[local simp] theorem ModuleFunctor.leftActionAssocIso_eq (φ φ' : ModuleFunctor C M M)
    (F : ModuleFunctor C M N) : αₗ φ φ' F = φ.assocIso φ' F := rfl

@[local simp] theorem ModuleFunctor.leftActionUnitIso_eq (F : ModuleFunctor C M N) :
    λₗ[ModuleFunctor C M M] F = F.leftUnitIso := rfl

@[local simp] theorem ModuleFunctor.rightActionAssocIso_eq (F : ModuleFunctor C M N)
    (ψ ψ' : ModuleFunctor C N N) : αᵣ F ψ ψ' = (F.assocIso ψ ψ').symm := rfl

@[local simp] theorem ModuleFunctor.rightActionUnitIso_eq (F : ModuleFunctor C M N) :
    ρᵣ[ModuleFunctor C N N] F = F.rightUnitIso := rfl

/-- Module functors: the module functors from `M` to `N` form a bimodule category over the
module endofunctors of `M`, acting by composition before, and the module endofunctors of
`N`, acting by composition after. The middle associator is the associativity of
composition. -/
@[instance_reducible]
def ModuleFunctor.bimoduleCategory :
    BimoduleCategory (ModuleFunctor C M M) (ModuleFunctor C N N) (ModuleFunctor C M N) where
  middleAssocIso φ F ψ := φ.assocIso F ψ
  middleAssocIso_hom_naturality f g h := ModuleFunctor.hom_ext fun m => by
    simp [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def]
  pentagon_left φ φ' F ψ := ModuleFunctor.hom_ext fun m => by simp
  pentagon_right φ F ψ ψ' := ModuleFunctor.hom_ext fun m => by simp
  triangle_left F ψ := ModuleFunctor.hom_ext fun m => by simp
  triangle_right φ F := ModuleFunctor.hom_ext fun m => by simp

/-- In the bimodule category of module functors, `φ ⊙ₗ F ⊙ᵣ ψ` is the composite of `φ`, `F`
and `ψ`, in this order. -/
theorem ModuleFunctor.actionObj_functor (φ : ModuleFunctor C M M) (F : ModuleFunctor C M N)
    (ψ : ModuleFunctor C N N) :
    ((φ ⊙ₗ F) ⊙ᵣ ψ).functor = (φ.functor ⋙ F.functor) ⋙ ψ.functor :=
  rfl

/-- The module structure of `φ ⊙ₗ F ⊙ᵣ ψ` is the composite of those of `φ`, `F` and `ψ`. -/
theorem ModuleFunctor.actionObj_lin_hom (φ : ModuleFunctor C M M) (F : ModuleFunctor C M N)
    (ψ : ModuleFunctor C N N) (c : C) (m : M) :
    (((φ ⊙ₗ F) ⊙ᵣ ψ).lin c m).hom =
      ψ.functor.map (F.functor.map (φ.lin c m).hom ≫ (F.lin c (φ.functor.obj m)).hom) ≫
        (ψ.lin c (F.functor.obj (φ.functor.obj m))).hom :=
  rfl

/-- The middle associator of the bimodule category of module functors has identity
components. -/
theorem ModuleFunctor.bimoduleCategory_middleAssocIso_hom_app (φ : ModuleFunctor C M M)
    (F : ModuleFunctor C M N) (ψ : ModuleFunctor C N N) (m : M) :
    ((ModuleFunctor.bimoduleCategory C M N).middleAssocIso φ F ψ).hom.natTrans.app m =
      𝟙 (ψ.functor.obj (F.functor.obj (φ.functor.obj m))) :=
  rfl

/-- Forgetting the module structures carries the middle associator of the bimodule category
of module functors to that of the bimodule category of all functors. -/
theorem ModuleFunctor.forget_map_middleAssocIso_hom (φ : ModuleFunctor C M M)
    (F : ModuleFunctor C M N) (ψ : ModuleFunctor C N N) :
    (ModuleFunctor.forget (C := C)).map
        ((ModuleFunctor.bimoduleCategory C M N).middleAssocIso φ F ψ).hom =
      ((functorBimoduleCategory M N).middleAssocIso φ.functor F.functor ψ.functor).hom :=
  rfl

end Monoidal

section RightAction

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- In a bimodule category the right action of an object `d` is a module functor for the left
action, through the middle associator: its naturality, the pentagon for the left action and
the triangle for the unit of the left action are the three laws of a module functor. -/
def BimoduleCategory.rightActionModuleFunctor (d : D) : ModuleFunctor C M M where
  functor :=
    { obj := fun m => m ⊙ᵣ d
      map := fun g => g ⊵ᵣ d }
  lin c m := BimoduleCategory.middleAssocIso c m d
  lin_naturality f g := by
    simpa using BimoduleCategory.middleAssocIso_hom_naturality f g (𝟙 d)
  lin_assoc c c' m := BimoduleCategory.pentagon_left c c' m d
  lin_unit m := BimoduleCategory.triangle_left m d

/-- The pentagon for the right action says that the isomorphisms
`(m ⊙ᵣ d) ⊙ᵣ d' ≅ m ⊙ᵣ (d ⊗ d')` form an isomorphism of module functors, from the composite
of the right actions of `d` and of `d'` to the right action of `d ⊗ d'`. -/
def BimoduleCategory.rightActionCompIso (d d' : D) :
    (BimoduleCategory.rightActionModuleFunctor (C := C) (M := M) d).comp
        (BimoduleCategory.rightActionModuleFunctor d') ≅
      BimoduleCategory.rightActionModuleFunctor (d ⊗ d') :=
  ModuleFunctor.isoMk
    (NatIso.ofComponents (fun m => (αᵣ m d d').symm) fun {m m'} g => by
      have h := MonoidalRightAction.actionAssocIso_hom_naturality g (𝟙 d) (𝟙 d')
      simp only [MonoidalRightAction.actionHom_id, tensorHom_id, id_whiskerRight] at h
      simp only [ModuleFunctor.comp_functor, Functor.comp_obj, Functor.comp_map, Iso.symm_hom]
      change ((g ⊵ᵣ d) ⊵ᵣ d') ≫ (αᵣ m' d d').inv = (αᵣ m d d').inv ≫ (g ⊵ᵣ (d ⊗ d'))
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact h.symm)
    fun c m => by
      have h := BimoduleCategory.pentagon_right c m d d'
      change (αᵣ (c ⊙ₗ m) d d').inv ≫ (BimoduleCategory.middleAssocIso c m (d ⊗ d')).hom =
        (((BimoduleCategory.middleAssocIso c m d).hom ⊵ᵣ d') ≫
          (BimoduleCategory.middleAssocIso c (m ⊙ᵣ d) d').hom) ≫ (c ⊴ₗ (αᵣ m d d').inv)
      rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Category.assoc _ _
        (BimoduleCategory.middleAssocIso c (m ⊙ᵣ d) d').hom, ← h, Category.assoc,
        ← MonoidalLeftAction.actionHomRight_comp]
      simp

/-- The triangle for the unit of the right action says that the isomorphisms `m ⊙ᵣ 𝟙 ≅ m`
form an isomorphism of module functors, from the right action of the unit object to the
identity. -/
def BimoduleCategory.rightActionUnitIso :
    BimoduleCategory.rightActionModuleFunctor (C := C) (M := M) (𝟙_ D) ≅ ModuleFunctor.id C M :=
  ModuleFunctor.isoMk
    (NatIso.ofComponents (fun m => ρᵣ m) fun {m m'} g =>
      (MonoidalRightAction.actionUnitIso_hom_naturality g).symm)
    fun c m => by
      change (ρᵣ (c ⊙ₗ m)).hom ≫ 𝟙 _ =
        (BimoduleCategory.middleAssocIso c m (𝟙_ D)).hom ≫ (c ⊴ₗ (ρᵣ m).hom)
      rw [Category.comp_id]
      exact (BimoduleCategory.triangle_right c m).symm

end RightAction

section RegularRightAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] endofunctorMonoidalCategory ModuleFunctor.category
  ModuleFunctor.monoidalCategoryStruct ModuleFunctor.monoidalCategory
  ModuleFunctor.precompLeftAction ModuleFunctor.postcompRightAction

/-- For a monoidal category over itself the right action of `d` is the module functor
`- ⊗ d`, whose module structure is the associator. -/
theorem regular_rightActionModuleFunctor_lin (d x c : C) :
    (BimoduleCategory.rightActionModuleFunctor (C := C) (M := C) d).lin x c = α_ x c d :=
  rfl

/-- In the bimodule category of the module endofunctors of a monoidal category over itself,
`(- ⊗ d) ⊙ₗ (- ⊗ e) ⊙ᵣ (- ⊗ f)` sends `c` to `((c ⊗ d) ⊗ e) ⊗ f`. -/
theorem regular_rightActionModuleFunctor_actionObj_obj (d e f c : C) :
    ((BimoduleCategory.rightActionModuleFunctor (C := C) (M := C) d ⊙ₗ
          BimoduleCategory.rightActionModuleFunctor (C := C) (M := C) e) ⊙ᵣ
        BimoduleCategory.rightActionModuleFunctor (C := C) (M := C) f).functor.obj c =
      ((c ⊗ d) ⊗ e) ⊗ f :=
  rfl

/-- The module structure of `(- ⊗ d) ⊙ₗ (- ⊗ e) ⊙ᵣ (- ⊗ f)` is composed of three
associators. -/
theorem regular_rightActionModuleFunctor_actionObj_lin_hom (d e f x c : C) :
    (((BimoduleCategory.rightActionModuleFunctor (C := C) (M := C) d ⊙ₗ
            BimoduleCategory.rightActionModuleFunctor (C := C) (M := C) e) ⊙ᵣ
          BimoduleCategory.rightActionModuleFunctor (C := C) (M := C) f).lin x c).hom =
      ((α_ x c d).hom ▷ e ≫ (α_ x (c ⊗ d) e).hom) ▷ f ≫ (α_ x ((c ⊗ d) ⊗ e) f).hom :=
  rfl

end RegularRightAction

end ModuleFunctorCategory

section Pointed

open Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The bimodule category structure on the pointed category of a bicharacter, acted on by
itself on both sides through the tensor product, whose middle associator at `(c, m, d)` is
the unit scalar `ω c m d`. -/
@[instance_reducible]
def Pointed.bimoduleOfScalars (b : Bicharacter G R) (ω : G → G → G → Rˣ)
    (hl : ∀ c c' m d, ω (c + c') m d = ω c (c' + m) d * ω c' m d)
    (hr : ∀ c m d d', ω c m (d + d') = ω c m d * ω c (m + d) d') :
    BimoduleCategory (Pointed b) (Pointed b) (Pointed b) where
  middleAssocIso c m d := isoOfUnit (ω c.deg m.deg d.deg) (add_assoc _ _ _)
  middleAssocIso_hom_naturality f g h := hom_ext (by
    simpa using scalar_mul_family_comm (fun x y z => (ω x y z : R)) f g h)
  pentagon_left c c' m d := hom_ext (by simp [hl])
  pentagon_right c m d d' := hom_ext (by simp [hr])
  triangle_left m d := hom_ext (by
    have h := hl 0 0 m.deg d.deg
    rw [add_zero, zero_add] at h
    simp [mul_eq_left.mp h.symm])
  triangle_right c m := hom_ext (by
    have h := hr c.deg m.deg 0 0
    rw [add_zero, add_zero] at h
    simp [mul_eq_left.mp h.symm])

/-- The middle associator of the bimodule structure given by a family of scalars. -/
theorem Pointed.scalar_middleAssocIso_bimoduleOfScalars (ω : G → G → G → Rˣ)
    (hl : ∀ c c' m d, ω (c + c') m d = ω c (c' + m) d * ω c' m d)
    (hr : ∀ c m d d', ω c m (d + d') = ω c m d * ω c (m + d) d') (c m d : Pointed b) :
    scalar ((bimoduleOfScalars b ω hl hr).middleAssocIso c m d).hom = ω c.deg m.deg d.deg :=
  rfl

/-- In every bimodule structure on the pointed category over itself, the scalars of the
middle associator are multiplicative in the left variable, up to a shift of the middle one. -/
theorem Pointed.scalar_middleAssocIso_tensor_left
    (B : BimoduleCategory (Pointed b) (Pointed b) (Pointed b)) (c c' m d : Pointed b) :
    scalar (B.middleAssocIso (c ⊗ c') m d).hom =
      scalar (B.middleAssocIso c (c' ⊗ m) d).hom * scalar (B.middleAssocIso c' m d).hom := by
  have h := congrArg scalar (B.pentagon_left c c' m d)
  simp only [scalar_comp, scalar_actionHomLeft_right, scalar_actionAssocIso_left_hom,
    scalar_actionHomRight_left, one_mul, mul_one] at h
  exact h.symm

/-- In every bimodule structure on the pointed category over itself, the scalars of the
middle associator are multiplicative in the right variable, up to a shift of the middle
one. -/
theorem Pointed.scalar_middleAssocIso_tensor_right
    (B : BimoduleCategory (Pointed b) (Pointed b) (Pointed b)) (c m d d' : Pointed b) :
    scalar (B.middleAssocIso c m (d ⊗ d')).hom =
      scalar (B.middleAssocIso c m d).hom * scalar (B.middleAssocIso c (m ⊗ d) d').hom := by
  have h := congrArg scalar (B.pentagon_right c m d d')
  simp only [scalar_comp, scalar_actionHomLeft_right, scalar_actionAssocIso_right_hom,
    scalar_actionHomRight_left, one_mul, mul_one] at h
  exact h

/-- Bimodule structures on the pointed category over itself, with prescribed scalars of the
middle associator, exist exactly for the families of scalars that satisfy the two cocycle
conditions coming from the two pentagons. -/
theorem Pointed.exists_bimoduleCategory_iff (ω : G → G → G → Rˣ) :
    (∃ B : BimoduleCategory (Pointed b) (Pointed b) (Pointed b),
        ∀ c m d : Pointed b, scalar (B.middleAssocIso c m d).hom = ω c.deg m.deg d.deg) ↔
      (∀ c c' m d, ω (c + c') m d = ω c (c' + m) d * ω c' m d) ∧
        ∀ c m d d', ω c m (d + d') = ω c m d * ω c (m + d) d' := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨fun c c' m d => Units.ext ?_, fun c m d d' => Units.ext ?_⟩
    · have h := scalar_middleAssocIso_tensor_left B (⟨c⟩ : Pointed b) ⟨c'⟩ ⟨m⟩ ⟨d⟩
      rw [hB, hB, hB] at h
      simpa using h
    · have h := scalar_middleAssocIso_tensor_right B (⟨c⟩ : Pointed b) ⟨m⟩ ⟨d⟩ ⟨d'⟩
      rw [hB, hB, hB] at h
      simpa using h
  · rintro ⟨hl, hr⟩
    exact ⟨bimoduleOfScalars b ω hl hr, fun c m d => rfl⟩

/-- Example: every bicharacter `β` gives a bimodule structure on the pointed category over
itself, with middle associator `β c d` at `(c, m, d)`. -/
theorem Pointed.exists_bimoduleCategory_bicharacter (β : Bicharacter G R) :
    ∃ B : BimoduleCategory (Pointed b) (Pointed b) (Pointed b),
      ∀ c m d : Pointed b, scalar (B.middleAssocIso c m d).hom = β.toFun c.deg d.deg :=
  (exists_bimoduleCategory_iff fun c _ d => β.toFun c d).mpr
    ⟨fun c c' _ d => β.map_add_left c c' d, fun c _ d d' => β.map_add_right c d d'⟩

/-- A constant family of scalars other than `1` is not the middle associator of a bimodule
structure on the pointed category over itself. -/
theorem Pointed.not_exists_bimoduleCategory_const (t : Rˣ) (ht : t ≠ 1) :
    ¬ ∃ B : BimoduleCategory (Pointed b) (Pointed b) (Pointed b),
      ∀ c m d : Pointed b, scalar (B.middleAssocIso c m d).hom = t := by
  intro h
  obtain ⟨hl, -⟩ := (exists_bimoduleCategory_iff (b := b) fun _ _ _ => t).mp h
  exact ht (mul_eq_left.mp (hl 0 0 0 0).symm)

/-- On the integers, the family of signs `(-1) ^ d` for `c = 1` and `1` otherwise satisfies
the cocycle condition of the right pentagon and both unit conditions, but not the condition
of the left pentagon: it is not the middle associator of a bimodule structure. -/
theorem Pointed.not_exists_bimoduleCategory_leftDefect :
    ¬ ∃ B : BimoduleCategory (Pointed (trivialBicharacter ℤ ℤ)) (Pointed (trivialBicharacter ℤ ℤ))
        (Pointed (trivialBicharacter ℤ ℤ)),
      ∀ c m d : Pointed (trivialBicharacter ℤ ℤ), scalar (B.middleAssocIso c m d).hom =
        ((if c.deg = 1 then (-1 : ℤˣ) ^ d.deg else 1 : ℤˣ) : ℤ) := by
  intro h
  obtain ⟨hl, -⟩ := (exists_bimoduleCategory_iff
    (fun c _ d => if c = 1 then (-1 : ℤˣ) ^ d else 1)).mp h
  have := hl 1 2 0 1
  revert this
  decide

/-- On the integers, the family of signs `(-1) ^ c` for `d = 1` and `1` otherwise satisfies
the cocycle condition of the left pentagon and both unit conditions, but not the condition
of the right pentagon: it is not the middle associator of a bimodule structure. -/
theorem Pointed.not_exists_bimoduleCategory_rightDefect :
    ¬ ∃ B : BimoduleCategory (Pointed (trivialBicharacter ℤ ℤ)) (Pointed (trivialBicharacter ℤ ℤ))
        (Pointed (trivialBicharacter ℤ ℤ)),
      ∀ c m d : Pointed (trivialBicharacter ℤ ℤ), scalar (B.middleAssocIso c m d).hom =
        ((if d.deg = 1 then (-1 : ℤˣ) ^ c.deg else 1 : ℤˣ) : ℤ) := by
  intro h
  obtain ⟨-, hr⟩ := (exists_bimoduleCategory_iff
    (fun c _ d => if d = 1 then (-1 : ℤˣ) ^ c else 1)).mp h
  have := hr 1 0 1 2
  revert this
  decide

end Pointed

section Indiscrete

/-- Naturality in the two acting variables: when all objects of `C` and `D` are isomorphic and
both act trivially, the middle associator is trivial everywhere. -/
theorem sign_middleAssocIso_indiscrete
    (B : BimoduleCategory IndiscreteInt IndiscreteInt SignObj) (c d : IndiscreteInt) (m : SignObj) :
    SignObj.sign (B.middleAssocIso c m d).hom = 1 := by
  have h := congrArg SignObj.sign (B.middleAssocIso_hom_naturality
    (IndiscreteInt.hom c (𝟙_ _)) (𝟙 m) (IndiscreteInt.hom d (𝟙_ _)))
  have h1 := congrArg SignObj.sign (B.triangle_left m (𝟙_ _))
  simp only [SignObj.sign_comp] at h h1
  cases m
  have e1 : SignObj.sign
      (B.middleAssocIso (𝟙_ IndiscreteInt) SignObj.star (𝟙_ IndiscreteInt)).hom = 1 :=
    (mul_one _).symm.trans h1
  exact (mul_one _).symm.trans (h.symm.trans ((one_mul _).trans e1))

/-- The signs `(-1) ^ (c * d)` satisfy both pentagons and both triangles for the trivial
actions of the indiscrete category on the integers, but they are not natural in `c` and `d`, so
they are not a middle associator. -/
theorem not_exists_bimoduleCategory_unnaturalSigns :
    ¬ ∃ B : BimoduleCategory IndiscreteInt IndiscreteInt SignObj,
      ∀ c m d, SignObj.sign (B.middleAssocIso c m d).hom = (-1 : ℤˣ) ^ (c.val * d.val) := by
  rintro ⟨B, hB⟩
  have h := congrArg SignObj.sign (B.middleAssocIso_hom_naturality
    (IndiscreteInt.hom ⟨1⟩ ⟨0⟩) (𝟙 SignObj.star) (IndiscreteInt.hom ⟨1⟩ ⟨0⟩))
  rw [SignObj.sign_comp, SignObj.sign_comp, hB, hB] at h
  revert h
  decide

end Indiscrete

end TensorCat
