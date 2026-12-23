/-
Tests for the notion of `Canon.Published2.ModuleCategory.InternalCoHom`.
-/
import Canon.Published.ModuleCategory.InternalCohom
import Canon.Published2.ModuleCategory.InternalCoHom
import Canon.TensorCat.InternalHom
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for internal co-Homs

* The universal property of the morphism `Y ⟶ X ⊙ᵣ ⟨X, Y⟩` matched with the identity; uniqueness
  up to a unique isomorphism; an internal co-Hom is the same as a corepresentation, in Mathlib's
  sense, of the functor `Z ↦ (Y ⟶ X ⊙ᵣ Z)`.
* Examples: `X' ⊗ Y` for an object `X` with a dual `X'` in a monoidal category acting on itself,
  so that in finite-dimensional vector spaces the dimension of `⟨X, Y⟩` is the product of the
  dimensions; the value at `Y` of a left adjoint of a monoidal functor, for the action through
  this functor and for `X` the unit object.
* In the category of types acting on itself by products, `⟨X, Y⟩` exists exactly when `Y` is empty
  or `X` has exactly one element.
* An internal co-Hom is an internal Hom, in the sense of `TensorCat.InternalHom`, in the opposite
  category; the internal co-Homs of one object are the values of an internal co-Hom functor, in the
  sense of `Published.ModuleCategory.InternalCohom`.
-/

namespace Published2.InternalCoHomSanity

open CategoryTheory MonoidalCategory MonoidalRightAction Opposite

universe v₁ u₁ v₂ u₂ u

section General

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The universal property: every morphism `Y ⟶ X ⊙ᵣ Z` factors by a unique morphism
`⟨X, Y⟩ ⟶ Z` through the morphism `Y ⟶ X ⊙ᵣ ⟨X, Y⟩` matched with the identity of `⟨X, Y⟩`. -/
theorem existsUnique_homEquiv_id_comp {X Y : M} (h : InternalCoHom B X Y) {Z : B}
    (f : Y ⟶ X ⊙ᵣ Z) : ∃! g : h.obj ⟶ Z, h.homEquiv h.obj (𝟙 h.obj) ≫ X ⊴ᵣ g = f := by
  have key : ∀ g : h.obj ⟶ Z, h.homEquiv h.obj (𝟙 h.obj) ≫ X ⊴ᵣ g = h.homEquiv Z g := fun g => by
    rw [← h.homEquiv_naturality, Category.id_comp]
  refine ⟨(h.homEquiv Z).symm f, by simp [key], fun g hg => ?_⟩
  rw [← hg, key, Equiv.symm_apply_apply]

/-- The corepresenting bijections are natural also read backwards. -/
theorem homEquiv_symm_naturality {X Y : M} (h : InternalCoHom B X Y) {Z Z' : B} (f : Y ⟶ X ⊙ᵣ Z)
    (g : Z ⟶ Z') : (h.homEquiv Z').symm (f ≫ X ⊴ᵣ g) = (h.homEquiv Z).symm f ≫ g := by
  rw [Equiv.symm_apply_eq, h.homEquiv_naturality, Equiv.apply_symm_apply]

/-- Conversely, an object `A` with a morphism `c : Y ⟶ X ⊙ᵣ A` that has this universal property is
an internal co-Hom, and `c` is the morphism matched with the identity. -/
theorem exists_internalCoHom_of_existsUnique {X Y : M} {A : B} (c : Y ⟶ X ⊙ᵣ A)
    (hc : ∀ {Z : B} (f : Y ⟶ X ⊙ᵣ Z), ∃! g : A ⟶ Z, c ≫ X ⊴ᵣ g = f) :
    ∃ (h : InternalCoHom B X Y) (e : h.obj = A),
      h.homEquiv h.obj (𝟙 h.obj) ≫ X ⊴ᵣ eqToHom e = c :=
  ⟨{ obj := A
     homEquiv := fun Z => Equiv.ofBijective (fun g => c ≫ X ⊴ᵣ g)
      ⟨fun _ _ w => (hc _).unique rfl w.symm, fun f => (hc f).exists⟩
     homEquiv_naturality := fun f g => by
      change c ≫ X ⊴ᵣ (f ≫ g) = (c ≫ X ⊴ᵣ f) ≫ X ⊴ᵣ g
      simp }, rfl, by
    change (c ≫ X ⊴ᵣ 𝟙 A) ≫ X ⊴ᵣ 𝟙 A = c
    simp⟩

/-- **An internal co-Hom is unique up to a unique isomorphism**: two internal co-Homs of `X` and
`Y` have isomorphic objects, by exactly one isomorphism that respects the corepresenting
bijections. -/
theorem existsUnique_iso {X Y : M} (h h' : InternalCoHom B X Y) :
    ∃! i : h.obj ≅ h'.obj, ∀ {Z : B} (f : h'.obj ⟶ Z),
      h.homEquiv Z (i.hom ≫ f) = h'.homEquiv Z f := by
  obtain ⟨f, hf, -⟩ := existsUnique_homEquiv_id_comp h (h'.homEquiv h'.obj (𝟙 h'.obj))
  obtain ⟨g, hg, -⟩ := existsUnique_homEquiv_id_comp h' (h.homEquiv h.obj (𝟙 h.obj))
  rw [← h.homEquiv_naturality, Category.id_comp] at hf
  rw [← h'.homEquiv_naturality, Category.id_comp] at hg
  refine ⟨⟨f, g, (h.homEquiv h.obj).injective ?_, (h'.homEquiv h'.obj).injective ?_⟩,
    fun k => ?_, fun i hi => Iso.ext ((h.homEquiv h'.obj).injective ?_)⟩
  · rw [h.homEquiv_naturality, hf, ← h'.homEquiv_naturality, Category.id_comp, hg]
  · rw [h'.homEquiv_naturality, hg, ← h.homEquiv_naturality, Category.id_comp, hf]
  · rw [h.homEquiv_naturality, hf, ← h'.homEquiv_naturality, Category.id_comp]
  · rw [hf, ← hi (𝟙 h'.obj), Category.comp_id]

/-- An internal co-Hom is the same as an object with a corepresentation, in Mathlib's sense, of the
functor `Z ↦ (Y ⟶ X ⊙ᵣ Z)` from `B` to types. -/
def equivCorepresentableBy (X Y : M) : InternalCoHom B X Y ≃
    (A : B) × (actionLeft B X ⋙ coyoneda.obj (op Y)).CorepresentableBy A where
  toFun h := ⟨h.obj,
    { homEquiv := fun {Z} => h.homEquiv Z, homEquiv_comp := fun g f => h.homEquiv_naturality f g }⟩
  invFun r :=
    { obj := r.1
      homEquiv := fun _ => r.2.homEquiv
      homEquiv_naturality := fun f g => r.2.homEquiv_comp g f }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The object of the internal co-Hom corepresents the functor `Z ↦ (Y ⟶ X ⊙ᵣ Z)`. -/
theorem equivCorepresentableBy_fst {X Y : M} (h : InternalCoHom B X Y) :
    (equivCorepresentableBy X Y h).1 = h.obj :=
  rfl

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction in
/-- Link: internal co-Homs `⟨X, Y⟩` for all `Y` are the values of an internal co-Hom functor of `X`,
for the left action of `B` with the reversed tensor product. -/
theorem exists_internalCohom_iff (X : M) (F : M → B) :
    (∃ h : Published.ModuleCategory.InternalCohom Bᴹᵒᵖ X, ∀ Y, (h.functor.obj Y).unmop = F Y) ↔
      ∀ Y, ∃ h : InternalCoHom B X Y, h.obj = F Y := by
  refine ⟨fun ⟨h, hF⟩ Y => ⟨⟨(h.functor.obj Y).unmop, fun Z =>
    (⟨Quiver.Hom.mop, Quiver.Hom.unmop, fun _ => rfl, fun _ => rfl⟩ : _ ≃ _).trans
      (h.adj.homEquiv Y (.mop Z)), fun f g => h.adj.homEquiv_naturality_right f.mop g.mop⟩, hF Y⟩,
    fun h => ?_⟩
  choose H hH using h
  let e (Y : M) (Z : Bᴹᵒᵖ) : (MonoidalOpposite.mop (H Y).obj ⟶ Z) ≃
      (Y ⟶ (MonoidalLeftAction.actionRight Bᴹᵒᵖ X).obj Z) :=
    (⟨Quiver.Hom.unmop, Quiver.Hom.mop, fun _ => rfl, fun _ => rfl⟩ : _ ≃ _).trans
      ((H Y).homEquiv Z.unmop)
  exact ⟨⟨_, Adjunction.adjunctionOfEquivLeft e fun Y _ _ g f =>
    (H Y).homEquiv_naturality f.unmop g.unmop⟩, hH⟩

end General

/-! ### A monoidal category acting on itself: duals -/

section Dual

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]

/-- Example. Let a monoidal category act on itself by its tensor product, and let `X` have a dual
`X'`, with coevaluation `𝟙_ B ⟶ X ⊗ X'` and evaluation `X' ⊗ X ⟶ 𝟙_ B`. Then `X' ⊗ Y` is an
internal co-Hom `⟨X, Y⟩`: the bijections are those of the adjunction between `X' ⊗ -` and
`X ⊗ -`. -/
def ofExactPairing (X X' Y : B) [ExactPairing X X'] : InternalCoHom B X Y where
  obj := X' ⊗ Y
  homEquiv Z := tensorLeftHomEquiv Y X X' Z
  homEquiv_naturality f g := tensorLeftHomEquiv_naturality f g

/-- In a monoidal category acting on itself, every internal co-Hom of an object `X` with a dual `X'`
and an object `Y` is isomorphic to `X' ⊗ Y`. -/
theorem nonempty_iso_dual_tensor (X X' Y : B) [ExactPairing X X'] (h : InternalCoHom B X Y) :
    Nonempty (h.obj ≅ X' ⊗ Y) :=
  ⟨(existsUnique_iso h (ofExactPairing X X' Y)).exists.choose⟩

/-- In a monoidal category acting on itself, every internal co-Hom of the unit object and `Y` is
isomorphic to `Y`. -/
theorem nonempty_iso_of_unit (Y : B) (h : InternalCoHom B (𝟙_ B) Y) : Nonempty (h.obj ≅ Y) :=
  ⟨(existsUnique_iso h (ofExactPairing (𝟙_ B) (𝟙_ B) Y)).exists.choose ≪≫ λ_ Y⟩

end Dual

section Vec

/-- Example. In the finite-dimensional rational vector spaces acting on themselves by the tensor
product, every pair of spaces has an internal co-Hom. -/
theorem nonempty_internalCoHom_fgModuleCat (X Y : FGModuleCat.{0} ℚ) :
    Nonempty (InternalCoHom (FGModuleCat.{0} ℚ) X Y) :=
  ⟨ofExactPairing X (FGModuleCat.FGModuleCatDual ℚ X) Y⟩

/-- Value. The dimension of every internal co-Hom of `X` and `Y` in the finite-dimensional vector
spaces is the product of the dimensions of `X` and `Y`. -/
theorem finrank_obj_fgModuleCat (X Y : FGModuleCat.{0} ℚ)
    (h : InternalCoHom (FGModuleCat.{0} ℚ) X Y) :
    Module.finrank ℚ h.obj = Module.finrank ℚ X * Module.finrank ℚ Y := by
  obtain ⟨i⟩ := nonempty_iso_dual_tensor X (FGModuleCat.FGModuleCatDual ℚ X) Y h
  rw [(FGModuleCat.isoToLinearEquiv i).finrank_eq]
  have e : Module.finrank ℚ (FGModuleCat.FGModuleCatDual ℚ X ⊗ Y : FGModuleCat.{0} ℚ) =
      Module.finrank ℚ (TensorProduct ℚ (Module.Dual ℚ X) Y) := rfl
  rw [e, Module.finrank_tensorProduct, Subspace.dual_finrank_eq]

end Vec

/-! ### Types acting on themselves -/

section Types

/-- Example. In the category of types acting on itself by products, let there be exactly one
function from `Y` to `X`, so that `Y` is empty or `X` has exactly one element. Then `Y` is an
internal co-Hom of `X` and `Y`: a function from `Y` to `X × Z` is a function from `Y` to `Z`. -/
def typeCoHom (X Y : Type u) [Unique (Y → X)] : InternalCoHom (Type u) X Y where
  obj := Y
  homEquiv Z :=
    { toFun := fun f => ↾fun y => ((default : Y → X) y, f y)
      invFun := fun g => ↾fun y => (g y).2
      left_inv := fun _ => rfl
      right_inv := fun (g : Y ⟶ (X × Z : Type u)) => by
        apply ConcreteCategory.hom_ext
        intro y
        exact Prod.ext (congrFun (Subsingleton.elim (default : Y → X) fun y => (g y).1) y) rfl }
  homEquiv_naturality _ _ := rfl

/-- In the category of types acting on itself by products, there is an internal co-Hom of `X` and
`Y` exactly when there is exactly one function from `Y` to `X`. -/
theorem nonempty_internalCoHom_type_iff (X Y : Type u) :
    Nonempty (InternalCoHom (Type u) X Y) ↔ Nonempty (Unique (Y → X)) := by
  refine ⟨fun ⟨h⟩ => ?_, fun ⟨_⟩ => ⟨typeCoHom X Y⟩⟩
  have e : (h.obj ⟶ PUnit) ≃ (Y ⟶ (X × PUnit : Type u)) := h.homEquiv PUnit
  refine ⟨⟨⟨fun y => (e (↾fun _ => PUnit.unit) y).1⟩, fun k => funext fun y => ?_⟩⟩
  have w : (↾fun y => (k y, PUnit.unit) : Y ⟶ (X × PUnit : Type u)) = e (↾fun _ => PUnit.unit) :=
    e.symm.injective (ConcreteCategory.hom_ext _ _ fun _ => rfl)
  exact congrArg (fun f : Y ⟶ (X × PUnit : Type u) => (f y).1) w

/-- Non-example. In the category of types there is no internal co-Hom of the two-element type and
the one-element type. -/
theorem isEmpty_internalCoHom_bool : IsEmpty (InternalCoHom Type Bool PUnit) := by
  rw [← not_nonempty_iff, nonempty_internalCoHom_type_iff]
  rintro ⟨h⟩
  exact absurd (congrFun (@Subsingleton.elim _ h.instSubsingleton (fun _ => true)
    fun _ => false) PUnit.unit) (by decide)

/-- Value. In the category of types every internal co-Hom of the one-element type and `Y` has the
elements of `Y`. -/
theorem nonempty_equiv_of_punit (Y : Type u) (h : InternalCoHom (Type u) PUnit.{u + 1} Y) :
    Nonempty (h.obj ≃ Y) := by
  obtain ⟨i, -⟩ := (existsUnique_iso h (typeCoHom PUnit Y)).exists
  exact ⟨i.toEquiv⟩

end Types

/-! ### A monoidal functor with a left adjoint -/

section Adjoint

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

attribute [local instance] endofunctorMonoidalCategory

/-- The right action of `B` on a monoidal category `D` through a monoidal functor `F : B ⥤ D`: an
object `Z` of `B` acts on an object `X` of `D` by `X ⊗ F.obj Z`. -/
abbrev actionThrough (F : B ⥤ D) [F.Monoidal] : MonoidalRightAction B D :=
  actionOfMonoidalFunctorToEndofunctor (F ⋙ curriedAction D D)

/-- Example. Let `B` act on a monoidal category `D` through a monoidal functor `F : B ⥤ D` that has
a left adjoint `L`. Then `L.obj Y` is an internal co-Hom of the unit object of `D` and `Y`. -/
def ofLeftAdjoint (F : B ⥤ D) [F.Monoidal] {L : D ⥤ B} (adj : L ⊣ F) (Y : D) :
    @InternalCoHom B _ _ D _ (actionThrough F) (𝟙_ D) Y :=
  letI := actionThrough F
  { obj := L.obj Y
    homEquiv := fun Z => (adj.homEquiv Y Z).trans ((Iso.refl Y).homCongr (λ_ (F.obj Z)).symm)
    homEquiv_naturality := fun f g => by
      change 𝟙 Y ≫ adj.homEquiv _ _ (f ≫ g) ≫ (λ_ _).inv =
        (𝟙 Y ≫ adj.homEquiv _ _ f ≫ (λ_ _).inv) ≫ 𝟙_ D ◁ F.map g
      simp [adj.homEquiv_naturality_right] }

/-- Value. When `B` acts on `D` through a monoidal functor `F` with a left adjoint `L`, every
internal co-Hom of the unit object of `D` and `Y` is isomorphic to `L.obj Y`. -/
theorem nonempty_iso_leftAdjoint (F : B ⥤ D) [F.Monoidal] {L : D ⥤ B} (adj : L ⊣ F) (Y : D)
    (A : MonoidalRightAction B D) (hA : A = actionThrough F)
    (h : @InternalCoHom B _ _ D _ A (𝟙_ D) Y) : Nonempty (h.obj ≅ L.obj Y) := by
  subst hA
  let _ := actionThrough F
  exact ⟨(existsUnique_iso h (ofLeftAdjoint F adj Y)).exists.choose⟩

end Adjoint

/-! ### Internal Homs in the opposite category -/

section Opposite

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The action of the opposite of `B` on the opposite of `M` given by the right action of `B` on
`M`: an object `Z` of `B` acts on an object `X` of `M` by `X ⊙ᵣ Z`. It is a left action once the
order of the tensor product of `B` is reversed. -/
abbrev oppositeAction (B : Type u₁) [Category.{v₁} B] [MonoidalCategory B] (M : Type u₂)
    [Category.{v₂} M] [MonoidalRightAction B M] : MonoidalLeftAction (Bᴹᵒᵖ)ᵒᵖ Mᵒᵖ :=
  letI := MonoidalLeftAction.monoidalOppositeLeftAction B M
  MonoidalLeftAction.oppositeLeftAction Bᴹᵒᵖ M

attribute [local instance] oppositeAction

/-- **An internal co-Hom is an internal Hom in the opposite category.** The internal co-Homs of `X`
and `Y` are the internal Homs from `X` to `Y` for the action of the opposite of `B` on the opposite
of `M`. -/
def equivInternalHom (X Y : M) :
    InternalCoHom B X Y ≃ TensorCat.InternalHom (Bᴹᵒᵖ)ᵒᵖ (op X) (op Y) where
  toFun h :=
    { obj := op (.mop h.obj)
      homEquiv := fun Z =>
        { toFun := fun f => ((h.homEquiv Z.unop.unmop).symm f.unop).mop.op
          invFun := fun g => (h.homEquiv Z.unop.unmop g.unop.unmop).op
          left_inv := fun f => by simp
          right_inv := fun g => by simp }
      homEquiv_naturality := fun f g =>
        congrArg (fun t => t.mop.op) (homEquiv_symm_naturality h g.unop f.unop.unmop) }
  invFun k :=
    { obj := k.obj.unop.unmop
      homEquiv := fun Z =>
        { toFun := fun f => ((k.homEquiv (op (.mop Z))).symm f.mop.op).unop
          invFun := fun g => (k.homEquiv (op (.mop Z)) g.op).unop.unmop
          left_inv := fun f => by simp
          right_inv := fun g => by simp }
      homEquiv_naturality := fun f g => congrArg Quiver.Hom.unop
        ((k.homEquiv _).symm_apply_eq.2 ((k.homEquiv_naturality g.mop.op _).trans
          (congrArg (g.mop.op ≫ ·) ((k.homEquiv _).apply_symm_apply f.mop.op))).symm) }
  left_inv _ := rfl
  right_inv _ := rfl

end Opposite

end Published2.InternalCoHomSanity
