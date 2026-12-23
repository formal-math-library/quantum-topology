/-
Tests for the notions of `Canon.Published2.ModuleCategory.InternalCoHom.Functor`.
-/
import Canon.Published2.ModuleCategory.InternalCoHom.Functor
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tests for the functor of internal co-Homs

* The coevaluation is universal, and it does not depend on the internal co-Hom chosen; the induced
  morphisms are determined by the coevaluations and make the corepresenting bijections natural in
  all variables.
* The values of the bifunctor and its action on morphisms; two choices of internal co-Homs give
  isomorphic bifunctors.
* The unit of the adjunction is the coevaluation; the internal co-Homs given by the adjunction are
  the chosen ones; all internal co-Homs out of `X` exist exactly when `Z ↦ X ⊙ᵣ Z` has a left
  adjoint.
* In a monoidal category acting on itself, for an object `X` with a dual `X'`, the left adjoint
  `X' ⊗ -` of `X ⊗ -` gives the internal co-Homs `X' ⊗ Y`, with the coevaluation of `X` tensored
  with `Y` as coevaluation; the morphism induced by `g : X ⟶ W` is the transpose of `g` tensored
  with `Y`.
-/

namespace Published2.InternalCoHomFunctorSanity

open CategoryTheory MonoidalCategory MonoidalRightAction Opposite InternalCoHom

universe v₁ u₁ v₂ u₂

section General

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The universal property of the coevaluation: every morphism `Y ⟶ X ⊙ᵣ Z` factors through it by a
unique morphism `⟨X, Y⟩ ⟶ Z`. -/
theorem existsUnique_coev_comp {X Y : M} (h : InternalCoHom B X Y) {Z : B} (f : Y ⟶ X ⊙ᵣ Z) :
    ∃! g : h.obj ⟶ Z, h.coev ≫ X ⊴ᵣ g = f :=
  ⟨(h.homEquiv Z).symm f, h.coev_comp_homEquiv_symm f,
    fun _ hg => h.hom_ext (hg.trans (h.coev_comp_homEquiv_symm f).symm)⟩

/-- The isomorphism between two internal co-Homs of the same objects induced by the identities. -/
def compareIso {X Y : M} (h h' : InternalCoHom B X Y) : h.obj ≅ h'.obj where
  hom := map h h' (𝟙 X) (𝟙 Y)
  inv := map h' h (𝟙 X) (𝟙 Y)

/-- Two internal co-Homs of the same objects are isomorphic by exactly one isomorphism that carries
coevaluation to coevaluation. -/
theorem existsUnique_iso_coev {X Y : M} (h h' : InternalCoHom B X Y) :
    ∃! i : h.obj ≅ h'.obj, h.coev ≫ X ⊴ᵣ i.hom = h'.coev :=
  ⟨compareIso h h', by simp [compareIso],
    fun i hi => Iso.ext (h.hom_ext (by simpa [compareIso] using hi))⟩

/-- The induced morphism `⟨X', Y⟩ ⟶ ⟨X, Y'⟩` is the only one under which the coevaluation of
`⟨X', Y⟩` becomes `f`, the coevaluation of `⟨X, Y'⟩` and the action of `g`. -/
theorem eq_map_iff {X X' Y Y' : M} (h : InternalCoHom B X' Y) (h' : InternalCoHom B X Y')
    (g : X ⟶ X') (f : Y ⟶ Y') (φ : h.obj ⟶ h'.obj) :
    φ = map h h' g f ↔ h.coev ≫ X' ⊴ᵣ φ = f ≫ h'.coev ≫ g ⊵ᵣ h'.obj :=
  ⟨fun e => e ▸ coev_map h h' g f, fun w => h.hom_ext (w.trans (coev_map h h' g f).symm)⟩

/-- The corepresenting bijections are natural in all variables: the morphism matched with
`⟨X', Y⟩ ⟶ ⟨X, Y'⟩ ⟶ Z ⟶ Z'` is `f`, the morphism matched with `k`, and the action of `g` and of
the morphism `Z ⟶ Z'`. -/
theorem homEquiv_map_comp {X X' Y Y' : M} (h : InternalCoHom B X' Y) (h' : InternalCoHom B X Y')
    (g : X ⟶ X') (f : Y ⟶ Y') {Z Z' : B} (k : h'.obj ⟶ Z) (l : Z ⟶ Z') :
    h.homEquiv Z' (map h h' g f ≫ k ≫ l) = f ≫ h'.homEquiv Z k ≫ g ⊵ᵣ Z ≫ X' ⊴ᵣ l := by
  simp [homEquiv_eq, ← action_exchange_assoc]

/-- The value of the bifunctor at `X` and `Y` is the chosen object `⟨X, Y⟩`. -/
theorem bifunctor_obj_obj (h : ∀ X Y : M, InternalCoHom B X Y) (X Y : M) :
    ((bifunctor h).obj (op X)).obj Y = (h X Y).obj :=
  rfl

/-- The bifunctor is contravariant in its first variable: `g : X ⟶ X'` gives the morphism
`⟨X', Y⟩ ⟶ ⟨X, Y⟩` that it induces. -/
theorem bifunctor_map_app (h : ∀ X Y : M, InternalCoHom B X Y) {X X' : M} (g : X ⟶ X') (Y : M) :
    ((bifunctor h).map g.op).app Y = map (h X' Y) (h X Y) g (𝟙 Y) :=
  rfl

/-- The bifunctor is covariant in its second variable: `f : Y ⟶ Y'` gives the morphism
`⟨X, Y⟩ ⟶ ⟨X, Y'⟩` that it induces. -/
theorem bifunctor_obj_map (h : ∀ X Y : M, InternalCoHom B X Y) (X : M) {Y Y' : M} (f : Y ⟶ Y') :
    ((bifunctor h).obj (op X)).map f = map (h X Y) (h X Y') (𝟙 X) f :=
  rfl

/-- The bifunctor does not depend on the internal co-Homs chosen, up to an isomorphism that respects
the coevaluations. -/
theorem exists_bifunctor_iso (h h' : ∀ X Y : M, InternalCoHom B X Y) :
    ∃ i : bifunctor h ≅ bifunctor h', ∀ X Y : M,
      (h X Y).coev ≫ X ⊴ᵣ (i.hom.app (op X)).app Y = (h' X Y).coev := by
  refine ⟨NatIso.ofComponents (fun X => NatIso.ofComponents
    (fun Y => compareIso (h X.unop Y) (h' X.unop Y)) fun f => ?_) fun g => ?_, fun X Y => ?_⟩
  · simp [bifunctor, compareIso]
  · ext Y
    simp [bifunctor, compareIso]
  · exact (coev_map (h X Y) (h' X Y) (𝟙 X) (𝟙 Y)).trans (by simp)

/-- The unit of the adjunction is the coevaluation. -/
theorem adjunction_unit_app (h : ∀ X Y : M, InternalCoHom B X Y) (X Y : M) :
    (adjunction h X).unit.app Y = (h X Y).coev :=
  rfl

/-- The coevaluation of the internal co-Hom given by a left adjoint is the unit of the
adjunction. -/
theorem ofAdjunction_coev {X : M} {L : M ⥤ B} (adj : L ⊣ actionLeft B X) (Y : M) :
    (ofAdjunction adj Y).coev = adj.unit.app Y :=
  adj.homEquiv_id Y

/-- The adjunction of chosen internal co-Homs gives these internal co-Homs back, with their
corepresenting bijections. -/
theorem ofAdjunction_adjunction_homEquiv (h : ∀ X Y : M, InternalCoHom B X Y) (X Y : M) {Z : B}
    (f : (h X Y).obj ⟶ Z) :
    (ofAdjunction (adjunction h X) Y).homEquiv Z f = (h X Y).homEquiv Z f :=
  (homEquiv_eq (ofAdjunction (adjunction h X) Y) f).trans
    ((congrArg (· ≫ X ⊴ᵣ f) ((adjunction h X).homEquiv_id Y)).trans (homEquiv_eq (h X Y) f).symm)

/-- All internal co-Homs out of `X` exist exactly when the functor `Z ↦ X ⊙ᵣ Z` from `B` to `M`
has a left adjoint. -/
theorem forall_nonempty_iff_isRightAdjoint (X : M) :
    (∀ Y : M, Nonempty (InternalCoHom B X Y)) ↔ (actionLeft B X).IsRightAdjoint := by
  refine ⟨fun h => ?_, fun _ Y => ⟨ofAdjunction (.ofIsRightAdjoint (actionLeft B X)) Y⟩⟩
  refine Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (funext fun Y => eq_true ?_)
  obtain ⟨h⟩ := h Y
  exact ⟨h.obj, ⟨{ homEquiv := fun {Z} => h.homEquiv Z
                   homEquiv_comp := fun g f => h.homEquiv_naturality f g }⟩⟩

end General

section Dual

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]

/-- Example. In a monoidal category acting on itself, let `X` have a dual `X'`. The functor
`X' ⊗ -` is left adjoint to `X ⊗ -`, so `X' ⊗ Y` is an internal co-Hom `⟨X, Y⟩`. -/
def dualTensor (X X' Y : B) [ExactPairing X X'] : InternalCoHom B X Y :=
  ofAdjunction (L := tensorLeft X') (tensorLeftAdjunction X X') Y

/-- The object of this internal co-Hom is `X' ⊗ Y`. -/
theorem dualTensor_obj (X X' Y : B) [ExactPairing X X'] : (dualTensor X X' Y).obj = X' ⊗ Y :=
  rfl

/-- Its coevaluation is the coevaluation `𝟙_ B ⟶ X ⊗ X'` of the dual, tensored with `Y`. -/
theorem dualTensor_coev (X X' Y : B) [ExactPairing X X'] :
    (dualTensor X X' Y).coev = (λ_ Y).inv ≫ η_ X X' ▷ Y ≫ (α_ X X' Y).hom := by
  refine (ofAdjunction_coev (L := tensorLeft X') (tensorLeftAdjunction X X') Y).trans ?_
  change tensorLeftHomEquiv Y X X' (X' ⊗ Y) (𝟙 _) = _
  simp [tensorLeftHomEquiv]

/-- Value. A morphism `f : Y ⟶ Y'` induces `X' ◁ f` on these internal co-Homs. -/
theorem map_dualTensor_right (X X' : B) [ExactPairing X X'] {Y Y' : B} (f : Y ⟶ Y') :
    map (dualTensor X X' Y) (dualTensor X X' Y') (𝟙 X) f = X' ◁ f := by
  refine ((eq_map_iff (dualTensor X X' Y) (dualTensor X X' Y') _ _ (X' ◁ f)).2 ?_).symm
  refine (congrArg (· ≫ X ◁ X' ◁ f) (dualTensor_coev X X' Y)).trans (Eq.trans ?_
    (congrArg (fun t => f ≫ t ≫ 𝟙 X ▷ (X' ⊗ Y')) (dualTensor_coev X X' Y')).symm)
  simp only [Category.assoc, id_whiskerRight, Category.comp_id]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  simp

/-- Value. A morphism `g : X ⟶ W` induces its transpose `Wᘁ ⟶ Xᘁ`, tensored with `Y`. -/
theorem map_dualTensor_left {X W : B} [HasRightDual X] [HasRightDual W] (g : X ⟶ W) (Y : B) :
    map (dualTensor W Wᘁ Y) (dualTensor X Xᘁ Y) g (𝟙 Y) = gᘁ ▷ Y := by
  refine ((eq_map_iff (dualTensor W Wᘁ Y) (dualTensor X Xᘁ Y) _ _ (gᘁ ▷ Y)).2 ?_).symm
  refine (congrArg (· ≫ W ◁ gᘁ ▷ Y) (dualTensor_coev W Wᘁ Y)).trans (Eq.trans ?_
    (congrArg (fun t => 𝟙 Y ≫ t ≫ g ▷ (Xᘁ ⊗ Y)) (dualTensor_coev X Xᘁ Y)).symm)
  have h := congrArg (· ▷ Y) (coevaluation_comp_rightAdjointMate g)
  simp only [comp_whiskerRight] at h
  simp only [Category.assoc, Category.id_comp, ← associator_naturality_middle,
    ← associator_naturality_left, reassoc_of% h]

end Dual

end Published2.InternalCoHomFunctorSanity
