import Canon.PrTensor.Presentation.Proofs.Model.MoritaStrings
import Canon.PrTensor.Presentation.Proofs.Model.StringEnds
import Canon.PrTensor.Presentation.Proofs.Model.UnitEquivalence

/-!
# Strings of length one of morphisms of level diagrams

A morphism between two diagrams gives a string of length one with constant ends, compatible with
restriction and constant for an identity. An icon with invertible diagonal components gives a
morphism of these strings. A morphism of the collages of two diagrams on one point extends to the
diagrams.

## Main definitions

* `BraidedDualizability.TensModel.LevelCondition.homString`: the string of length one of a
  morphism.
* `BraidedDualizability.TensModel.LevelCondition.homStringMap`: the morphism of strings of an
  icon.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k] {m : ℕ} {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]

namespace LevelString

variable {W : Fin 2 → LevelData k m P}

/-- The map of strings of an identity icon is the identity. -/
theorem ofHomMap_id (F : LevelHom (W 0) (W 1)) :
    ofHomMap (𝟙 F) (LevelHom.isIsoDiag_id F) = 𝟙 (ofHom F) :=
  hom_ext fun {β γ} h ↦ by
    fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;> rfl

/-- The map of strings of a composite icon is the composite of the maps. -/
theorem ofHomMap_comp {F G H : LevelHom (W 0) (W 1)} (η : F ⟶ G) (θ : G ⟶ H)
    (hη : LevelHom.IsIsoDiag η) (hθ : LevelHom.IsIsoDiag θ) :
    ofHomMap (η ≫ θ) (hη.comp hθ) = ofHomMap η hη ≫ ofHomMap θ hθ :=
  hom_ext fun {β γ} h ↦ by
    fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide))
    · exact (Category.id_comp _).symm
    · rfl
    · exact (Category.id_comp _).symm

end LevelString

namespace LevelCondition

variable {C : LevelCondition k}

/-- The string of length one of a morphism of diagrams. -/
def homString (L L' : C.Obj m P) (F : LevelHom L.1 L'.1) : C.StringCat m P (Fin 2) :=
  (C.stringIncl ![L, L']).obj
    (LevelString.ofHom (W := fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P) β).1) F)

/-- The morphism of strings of length one of an icon with invertible diagonal components. -/
def homStringMap {L L' : C.Obj m P} {F G : LevelHom L.1 L'.1} (η : F ⟶ G)
    (hη : LevelHom.IsIsoDiag η) : homString L L' F ⟶ homString L L' G :=
  (C.stringIncl ![L, L']).map
    (LevelString.ofHomMap (W := fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P) β).1) η hη)

/-- The morphism of strings of an identity icon is the identity. -/
theorem homStringMap_id {L L' : C.Obj m P} (F : LevelHom L.1 L'.1) :
    homStringMap (𝟙 F) (LevelHom.isIsoDiag_id F) = 𝟙 (homString L L' F) :=
  (congrArg (C.stringIncl ![L, L']).map
    (LevelString.ofHomMap_id (W := fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P) β).1) F)).trans
    ((C.stringIncl ![L, L']).map_id _)

/-- The morphism of strings of a composite icon is the composite. -/
theorem homStringMap_comp {L L' : C.Obj m P} {F G H : LevelHom L.1 L'.1} (η : F ⟶ G) (θ : G ⟶ H)
    (hη : LevelHom.IsIsoDiag η) (hθ : LevelHom.IsIsoDiag θ) :
    homStringMap (η ≫ θ) (hη.comp hθ) = homStringMap η hη ≫ homStringMap θ hθ :=
  (congrArg (C.stringIncl ![L, L']).map
    (LevelString.ofHomMap_comp (W := fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P) β).1)
      η θ hη hθ)).trans
    ((C.stringIncl ![L, L']).map_comp _ _)

/-- The string of a morphism starts at the constant string of its source. -/
theorem homString_source {L L' : C.Obj m P} (F : LevelHom L.1 L'.1) :
    (restrictStrings (ColourMap.id m) OrderHom.id (SimplexCategory.δ 1).toOrderHom).obj
      (homString L L' F) = constString (R := Fin 1) L := by
  refine Eq.trans ?_ (Functor.congr_obj (restrictStrings_id (C := C) (R := Fin 1)) (constString L))
  refine Sigma.ext (funext fun β ↦ ?_)
    (LevelString.heq_of_subsingleton (R := Fin 1) (funext fun β ↦ ?_) (fun β ↦ ?_) fun β ↦ ?_) <;>
    fin_cases β
  all_goals rfl

/-- The string of a morphism ends at the constant string of its target. -/
theorem homString_target {L L' : C.Obj m P} (F : LevelHom L.1 L'.1) :
    (restrictStrings (ColourMap.id m) OrderHom.id (SimplexCategory.δ 0).toOrderHom).obj
      (homString L L' F) = constString (R := Fin 1) L' := by
  refine Eq.trans ?_ (Functor.congr_obj (restrictStrings_id (C := C) (R := Fin 1)) (constString L'))
  refine Sigma.ext (funext fun β ↦ ?_)
    (LevelString.heq_of_subsingleton (R := Fin 1) (funext fun β ↦ ?_) (fun β ↦ ?_) fun β ↦ ?_) <;>
    fin_cases β
  all_goals rfl

end LevelCondition

namespace LevelCondition

variable {C : LevelCondition k}

/-- Restrictions of strings of morphisms are strings of morphisms. -/
theorem restrictStrings_homString {m' : ℕ} {L L' : C.Obj m P} (F : LevelHom L.1 L'.1)
    (φ : ColourMap m' m) (f : Q →o P) :
    (restrictStrings φ f OrderHom.id).obj (homString L L' F) =
      homString (L.pullback φ f) (L'.pullback φ f) (F.pullback φ f) := by
  refine Sigma.ext (funext fun β ↦ ?_) ((heq_of_eq (LevelString.ofHom_pullback
    (W := fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P) β).1) F φ f)).trans
      (LevelString.heq_ofHom (funext fun β ↦ ?_) HEq.rfl))
  · fin_cases β <;> rfl
  · fin_cases β <;> rfl

/-- The string of an identity is constant. -/
theorem homString_id (L : C.Obj m P) :
    homString L L (LevelHom.id L.1) = constString (R := Fin 2) L := by
  refine Sigma.ext (funext fun β ↦ ?_)
    (LevelString.heq_of_components (fun β ↦ ?_) (fun β γ h ↦ ?_) (fun β ↦ ?_) fun β γ δ h h' ↦ ?_)
  · fin_cases β <;> rfl
  · fin_cases β <;> rfl
  · fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;> rfl
  · fin_cases β <;> rfl
  · fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;>
      fin_cases δ <;> (try exact absurd h' (by decide)) <;> rfl

/-- Strings of equal morphisms between equal diagrams are equal. -/
theorem homString_congr {L₀ L₁ L₀' L₁' : C.Obj m P} (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {F : LevelHom L₀.1 L₁.1} {F' : LevelHom L₀'.1 L₁'.1} (h : HEq F F') :
    homString L₀ L₁ F = homString L₀' L₁' F' := by
  subst h₀ h₁
  rw [eq_of_heq h]

/-- An icon whose components are identities is the identity. -/
theorem heq_stringIncl_map {V : R → C.Obj m P} {x y : C.StringsWith V} (η : x ⟶ y)
    (e : (⟨V, x⟩ : C.StringCat m P R) = ⟨V, y⟩)
    (w : ∀ {β γ : R} (h : β ≤ γ) (S : Fin m → Bool) (i j : P) (hij : i ≤ j)
      (X : ((V β).1.collage S).Cell i j hij),
      HEq (LevelHom.Icon.cellApp (η.app h) S hij X) (𝟙 ((((x.map h).hom S).app i j hij).obj X))) :
    HEq ((C.stringIncl V).map η) (𝟙 (⟨V, x⟩ : C.StringCat m P R)) := by
  obtain rfl : x = y := eq_of_heq (Sigma.mk.inj e).2
  refine heq_of_eq ((congrArg (C.stringIncl V).map ?_).trans ((C.stringIncl V).map_id x))
  exact LevelString.hom_ext fun h ↦ LevelHom.hom_ext_cell fun S i j hij X ↦
    eq_of_heq (w h S i j hij X)

end LevelCondition

/-- Extensions of equal morphisms between equal collages are equal. -/
theorem LevelHom.heq_ofCollageHom {B₀ B₁ B₀' B₁' : Collage k P} (h₀ : B₀ = B₀') (h₁ : B₁ = B₁')
    {F : CollageHom B₀ B₁} {F' : CollageHom B₀' B₁'} (h : HEq F F') :
    HEq (LevelHom.ofCollageHom F) (LevelHom.ofCollageHom F') := by
  subst h₀ h₁
  rw [eq_of_heq h]

/-- A morphism of the collages of two diagrams on one point is the component of a morphism between
them. -/
theorem moritaCondition.exists_levelHom (L L' : (moritaCondition k).Obj 1 P)
    (H : CollageHom (L.1.collage (fullColour 1)) (L'.1.collage (fullColour 1))) :
    ∃ G : LevelHom L.1 L'.1, G.hom (fullColour 1) = H := by
  obtain ⟨B, hB, rfl⟩ : ∃ B hB, L = moritaCondition.ofCollage B hB :=
    ⟨_, _, moritaCondition.eq_ofCollage L⟩
  obtain ⟨B', hB', rfl⟩ : ∃ B hB, L' = moritaCondition.ofCollage B hB :=
    ⟨_, _, moritaCondition.eq_ofCollage L'⟩
  exact ⟨LevelHom.ofCollageHom H, rfl⟩

end BraidedDualizability.TensModel

end
