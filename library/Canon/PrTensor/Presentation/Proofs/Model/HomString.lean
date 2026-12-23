import Canon.PrTensor.Presentation.Proofs.Model.HomStrings

/-!
# Restriction of the strings of icons

The string of an icon with invertible diagonal components restricts, along a map of subsets and a
monotone map of points, to the string of the restricted icon; equal icons give equal strings.

## Main results

* `BraidedDualizability.TensModel.LevelCondition.restrictStrings_homStringMap`: restriction of the
  string of an icon;
* `BraidedDualizability.TensModel.LevelCondition.homStringMap_congr`: invariance under equalities.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel.LevelCondition

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k] {C : LevelCondition k} {m m' : ℕ} {P Q : Type} [Preorder P]
  [Preorder Q]

/-- The string of an icon, restricted, is the string of the restricted icon. -/
theorem restrictStrings_homStringMap {L L' : C.Obj m P} {F G : LevelHom L.1 L'.1} (η : F ⟶ G)
    (hη : LevelHom.IsIsoDiag η) (φ : ColourMap m' m) (f : Q →o P) :
    HEq ((restrictStrings φ f OrderHom.id).map (homStringMap η hη))
      (homStringMap (L := L.pullback φ f) (L' := L'.pullback φ f)
        ((LevelHom.pullbackFunctor φ f).map η) (hη.pullback φ f)) := by
  have hV : (fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P) β).pullback φ f) =
      ![L.pullback φ f, L'.pullback φ f] := by
    funext β
    fin_cases β <;> rfl
  have hW : (fun β : Fin 2 ↦ (((![L, L'] : Fin 2 → C.Obj m P) β).pullback φ f).1) =
      fun β ↦ ((![L.pullback φ f, L'.pullback φ f] : Fin 2 → C.Obj m' Q) β).1 :=
    congrArg (fun V β ↦ (V β).1) hV
  have hx : ∀ F : LevelHom L.1 L'.1, HEq
      ((LevelString.ofHom (W := fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P) β).1) F).pullback
        φ f OrderHom.id)
      (LevelString.ofHom
        (W := fun β : Fin 2 ↦ ((![L.pullback φ f, L'.pullback φ f] : Fin 2 → C.Obj m' Q) β).1)
        (F.pullback φ f)) := fun F ↦
    (heq_of_eq (LevelString.ofHom_pullback _ φ f)).trans (LevelString.heq_ofHom hW HEq.rfl)
  have loop : ∀ {W W' : Fin 2 → LevelData k m' Q} {x y : LevelString W} {x' y' : LevelString W'},
      W = W' → HEq x x' → HEq y y' → ∀ (θ : x ⟶ y) (θ' : x' ⟶ y') (β : Fin 2),
        HEq (θ.app (le_refl β)) (θ'.app (le_refl β)) := by
    intro W W' x y x' y' hW hx hy θ θ' β
    subst hW
    cases eq_of_heq hx
    cases eq_of_heq hy
    exact heq_of_eq ((LevelString.app_refl θ β).trans (LevelString.app_refl θ' β).symm)
  exact heq_stringIncl_map_congr hV (hx F) (hx G) (LevelString.heq_of_app hW (hx F) (hx G)
    fun {β γ} h ↦ by
      fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide))
      · exact loop hW (hx F) (hx G) _ _ 0
      · exact HEq.rfl
      · exact loop hW (hx F) (hx G) _ _ 1)

/-- Equal icons between equal morphisms of equal diagrams give equal morphisms of strings. -/
theorem homStringMap_congr {L₀ L₁ L₀' L₁' : C.Obj m P} (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {F G : LevelHom L₀.1 L₁.1} {F' G' : LevelHom L₀'.1 L₁'.1} (hF : HEq F F') (hG : HEq G G')
    {η : F ⟶ G} {η' : F' ⟶ G'} (h : HEq η η') (hη : LevelHom.IsIsoDiag η)
    (hη' : LevelHom.IsIsoDiag η') : HEq (homStringMap η hη) (homStringMap η' hη') := by
  subst h₀ h₁
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq h
  rfl

end BraidedDualizability.TensModel.LevelCondition

end
