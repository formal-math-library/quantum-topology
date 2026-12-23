import Canon.PrTensor.Presentation.Proofs.Model.StringCells

/-!
# Strings of length one with prescribed ends

Two strings of length zero and a morphism between their vertices determine a string of length
one that has exactly these ends.

## Main results

* `BraidedDualizability.TensModel.LevelCondition.exists_string_ends`: strings with prescribed ends
  exist.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P]

namespace LevelString

/-- Strings of length `0` with the same edge and the same comparison with the identity are
equal. -/
theorem eq_of_subsingleton {R : Type} [Preorder R] [Subsingleton R] {V : R → LevelData k m P}
    {x y : LevelString V} (hm : ∀ β, x.map (le_refl β) = y.map (le_refl β))
    (hid : ∀ β, HEq (x.idIso β) (y.idIso β)) : x = y := by
  obtain ⟨M, I, K, _, _, cx⟩ := x
  obtain ⟨M', I', K', _, _, cy⟩ := y
  obtain rfl : @M = @M' := funext fun β ↦ funext fun γ ↦ funext fun h ↦ by
    obtain rfl := Subsingleton.elim β γ
    exact hm β
  obtain rfl : I = I' := funext fun β ↦ eq_of_heq (hid β)
  obtain rfl : @K = @K' := by
    funext β γ δ h h'
    obtain rfl := Subsingleton.elim β γ
    obtain rfl := Subsingleton.elim β δ
    refine Iso.ext (LevelHom.hom_ext_cell fun S i j e X ↦ ?_)
    exact (cancel_epi ((((LevelString.cellIso (I β) S e)).app
        ((((M h).hom S).app i j e).obj X)).hom)).1
      ((cx h S e X).trans (cy h S e X).symm)
  rfl

/-- Strings of length `0` with equal vertices, edges and comparisons with identities are equal. -/
theorem heq_of_subsingleton {R : Type} [Preorder R] [Subsingleton R] {V V' : R → LevelData k m P}
    (eV : V = V') {x : LevelString V} {y : LevelString V'}
    (hm : ∀ β, HEq (x.map (le_refl β)) (y.map (le_refl β)))
    (hid : ∀ β, HEq (x.idIso β) (y.idIso β)) : HEq x y := by
  subst eV
  exact heq_of_eq (eq_of_subsingleton (fun β ↦ eq_of_heq (hm β)) hid)

variable {V : Fin 2 → LevelData k m P}

/-- The edges of the string of length `1` between two strings of length `0`. -/
def betweenMap (F : LevelHom (V 0) (V 1)) (e₀ : LevelHom (V 0) (V 0))
    (e₁ : LevelHom (V 1) (V 1)) : ∀ β γ : Fin 2, β ≤ γ → LevelHom (V β) (V γ) := fun β γ h ↦
  match β, γ, h with
  | 0, 0, _ => e₀
  | 0, 1, _ => F
  | 1, 1, _ => e₁
  | 1, 0, h => absurd h (by decide)

/-- The comparisons of the string of length `1` of a morphism with the string between two strings
of length `0`. -/
def betweenIso (F : LevelHom (V 0) (V 1)) {e₀ : LevelHom (V 0) (V 0)}
    {e₁ : LevelHom (V 1) (V 1)} (i₀ : LevelHom.id (V 0) ≅ e₀) (i₁ : LevelHom.id (V 1) ≅ e₁) :
    ∀ β γ : Fin 2, ∀ h : β ≤ γ, (ofHom F).map h ≅ betweenMap F e₀ e₁ β γ h := fun β γ h ↦
  match β, γ, h with
  | 0, 0, _ => i₀
  | 0, 1, _ => Iso.refl F
  | 1, 1, _ => i₁
  | 1, 0, h => absurd h (by decide)

/-- The string of length `1` of a morphism with prescribed comparisons at its two ends. -/
def between (F : LevelHom (V 0) (V 1)) {e₀ : LevelHom (V 0) (V 0)}
    {e₁ : LevelHom (V 1) (V 1)} (i₀ : LevelHom.id (V 0) ≅ e₀) (i₁ : LevelHom.id (V 1) ≅ e₁) :
    LevelString V :=
  (ofHom F).transport (fun {β γ} h ↦ betweenMap F e₀ e₁ β γ h)
    fun {β γ} h ↦ betweenIso F i₀ i₁ β γ h

end LevelString

namespace LevelCondition

variable {C : LevelCondition k}

/-- A morphism between the vertices of two strings of length `0` is the edge of a string of length
`1` with these as its ends. -/
theorem exists_string_ends (x y : C.StringCat m P (Fin 1)) (F : LevelHom (x.1 0).1 (y.1 0).1) :
    ∃ f : C.StringCat m P (Fin 2),
      (restrictStrings (ColourMap.id m) OrderHom.id (SimplexCategory.δ 1).toOrderHom).obj f = x ∧
      (restrictStrings (ColourMap.id m) OrderHom.id (SimplexCategory.δ 0).toOrderHom).obj f = y ∧
      ∃ (V : Fin 2 → C.Obj m P) (e₀ : LevelHom (V 0).1 (V 0).1) (e₁ : LevelHom (V 1).1 (V 1).1)
        (i₀ : LevelHom.id (V 0).1 ≅ e₀) (i₁ : LevelHom.id (V 1).1 ≅ e₁)
        (G : LevelHom (V 0).1 (V 1).1), HEq G F ∧
          f = ⟨V, LevelString.between (V := fun β ↦ (V β).1) G i₀ i₁⟩ := by
  obtain ⟨V, x⟩ := x
  obtain ⟨W, y⟩ := y
  let U : Fin 2 → C.Obj m P := ![V 0, W 0]
  refine ⟨⟨U, LevelString.between (V := fun β ↦ (U β).1) F (x.idIso 0) (y.idIso 0)⟩, ?_, ?_,
    U, x.map (le_refl (0 : Fin 1)), y.map (le_refl (0 : Fin 1)), x.idIso 0, y.idIso 0, F, HEq.rfl,
    rfl⟩
  · refine Eq.trans ?_ (Functor.congr_obj (restrictStrings_id (C := C) (R := Fin 1)) ⟨V, x⟩)
    refine Sigma.ext (funext fun β ↦ ?_)
      (LevelString.heq_of_subsingleton (R := Fin 1) (funext fun β ↦ ?_) (fun β ↦ ?_) fun β ↦ ?_) <;>
      fin_cases β
    all_goals first | rfl |
      exact heq_of_eq (Iso.ext (LevelHom.hom_ext_cell fun S i j e X ↦ Category.id_comp _))
  · refine Eq.trans ?_ (Functor.congr_obj (restrictStrings_id (C := C) (R := Fin 1)) ⟨W, y⟩)
    refine Sigma.ext (funext fun β ↦ ?_)
      (LevelString.heq_of_subsingleton (R := Fin 1) (funext fun β ↦ ?_) (fun β ↦ ?_) fun β ↦ ?_) <;>
      fin_cases β
    all_goals first | rfl |
      exact heq_of_eq (Iso.ext (LevelHom.hom_ext_cell fun S i j e X ↦ Category.id_comp _))

end LevelCondition

end BraidedDualizability.TensModel

end
