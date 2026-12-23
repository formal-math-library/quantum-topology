import Canon.PrTensor.Presentation.Proofs.Model4.Colour.MoritaGrid
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridStrings
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringExtend

/-!
# Strings of length zero over no colour

Strings over a point with the same vertex are isomorphic. As there is at most one grid of
the model over no colour, two strings of length `0` over no colour are isomorphic.

## Main results

* `BraidedDualizability.BrTensModel.GridString.nonempty_iso_of_subsingleton`: strings over a
  point with given vertices are isomorphic.
* `BraidedDualizability.BrTensModel.moritaGridCondition.nonempty_iso_zero_atSecond`: over no
  colour there is one string of length `0` up to isomorphism.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]

/-- Strings over a point with the same vertices are isomorphic. -/
theorem GridString.nonempty_iso_of_subsingleton [Subsingleton R] {V : R → GridData k m P Q}
    (x y : GridString V) : Nonempty (x ≅ y) := by
  have a : ∀ {β γ : R} (h : β ≤ γ), ∃ a : x.map h ⟶ y.map h,
      β = γ → HEq a ((x.idIso β).inv ≫ (y.idIso β).hom) := by
    intro β γ h
    obtain rfl := Subsingleton.elim β γ
    exact ⟨(x.idIso β).inv ≫ (y.idIso β).hom, fun _ ↦ HEq.rfl⟩
  choose a ha using @a
  have ha' (β : R) : a (le_refl β) = (x.idIso β).inv ≫ (y.idIso β).hom :=
    eq_of_heq (ha (le_refl β) rfl)
  let η : x ⟶ y :=
    { app := fun h ↦ a h
      isIso_diag := fun {β γ} h ↦ by
        obtain rfl := Subsingleton.elim β γ
        rw [ha']
        exact GridHom.isIsoDiag_of_isIso _
      idIso_comm := fun β ↦ by rw [ha', Iso.hom_inv_id_assoc]
      compIso_comm := fun {β γ δ} h h' ↦ by
        obtain rfl := Subsingleton.elim β γ
        obtain rfl := Subsingleton.elim β δ
        rw [ha']
        exact comm_refl_right _ _ }
  exact ⟨@asIso _ _ _ _ η (isIso_hom η)⟩

namespace GridCondition

variable {C : GridCondition k}

/-- For a condition satisfied by at most one grid over no colour, strings over a point of such
grids are isomorphic. -/
theorem nonempty_iso_of_card_zero [Subsingleton (C.Obj 0 P Q)] [Subsingleton R]
    (x y : C.StringCat 0 P Q R) : Nonempty (x ≅ y) := by
  obtain ⟨V, s⟩ := x
  obtain ⟨W, t⟩ := y
  obtain rfl : V = W := Subsingleton.elim V W
  obtain ⟨i⟩ := GridString.nonempty_iso_of_subsingleton s t
  exact ⟨(C.stringIncl V).mapIso i⟩

end GridCondition

namespace moritaGridCondition

/-- With the second index of grids fixed, over no colour there is at most one string of length
`0` up to isomorphism. -/
theorem nonempty_iso_zero_atSecond (q : SimplexCategory) {a : ℕ}
    (x y : ((moritaGridCondition k).stringDiagram.atSecond q).cat 0 a 0) : Nonempty (x ≅ y) :=
  have h : ∀ x y : (moritaGridCondition k).StringCat 0 (Fin (a + 1)) (Fin (q.len + 1)) (Fin 1),
      Nonempty (x ≅ y) :=
    GridCondition.nonempty_iso_of_card_zero
  h x y

end moritaGridCondition

end BraidedDualizability.BrTensModel

end
