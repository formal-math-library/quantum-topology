import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridCondition
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringCells

/-!
# Strings of grids of length one with prescribed ends

Two strings of length zero and a morphism between their vertices determine a string of length one
that has exactly these ends.

## Main results

* `BraidedDualizability.BrTensModel.GridString.heq_of_subsingleton`: strings of length zero are
  known by their loop and its comparison with the identity.
* `BraidedDualizability.BrTensModel.GridCondition.exists_string_ends`: strings with prescribed ends
  exist.
-/

universe u

noncomputable section

open CategoryTheory Simplicial

namespace BraidedDualizability.BrTensModel

open Canon TensModel

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

namespace GridString

/-- Strings of length `0` with the same edge and the same comparison with the identity are
equal. -/
theorem eq_of_subsingleton {R : Type} [Preorder R] [Subsingleton R] {V : R → GridData k m P Q}
    {x y : GridString V} (hm : ∀ β, x.map (le_refl β) = y.map (le_refl β))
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
    refine Iso.ext (GridHom.hom_ext_cell fun S p q g i j e X ↦ ?_)
    exact (cancel_epi ((((cellIso (I β) S g e)).app (((M h).box S g e).obj X)).hom)).1
      ((cx h S g e X).trans (cy h S g e X).symm)
  rfl

/-- Strings of length `0` with equal vertices, edges and comparisons with identities are equal. -/
theorem heq_of_subsingleton {R : Type} [Preorder R] [Subsingleton R] {V V' : R → GridData k m P Q}
    (eV : V = V') {x : GridString V} {y : GridString V'}
    (hm : ∀ β, HEq (x.map (le_refl β)) (y.map (le_refl β)))
    (hid : ∀ β, HEq (x.idIso β) (y.idIso β)) : HEq x y := by
  subst eV
  exact heq_of_eq (eq_of_subsingleton (fun β ↦ eq_of_heq (hm β)) hid)

variable {V : Fin 2 → GridData k m P Q}

/-- The edges of the string of length `1` between two strings of length `0`. -/
def betweenMap (F : GridHom (V 0) (V 1)) (e₀ : GridHom (V 0) (V 0))
    (e₁ : GridHom (V 1) (V 1)) : ∀ β γ : Fin 2, β ≤ γ → GridHom (V β) (V γ) := fun β γ h ↦
  match β, γ, h with
  | 0, 0, _ => e₀
  | 0, 1, _ => F
  | 1, 1, _ => e₁
  | 1, 0, h => absurd h (by decide)

/-- The comparisons of the string of length `1` of a morphism with the string between two strings
of length `0`. -/
def betweenIso (F : GridHom (V 0) (V 1)) {e₀ : GridHom (V 0) (V 0)}
    {e₁ : GridHom (V 1) (V 1)} (i₀ : GridHom.id (V 0) ≅ e₀) (i₁ : GridHom.id (V 1) ≅ e₁) :
    ∀ β γ : Fin 2, ∀ h : β ≤ γ, (ofHom F).map h ≅ betweenMap F e₀ e₁ β γ h := fun β γ h ↦
  match β, γ, h with
  | 0, 0, _ => i₀
  | 0, 1, _ => Iso.refl F
  | 1, 1, _ => i₁
  | 1, 0, h => absurd h (by decide)

/-- The string of length `1` of a morphism with prescribed comparisons at its two ends. -/
def between (F : GridHom (V 0) (V 1)) {e₀ : GridHom (V 0) (V 0)}
    {e₁ : GridHom (V 1) (V 1)} (i₀ : GridHom.id (V 0) ≅ e₀) (i₁ : GridHom.id (V 1) ≅ e₁) :
    GridString V :=
  (ofHom F).transport (fun {β γ} h ↦ betweenMap F e₀ e₁ β γ h)
    fun {β γ} h ↦ betweenIso F i₀ i₁ β γ h

end GridString

namespace GridCondition

variable {C : GridCondition k}

/-- A morphism between the vertices of two strings of length `0` is the edge of a string of length
`1` with these as its ends. -/
theorem exists_string_ends (x y : C.StringCat m P Q (Fin 1)) (F : GridHom (x.1 0).1 (y.1 0).1) :
    ∃ f : C.StringCat m P Q (Fin 2),
      (restrictVertices (C := C) (SimplexCategory.δ 1).toOrderHom).obj f = x ∧
      (restrictVertices (C := C) (SimplexCategory.δ 0).toOrderHom).obj f = y ∧
      HEq (f.2.map (Fin.zero_le (1 : Fin 2))) F := by
  obtain ⟨V, x⟩ := x
  obtain ⟨W, y⟩ := y
  let U : Fin 2 → C.Obj m P Q := ![V 0, W 0]
  refine ⟨⟨U, GridString.between (V := fun β ↦ (U β).1) F (x.idIso 0) (y.idIso 0)⟩, ?_, ?_,
    HEq.rfl⟩
  · refine Sigma.ext (funext fun β ↦ ?_)
      (GridString.heq_of_subsingleton (R := Fin 1) (funext fun β ↦ ?_) (fun β ↦ ?_) fun β ↦ ?_) <;>
      fin_cases β
    all_goals first | rfl |
      exact heq_of_eq (Iso.ext (GridHom.hom_ext_cell fun S p q g i j e X ↦ Category.id_comp _))
  · refine Sigma.ext (funext fun β ↦ ?_)
      (GridString.heq_of_subsingleton (R := Fin 1) (funext fun β ↦ ?_) (fun β ↦ ?_) fun β ↦ ?_) <;>
      fin_cases β
    all_goals first | rfl |
      exact heq_of_eq (Iso.ext (GridHom.hom_ext_cell fun S p q g i j e X ↦ Category.id_comp _))

end GridCondition

end BraidedDualizability.BrTensModel

end
