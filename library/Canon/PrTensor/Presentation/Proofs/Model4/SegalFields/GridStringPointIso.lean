import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridCondition
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringExtension
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.NoColour

/-!
# Strings over a point

As strings over a point with the same vertex are isomorphic, strings over a point with any
vertices are constant strings up to isomorphism.

## Main definitions

* `BraidedDualizability.BrTensModel.GridCondition.constString`: constant strings.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.nonempty_iso_constString`.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q] {R : Type}
  [Preorder R]

namespace GridCondition

variable {C : GridCondition k}

/-- The constant string at a grid, with any vertices. -/
def constString (L : C.Obj m P Q) : C.StringCat m P Q R :=
  ⟨fun _ ↦ L, GridString.const L.1⟩

/-- Restrictions of constant strings are constant. -/
theorem restrictStrings_constString {m' : ℕ} {P' Q' R' : Type} [Preorder P'] [Preorder Q']
    [Preorder R'] (L : C.Obj m P Q) (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q)
    (r : R' →o R) :
    (restrictStrings (C := C) φ f e r).obj (constString L) = constString (L.pullback φ f e) :=
  stringCat_ext rfl (heq_of_eq (GridString.pullback_const L.1 φ f e r))

/-- A string over a point is constant at its vertex. -/
theorem nonempty_iso_constString (x : C.StringCat m P Q (Fin 1)) :
    Nonempty (constString (R := Fin 1) (x.1 0) ≅ x) := by
  obtain ⟨V, s⟩ := x
  obtain ⟨L, rfl⟩ : ∃ L, V = fun _ ↦ L := ⟨V 0, funext fun β ↦ by rw [Subsingleton.elim β 0]⟩
  obtain ⟨i⟩ := GridString.nonempty_iso_of_subsingleton (GridString.const L.1) s
  exact ⟨(C.stringIncl _).mapIso i⟩

end GridCondition

end BraidedDualizability.BrTensModel

end
