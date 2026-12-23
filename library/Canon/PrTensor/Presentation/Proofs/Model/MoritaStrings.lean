import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.DiagramSegal
import Canon.PrTensor.Presentation.Proofs.Model.MoritaCondition
import Canon.PrTensor.Presentation.Proofs.Model.StringExtension

/-!
# The diagram of strings of Morita diagrams

`BraidedDualizability.TensModel.moritaStrings` is the diagram of categories of strings that the
model of `Tens` is built from. The constant string at a diagram satisfying a condition restricts
to the constant string at the restricted diagram, in every direction and on the nose.

## Main definitions

* `BraidedDualizability.TensModel.LevelCondition.constString`: constant strings.
* `BraidedDualizability.TensModel.moritaStrings`: the diagram of strings of Morita diagrams.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k]

namespace LevelCondition

variable {C : LevelCondition k} {m m' : ℕ} {P Q R R' : Type} [Preorder P] [Preorder Q] [Preorder R]
  [Preorder R']

/-- The constant string at a diagram, as a string with any vertices. -/
def constString (L : C.Obj m P) : C.StringCat m P R :=
  ⟨fun _ ↦ L, LevelString.const L.1⟩

/-- Restrictions of constant strings are constant. -/
theorem restrictStrings_constString (L : C.Obj m P) (φ : ColourMap m' m) (f : Q →o P)
    (g : R' →o R) :
    (restrictStrings (C := C) φ f g).obj (constString (R := R) L) =
      constString (L.pullback φ f) := by
  have h : (LevelHom.id L.1).pullback φ f = LevelHom.id (L.1.pullback φ f) :=
    eq_of_heq (LevelHom.heq_of_data rfl rfl (fun _ ↦ HEq.rfl) (fun _ _ _ _ ↦ HEq.rfl)
      fun _ _ _ _ ↦ HEq.rfl)
  exact Sigma.ext rfl (heq_of_eq (LevelString.eq_of_heq_components (fun _ _ _ ↦ h)
    (fun _ ↦ LevelHom.iso_heq_of_app rfl rfl (heq_of_eq h) (heq_of_eq h) fun _ ↦ HEq.rfl)
    fun _ _ _ _ _ ↦ LevelHom.iso_heq_of_app rfl rfl
      (LevelHom.heq_comp rfl rfl rfl (heq_of_eq h) (heq_of_eq h)) (heq_of_eq h) fun _ ↦ HEq.rfl))

/-- Restriction in the first direction, as a restriction of strings. -/
theorem restrA_obj {m a a' b : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (x : C.stringDiagram.cat m a b) :
    (C.stringDiagram.restrA m f b).obj x =
      (restrictStrings (C := C) (P := Fin (a + 1)) (Q := Fin (a' + 1)) (R := Fin (b + 1))
        (ColourMap.id m) f.toOrderHom OrderHom.id).obj x :=
  rfl

/-- Restriction along pointed maps, as a restriction of strings. -/
theorem restrGamma_obj {m m' a b : ℕ} (f : SegalGamma.mk m ⟶ SegalGamma.mk m')
    (x : C.stringDiagram.cat m a b) :
    (C.stringDiagram.restrGamma f a b).obj x =
      (restrictStrings (C := C) (P := Fin (a + 1)) (Q := Fin (a + 1)) (R := Fin (b + 1))
        (SegalGamma.colour f) OrderHom.id OrderHom.id).obj x :=
  rfl

/-- Constant strings restrict along pointed maps to constant strings. -/
theorem restrGamma_constString {m m' a b : ℕ} (f : SegalGamma.mk m ⟶ SegalGamma.mk m')
    (L : C.Obj m (Fin ((⦋a⦌ : SimplexCategory).len + 1))) :
    (C.stringDiagram.restrGamma f a b).obj (constString L) =
      constString (L.pullback (SegalGamma.colour f) OrderHom.id) :=
  (restrGamma_obj f (constString L)).trans
    (restrictStrings_constString (R := Fin (b + 1)) L (SegalGamma.colour f) OrderHom.id
      OrderHom.id)

/-- Constant strings restrict in the first direction to constant strings. -/
theorem restrA_constString {m a a' b : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (L : C.Obj m (Fin ((⦋a⦌ : SimplexCategory).len + 1))) :
    (C.stringDiagram.restrA m f b).obj (constString L) =
      constString (L.pullback (ColourMap.id m) f.toOrderHom) :=
  (restrA_obj f (constString L)).trans
    (restrictStrings_constString (R := Fin (b + 1)) L (ColourMap.id m) f.toOrderHom OrderHom.id)

/-- Restrictions of constant strings in the second direction are constant. -/
theorem restrB_constString {m a b b' : ℕ}
    (L : C.Obj m (Fin ((⦋a⦌ : SimplexCategory).len + 1)))
    (f : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    (C.stringDiagram.restrB m a f).obj (constString L) = constString L := by
  refine (restrictStrings_constString L _ _ _).trans (congrArg constString ?_)
  rfl

end LevelCondition

variable (k) in
/-- The diagram of strings of the Morita 3-category. -/
abbrev moritaStrings : BrTensModel.Universe.TensorMoritaDiagram.{u + 1} :=
  (moritaCondition k).stringDiagram

end BraidedDualizability.TensModel

end
