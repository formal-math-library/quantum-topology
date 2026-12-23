import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridString
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridHomTranspose

/-!
# Transposition of strings of grids

A string of grids gives one of the transposed grids with the same edges, transposed. Transposing
twice gives the string back and transposition commutes with restriction, over equal vertices.

## Main definitions

* `BraidedDualizability.BrTensModel.GridString.transposeFunctor`: transposition of strings and of
  their icons.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m m' : ℕ} {P Q P' Q' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q'] {R R' : Type} [Preorder R] [Preorder R']

namespace GridString

variable {V : R → GridData k m P Q}

/-- The string of the transposed grids. -/
def transpose (x : GridString V) : GridString fun β ↦ (V β).transpose where
  map h := (x.map h).transpose
  idIso β := GridHom.transposeFunctor.mapIso (x.idIso β)
  compIso h h' := GridHom.transposeFunctor.mapIso (x.compIso h h')
  assoc h h' h'' S _ _ a _ _ g := x.assoc h h' h'' S g a
  id_comp h S _ _ a _ _ g := x.id_comp h S g a
  comp_id h S _ _ a _ _ g := x.comp_id h S g a

/-- Transposition of strings and of their icons. -/
def transposeFunctor : GridString V ⥤ GridString fun β ↦ (V β).transpose where
  obj x := x.transpose
  map η :=
    { app := fun h ↦ GridHom.transposeFunctor.map (η.app h)
      idIso_comm := fun β ↦ GridHom.hom_ext_cell fun S _ _ g _ _ e X ↦
        congrArg (fun t ↦ GridHom.Icon.cellApp t S e g X) (η.idIso_comm β)
      compIso_comm := fun h h' ↦ GridHom.hom_ext_cell fun S _ _ g _ _ e X ↦
        congrArg (fun t ↦ GridHom.Icon.cellApp t S e g X) (η.compIso_comm h h')
      isIso_diag := fun h ↦ (η.isIso_diag h).transpose }

/-- Transposing a string twice gives it back. -/
theorem heq_transpose_transpose (x : GridString V) : HEq x.transpose.transpose x := by
  have e : ∀ β, (V β).transpose.transpose = V β := fun β ↦ (V β).transpose_transpose
  refine ext_of_heq (funext e) (fun h ↦ (x.map h).heq_transpose_transpose) (fun β ↦ ?_)
    fun {β γ δ} h h' ↦ ?_
  · refine GridHom.iso_heq (e β) (e β) (GridHom.id_heq (e β))
      (x.map (le_refl β)).heq_transpose_transpose ?_
    intro S p q g i j a X X' hX
    cases eq_of_heq hX
    exact HEq.rfl
  · refine GridHom.iso_heq (e β) (e δ)
      (GridHom.comp_heq (e β) (e γ) (e δ) (x.map h).heq_transpose_transpose
        (x.map h').heq_transpose_transpose)
      (x.map (h.trans h')).heq_transpose_transpose ?_
    intro S p q g i j a X X' hX
    cases eq_of_heq hX
    exact HEq.rfl

/-- Transposing an icon of strings twice gives it back. -/
theorem heq_transposeFunctor_map_transpose {x y : GridString V} (η : x ⟶ y) :
    HEq (transposeFunctor.map (transposeFunctor.map η)) η :=
  heq_of_app (funext fun β ↦ (V β).transpose_transpose) x.heq_transpose_transpose
    y.heq_transpose_transpose fun h ↦ GridHom.heq_transposeFunctor_transposeFunctor (η.app h)

/-- Transposition commutes with restriction. -/
theorem heq_transpose_pullback (x : GridString V) (φ : ColourMap m' m) (f : P' →o P)
    (e : Q' →o Q) (r : R' →o R) :
    HEq (x.pullback φ f e r).transpose (x.transpose.pullback φ e f r) := by
  have w : ∀ β, ((V (r β)).pullback φ f e).transpose = (V (r β)).transpose.pullback φ e f :=
    fun β ↦ (V (r β)).transpose_pullback φ f e
  refine ext_of_heq (funext w)
    (fun h ↦ (x.map (r.monotone h)).heq_transpose_pullback φ f e) (fun β ↦ ?_)
    fun {β γ δ} h h' ↦ ?_
  · refine GridHom.iso_heq (w β) (w β) (GridHom.id_heq (w β))
      ((x.map (r.monotone (le_refl β))).heq_transpose_pullback φ f e) ?_
    intro S p q g i j a X X' hX
    cases eq_of_heq hX
    exact HEq.rfl
  · refine GridHom.iso_heq (w β) (w δ)
      (GridHom.comp_heq (w β) (w γ) (w δ) ((x.map (r.monotone h)).heq_transpose_pullback φ f e)
        ((x.map (r.monotone h')).heq_transpose_pullback φ f e))
      ((x.map (r.monotone (h.trans h'))).heq_transpose_pullback φ f e) ?_
    intro S p q g i j a X X' hX
    cases eq_of_heq hX
    exact HEq.rfl

/-- Transposition of icons of strings commutes with restriction. -/
theorem heq_transposeFunctor_pullback {x y : GridString V} (η : x ⟶ y) (φ : ColourMap m' m)
    (f : P' →o P) (e : Q' →o Q) (r : R' →o R) :
    HEq (transposeFunctor.map ((pullbackFunctor φ f e r).map η))
      ((pullbackFunctor φ e f r).map (transposeFunctor.map η)) :=
  heq_of_app (funext fun β ↦ (V (r β)).transpose_pullback φ f e)
    (x.heq_transpose_pullback φ f e r) (y.heq_transpose_pullback φ f e r)
    fun h ↦ GridHom.heq_transposeFunctor_pullback (η.app (r.monotone h)) φ f e

end GridString

end BraidedDualizability.BrTensModel

end
