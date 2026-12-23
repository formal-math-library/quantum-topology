import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridPullbackId
import Canon.PrTensor.Presentation.Proofs.Model4.Core.TransposeIcon

/-!
# Transposition of morphisms of grids and of their icons

A morphism of grids gives one of the transposed grids: the morphisms of planes are transposed and
the comparisons of products and of unit cells are read with the boxes exchanged. Transposing twice
gives the morphism back and transposition commutes with restriction; both are stated up to `HEq`,
as they hold over equal grids.

## Main definitions

* `BraidedDualizability.BrTensModel.GridHom.transpose`: the transposed morphism.
* `BraidedDualizability.BrTensModel.GridHom.transposeFunctor`: transposition of icons.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m m' : ℕ} {P Q P' Q' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q']

namespace PlaneHom

variable {A B : Plane k P Q}

/-- Transposing a morphism of planes twice gives it back, over the planes themselves. -/
theorem heq_transpose_transpose (F : PlaneHom A B) : HEq F.transpose.transpose F := by
  refine heq_of_heq A.transpose_transpose B.transpose_transpose (fun p q g ↦ HEq.rfl) ?_
    fun p {i j} h ↦ HEq.rfl
  intro p q r g g' i j h X Y X' Y' hX hY
  cases eq_of_heq hX
  cases eq_of_heq hY
  exact HEq.rfl

/-- Transposition commutes with restriction, over the planes themselves. -/
theorem heq_transpose_restrict (F : PlaneHom A B) (f : P' →o P) (e : Q' →o Q) :
    HEq (F.restrict f e).transpose (F.transpose.restrict e f) := by
  refine heq_of_heq (A.transpose_restrict f e) (B.transpose_restrict f e) (fun p q g ↦ HEq.rfl) ?_
    fun p {i j} h ↦ HEq.rfl
  intro p q r g g' i j h X Y X' Y' hX hY
  cases eq_of_heq hX
  cases eq_of_heq hY
  exact HEq.rfl

end PlaneHom

namespace GridHom

variable {L L' L'' : GridData k m P Q}

/-- The morphism of the transposed grids. -/
def transpose (F : GridHom L L') : GridHom L.transpose L'.transpose where
  hom S := (F.hom S).transpose
  ν {_ _ _} s {_ _} h {_ _} g X Y := F.ν s g h X Y
  oneIso {_} hS {_ _} h {_ _} g := F.oneIso hS g h
  ν_naturality {_ _ _} s {_ _} h {_ _} g := F.ν_naturality s g h
  ν_comp {_ _ _} s {_ _} h {_ _ _} g g' := F.ν_vcomp s g g' h
  ν_unit {_ _ _} s {_ _} h p := F.ν_vunit s p h
  ν_vcomp {_ _ _} s {_ _ _} h h' {_ _} g := F.ν_comp s g h h'
  ν_vunit {_ _ _} s i {_ _} g := F.ν_unit s g i
  oneIso_comp {_} hS {_ _} h {_ _ _} g g' := F.oneIso_vcomp hS g g' h
  oneIso_unit {_} hS {_ _} h p := F.oneIso_vunit hS p h
  oneIso_vcomp {_} hS {_ _ _} h h' {_ _} g := F.oneIso_comp hS g h h'
  oneIso_vunit {_} hS i {_ _} g := F.oneIso_unit hS g i
  ν_α {_ _ _ _ _ _} h₁ h₂ h₃ h₄ {_ _} h {_ _} g := F.ν_α h₁ h₂ h₃ h₄ g h
  ν_σ {_ _ _} h₁ h₂ {_ _} h {_ _} g := F.ν_σ h₁ h₂ g h
  ν_υ {_ _} hE h₁ {_ _} h {_ _} g := F.ν_υ hE h₁ g h

/-- Transposition of morphisms of grids and of their icons. -/
def transposeFunctor : GridHom L L' ⥤ GridHom L.transpose L'.transpose where
  obj F := F.transpose
  map η :=
    { app := fun S ↦ PlaneHom.transposeFunctor.map (η.app S)
      ν_comm := fun {_ _ _} s {_ _} h {_ _} g ↦ η.ν_comm s g h
      oneIso_comm := fun {_} hS {_ _} h {_ _} g ↦ η.oneIso_comm hS g h }

/-- The transpose of an icon invertible on degenerate boxes is invertible there. -/
theorem IsIsoDiag.transpose {F G : GridHom L L'} {η : F ⟶ G} (hη : IsIsoDiag η) :
    IsIsoDiag (transposeFunctor.map η) :=
  fun S ↦ (hη S).transpose

/-- Transposing a morphism twice gives it back. -/
theorem heq_transpose_transpose (F : GridHom L L') : HEq F.transpose.transpose F := by
  refine heq_of_heq L.transpose_transpose L'.transpose_transpose
    (fun S ↦ (F.hom S).heq_transpose_transpose) ?_ fun {S} hS {p q} g {i j} h ↦ HEq.rfl
  intro T U W s p q g i j h X Y X' Y' hX hY
  cases eq_of_heq hX
  cases eq_of_heq hY
  exact HEq.rfl

/-- Transposing an icon twice gives it back. -/
theorem heq_transposeFunctor_transposeFunctor {F G : GridHom L L'} (η : F ⟶ G) :
    HEq (transposeFunctor.map (transposeFunctor.map η)) η := by
  refine icon_heq L.transpose_transpose L'.transpose_transpose F.heq_transpose_transpose
    G.heq_transpose_transpose ?_
  intro S p q g i j h X X' hX
  cases eq_of_heq hX
  exact HEq.rfl

/-- Transposition commutes with restriction. -/
theorem heq_transpose_pullback (F : GridHom L L') (φ : ColourMap m' m) (f : P' →o P)
    (e : Q' →o Q) : HEq (F.pullback φ f e).transpose (F.transpose.pullback φ e f) := by
  refine heq_of_heq (L.transpose_pullback φ f e) (L'.transpose_pullback φ f e)
    (fun S ↦ (F.hom (φ.toFun S)).heq_transpose_restrict f e) ?_
    fun {S} hS {p q} g {i j} h ↦ HEq.rfl
  intro T U W s p q g i j h X Y X' Y' hX hY
  cases eq_of_heq hX
  cases eq_of_heq hY
  exact HEq.rfl

/-- Transposition of icons commutes with restriction. -/
theorem heq_transposeFunctor_pullback {F G : GridHom L L'} (η : F ⟶ G) (φ : ColourMap m' m)
    (f : P' →o P) (e : Q' →o Q) :
    HEq (transposeFunctor.map ((pullbackFunctor φ f e).map η))
      ((pullbackFunctor φ e f).map (transposeFunctor.map η)) := by
  refine icon_heq (L.transpose_pullback φ f e) (L'.transpose_pullback φ f e)
    (F.heq_transpose_pullback φ f e) (G.heq_transpose_pullback φ f e) ?_
  intro S p q g i j h X X' hX
  cases eq_of_heq hX
  exact HEq.rfl

end GridHom

end BraidedDualizability.BrTensModel

end
