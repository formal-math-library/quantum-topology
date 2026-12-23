import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneIcon
import Canon.PrTensor.Presentation.Proofs.Model4.Core.TransposeMorphisms

/-!
# Transposition of icons of planes

The icons of the columns of an icon of planes are an icon of the transposed morphisms. This gives
a strictly involutive functor which respects restriction and invertibility on degenerate boxes.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneHom.transposeFunctor`: transposition of morphisms and
  icons.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P P' Q Q' : Type} [Preorder P] [Preorder P'] [Preorder Q]
  [Preorder Q'] {A B C : Plane k P Q}

namespace PlaneHom

/-- Transposition of morphisms of planes and of their icons. -/
def transposeFunctor : PlaneHom A B ⥤ PlaneHom A.transpose B.transpose where
  obj F := F.transpose
  map η :=
    { app := fun i j h ↦ (colFunctor i j h).map η
      vμ_comm := fun {_ _ _} h h' {_ _} g X Y ↦
        ((η.app _ _ g).μ_comm h h' X Y).trans (Category.assoc _ _ _).symm
      vε_comm := fun i {_ _} g ↦ (η.app _ _ g).ε_comm i }

/-- The transpose of an icon invertible on degenerate boxes is invertible there. -/
theorem IsIsoDiag.transpose {F G : PlaneHom A B} {η : F ⟶ G} (hη : IsIsoDiag η) :
    IsIsoDiag (transposeFunctor.map η) where
  row h p X := hη.col p h X
  col i _ _ g X := hη.row g i X

end PlaneHom

end BraidedDualizability.BrTensModel

end
