import Canon.PrTensor.Presentation.Proofs.Model4.Colour.MoritaGrid
import Canon.PrTensor.Presentation.Proofs.Model4.Product.GridTwoFaces

/-!
# Pairs of planes as grids of the model

A product of Morita planes which is a Deligne–Kelly product on every box is a grid of the model on
two points, whose images under the two projections, the product and the exchange are the grids of
the factors, of the product and of the exchanged product.

## Main definitions

* `BraidedDualizability.BrTensModel.moritaGridCondition.ofProduct`: the grid.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B C : Plane k P Q}

/-- An exchanged product is a Deligne–Kelly product on every box if the product is. -/
theorem isDeligneKellyProduct_flip_row (Φ : PlaneProduct A B C)
    (hΦ : ∀ p q g i j h, IsDeligneKellyProduct k ((Φ.row p q g).functor i j h)) :
    ∀ p q g i j h, IsDeligneKellyProduct k ((Φ.flip.row p q g).functor i j h) :=
  fun p q g i j h ↦ isDeligneKellyProduct_iff.1
    (isDeligneKellyProduct_flip (isDeligneKellyProduct_iff.2 (hΦ p q g i j h)))

namespace moritaGridCondition

variable (Φ : PlaneProduct A B C) (hA : A.IsMorita) (hB : B.IsMorita) (hC : C.IsMorita)
  (hΦ : ∀ p q g i j h, IsDeligneKellyProduct k ((Φ.row p q g).functor i j h))

/-- The grid on two points of a product of planes of the Morita 4-category. -/
def ofProduct : (moritaGridCondition k).Obj 2 P Q :=
  ⟨GridData.ofProduct Φ, GridData.isMorita_ofProduct hA hB hC hΦ,
    GridData.hasCanonicalUnits_ofProduct Φ⟩

/-- The first component of the grid of a product. -/
theorem pullback_fst_ofProduct :
    (ofProduct Φ hA hB hC hΦ).pullback (colourMap GridDiagram.fstMap) OrderHom.id OrderHom.id =
      ofPlane A hA :=
  Subtype.ext (GridData.pullback_fst_ofProduct Φ)

/-- The second component of the grid of a product. -/
theorem pullback_snd_ofProduct :
    (ofProduct Φ hA hB hC hΦ).pullback (colourMap GridDiagram.sndMap) OrderHom.id OrderHom.id =
      ofPlane B hB :=
  Subtype.ext (GridData.pullback_snd_ofProduct Φ)

/-- The product of the components of the grid of a product. -/
theorem pullback_mul_ofProduct :
    (ofProduct Φ hA hB hC hΦ).pullback (colourMap GridDiagram.mulMap) OrderHom.id OrderHom.id =
      ofPlane C hC :=
  Subtype.ext (GridData.pullback_mul_ofProduct Φ)

/-- The exchange of the components of the grid of a product. -/
theorem pullback_swap_ofProduct :
    (ofProduct Φ hA hB hC hΦ).pullback (colourMap GridDiagram.swapMap) OrderHom.id OrderHom.id =
      ofProduct Φ.flip hB hA hC (isDeligneKellyProduct_flip_row Φ hΦ) :=
  Subtype.ext (GridData.pullback_swap_ofProduct Φ)

/-- The grid of a product restricts to the grid of the restricted product. -/
theorem pullback_ofProduct {P' Q' : Type} [Preorder P'] [Preorder Q'] (f : P' →o P)
    (e : Q' →o Q) :
    (ofProduct Φ hA hB hC hΦ).pullback (ColourMap.id 2) f e =
      ofProduct (Φ.restrict f e) (hA.restrict f e) (hB.restrict f e) (hC.restrict f e)
        (fun p q g i j h ↦
          hΦ (e p) (e q) (e.monotone g) (f i) (f j) (f.monotone h)) :=
  Subtype.ext (GridData.pullback_id_ofProduct Φ f e)

/-- Grids of equal products are equal. -/
theorem ofProduct_congr {A' B' C' : Plane k P Q} {Φ' : PlaneProduct A' B' C'}
    (hA' : A'.IsMorita) (hB' : B'.IsMorita) (hC' : C'.IsMorita)
    (hΦ' : ∀ p q g i j h, IsDeligneKellyProduct k ((Φ'.row p q g).functor i j h))
    (eA : A = A') (eB : B = B') (eC : C = C') (e : HEq Φ Φ') :
    ofProduct Φ hA hB hC hΦ = ofProduct Φ' hA' hB' hC' hΦ' := by
  subst eA eB eC
  cases e
  rfl

end moritaGridCondition

end BraidedDualizability.BrTensModel

end
