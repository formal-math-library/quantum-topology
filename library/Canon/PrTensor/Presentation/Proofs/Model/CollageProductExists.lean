import Canon.PrTensor.Presentation.Proofs.Model.CollageProductCollage
import Canon.PrTensor.Presentation.Proofs.Model.InterchangeCollage

/-!
# Products of collages exist

Two collages of the Morita kind have a product of that kind which is a Deligne–Kelly product at
every category of cells, with pairs as bases: compositions are universal by interchange.

## Main results

* `BraidedDualizability.TensModel.exists_collageProduct`.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B : Collage k P}

namespace CollageBases

variable (D : CollageBases A B)

/-- The pairs of the product of two collages are bases. -/
theorem isBase_pairs (i j : P) (h : i ≤ j) : IsBase k (D.product.pairs i j h) :=
  (D.isBase i j h).of_iso (Functor.currying.counitIso.app (D.box i j h)).symm

/-- The product of two collages of the Morita kind is of that kind. -/
theorem isMoritaDiagram (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram) :
    D.collage.IsMoritaDiagram where
  universal h h' := CollageProduct.isBalancedDeligneKellyProduct (Φ := D.product) hA hB
    D.isDeligneProduct D.isBase_pairs h h'

end CollageBases

/-- Two collages of the Morita kind have a product of that kind which is a Deligne–Kelly product
at every category of cells and has pairs as bases. -/
theorem exists_collageProduct (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram) :
    ∃ (C : Collage k P) (Φ : CollageProduct A B C), C.IsMoritaDiagram ∧
      (∀ i j h, IsDeligneKellyProduct k (Φ.functor i j h)) ∧
        ∀ i j h, IsBase k (Φ.pairs i j h) := by
  obtain ⟨D⟩ := nonempty_collageBases A B
  exact ⟨D.collage, D.product, D.isMoritaDiagram hA hB, D.isDeligneProduct, D.isBase_pairs⟩

end BraidedDualizability.TensModel

end
