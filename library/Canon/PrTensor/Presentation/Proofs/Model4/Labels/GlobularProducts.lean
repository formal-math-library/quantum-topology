import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularCells

/-!
# Products of strict cells in the globular part

The pairs of products of strict cells are globular, their ends being pairs of the dimension below,
and the maps between the levels of the globular part are restrictions. So products of strict cells
give products of the globular cells, over the given ones on the nose.

## Main definitions

* `BraidedDualizability.BrTensModel.StrictCells4.Products.globular`: the products in the globular
  part.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor

variable {k : Type u} [Field k] {S : SubBrTens k} {X : GammaSpace.{u + 1} 4}

namespace StrictCells4.Products

variable {K : StrictCells4 S X} (P : K.Products)

-- The fields quote long dependent types of the presentation.
set_option maxHeartbeats 3200000 in
/-- Products of strict cells give products of the globular cells. -/
def globular : K.globular.Products where
  objProd T := globularObject (P.objProd T)
  faces_objProd T := ⟨congrArg globularObject (P.faces_objProd T).1,
    congrArg globularObject (P.faces_objProd T).2.1,
    congrArg globularObject (P.faces_objProd T).2.2⟩
  oneProd PC := globularLiftOne (P.oneProd PC)
  faces_oneProd PC := ⟨Subtype.ext (P.faces_oneProd PC).1, Subtype.ext (P.faces_oneProd PC).2.1,
    Subtype.ext (P.faces_oneProd PC).2.2⟩
  exists_flip h := by
    obtain ⟨v, h₁, h₂, h₃⟩ := P.exists_flip h
    exact ⟨globularLiftOne v,
      Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃⟩
  twoProd E := globularLiftTwo (P.twoProd E)
  faces_twoProd E := ⟨Subtype.ext (P.faces_twoProd E).1, Subtype.ext (P.faces_twoProd E).2.1,
    Subtype.ext (P.faces_twoProd E).2.2⟩
  threeProd e he := globularLiftThree (P.threeProd e he)
  faces_threeProd e he := ⟨Subtype.ext (P.faces_threeProd e he).1,
    Subtype.ext (P.faces_threeProd e he).2.1, Subtype.ext (P.faces_threeProd e he).2.2⟩
  exists_fourProd e e₁ η η' ζ hζ := by
    obtain ⟨ω, h₁, h₂, h₃⟩ := P.exists_fourProd e e₁ η η' ζ hζ
    exact ⟨globularLiftFour ω, Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃⟩

end StrictCells4.Products

end BraidedDualizability.BrTensModel

end
