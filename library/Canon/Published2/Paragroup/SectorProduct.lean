import Canon.Lemmas.Links2.Paragroup.SectorProduct
import Canon.Published2.Sector.Monoidal

/-!
# The amplified endomorphisms of products of connections

The connections from a graph to itself are multiplied by putting the cells of one above those of the
other.  Their amplified endomorphisms are multiplied by composition, and the two products agree.

## Main definitions

* `Published2.Paragroup.BiunitaryConnection.productIso`: the amplified endomorphism of a product.
* `Published2.Paragroup.BiunitaryConnection.unitIso`: the one of the identity connection.
-/

open CategoryTheory MonoidalCategory

namespace Published2.Paragroup.BiunitaryConnection

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {K : WeightedGraph V}

/-- The amplified endomorphism of a product of connections is isomorphic to the product of those of
the factors. The matrices of the latter are indexed by the pairs of a vertical edge of `α` and a
vertical edge of `β`. They vanish outside the pairs that form a vertical edge of the product, the
second edge starting where the first one ends, and the isomorphism keeps the rows and columns of
these pairs.

See more: standard textbooks -/
noncomputable def productIso (α β : BiunitaryConnection K K) :
    α.amplifiedEnd ⊗ β.amplifiedEnd ≅ (α.product β).amplifiedEnd where
  hom := ⟨(α.amplifiedEnd.comp β.amplifiedEnd 1).submatrix
    (fun r => (upperIndex α β r, lowerIndex α β r)) id, (isSelection_product α β).select_mem⟩
  inv := ⟨(α.amplifiedEnd.comp β.amplifiedEnd 1).submatrix id
    fun r => (upperIndex α β r, lowerIndex α β r), (isSelection_product α β).unselect_mem⟩
  hom_inv_id := Subtype.ext (isSelection_product α β).unselect_mul_select
  inv_hom_id := Subtype.ext (isSelection_product α β).select_mul_unselect

variable (K) in
/-- The amplified endomorphism of the identity connection is isomorphic to the unit. The
intertwiners are the column and the row of the projections onto the strings that start at one
vertex, for all vertices of `V₀`.

See more: standard textbooks -/
noncomputable def unitIso : 𝟙_ (AmplifiedEnd ℂ (K.strings K.even).Alg) ≅ (one K).amplifiedEnd where
  hom := ⟨Matrix.of fun s _ => (K.strings K.even).ofLevel 0 ((K.strings K.even).startProj 0 s.1),
    (isCornerMatrix_one K).column_mem⟩
  inv := ⟨Matrix.of fun _ s => (K.strings K.even).ofLevel 0 ((K.strings K.even).startProj 0 s.1),
    (isCornerMatrix_one K).row_mem⟩
  hom_inv_id := Subtype.ext (isCornerMatrix_one K).row_mul_column
  inv_hom_id := Subtype.ext (isCornerMatrix_one K).column_mul_row

end Published2.Paragroup.BiunitaryConnection
