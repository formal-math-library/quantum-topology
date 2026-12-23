/-
The braiding of the category of coloured ribbon graphs.
-/
import Canon.Lemmas.Links3.Tangle.BundleCrossing
import Canon.Published3.Tangle.RibbonGraphCat
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding of the category of coloured ribbon graphs

The category of coloured ribbon graphs is braided: the strands of one row pass over the strands of
another row.

## Main definitions

* `RibbonGraphCat.braiding X Y`: the braiding of the rows `X` and `Y`.
* `RibbonGraphCat.braidedCategory`: the category of coloured ribbon graphs as a braided category.
-/

universe u v

namespace Published3.RibbonGraphCat

open CategoryTheory MonoidalCategory

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The braiding `X ⊗ Y ≅ Y ⊗ X` of two rows of ends in the category of coloured ribbon graphs: the
positive crossing of two bundles of parallel strands, in which the strands of `X` pass over the
strands of `Y`.  Its inverse is the negative crossing, in which the strands of `Y`, now the first
bundle, pass under those of `X`.

See more: habiro-bottom-tangles p.16
See more: bbc-spin-modular-categories p.12 -/
def braiding (X Y : RibbonGraphCat bot top) : X ⊗ Y ≅ Y ⊗ X where
  hom := homMk (SlicedTangle.bundleCrossing true X.ends Y.ends)
  inv := homMk (SlicedTangle.bundleCrossing false Y.ends X.ends)
  hom_inv_id := homMk_eq (wordEquivalent_crossingWord_inverse _ X.ends Y.ends).2.2
  inv_hom_id := homMk_eq (wordEquivalent_crossingWord_inverse _ Y.ends X.ends).2.2

/-- The category of coloured ribbon graphs as a braided monoidal category, with the positive
crossings of bundles of strands for its braiding. -/
instance braidedCategory : BraidedCategory (RibbonGraphCat bot top) where
  braiding := braiding
  braiding_naturality_right X _ _ f := by
    obtain ⟨T, rfl⟩ := homMk_surjective f
    exact homMk_eq (wordEquivalent_crossingWord_right _ X.ends T.2).2.2
  braiding_naturality_left f Z := by
    obtain ⟨T, rfl⟩ := homMk_surjective f
    exact homMk_eq (wordEquivalent_crossingWord_left _ Z.ends T.2).2.2
  hexagon_forward X Y Z :=
    homMk_eq (wordEquivalent_crossingWord_hexagon _ X.ends Y.ends Z.ends).2.2
  hexagon_reverse X Y Z :=
    homMk_eq_of_word ((List.append_nil _).trans (crossingWord_append _ X.ends Y.ends Z.ends))

end Published3.RibbonGraphCat
