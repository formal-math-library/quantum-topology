import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridStrings
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringInvertible

/-!
# The diagram of strings of grids over a point

With the second index fixed, every edge of the strings of grids over a point of the first index is
invertible and their categories are groupoids. More generally a string of length one is
invertible exactly when every functor of its edge is an equivalence.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.isInvertibleString_iff`: invertible strings of
  grids.
* `BraidedDualizability.BrTensModel.GridCondition.isInvertibleString_point`,
  `GridCondition.isGroupoid_point`: the two point fields of a diagram of strings.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] (C : GridCondition k)

namespace GridCondition

/-- The restrictions of a column of strings only restrict the vertices. -/
theorem restrictFunctor_column (q : SimplexCategory) (γ : SegalGamma) (a : SimplexCategoryᵒᵖ)
    {b b' : SimplexCategory} (g : b' ⟶ b) :
    Universe.restrictFunctor ((C.stringDiagram.atSecond q).column γ a) g =
      restrictVertices (C := C) g.toOrderHom :=
  C.map_lengths γ a (op q) g

/-- A string of length one is invertible exactly when all functors of its edge are
equivalences. -/
theorem isInvertibleString_iff (q : SimplexCategory) (γ : SegalGamma) (a : SimplexCategoryᵒᵖ)
    (f : C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.len + 1)) (Fin 2)) :
    Universe.IsInvertibleString ((C.stringDiagram.atSecond q).column γ a) f ↔
      ∀ S v w g i j h,
        ((((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).row v w g).app i j h).IsEquivalence := by
  unfold Universe.IsInvertibleString
  simp only [restrictFunctor_column]
  refine ⟨?_, fun hf ↦ ⟨exists_right_inverse (C := C) f hf, exists_left_inverse (C := C) f hf⟩⟩
  rintro ⟨⟨s, z, ⟨hs⟩, ⟨hz⟩⟩, t, w, ⟨ht⟩, ⟨hw⟩⟩
  intro S v v' g i j h
  exact isEquivalence_of_inverses (C := C) f hs hz ht hw S v v' g i j h

/-- Over a point of the first index every edge is invertible. -/
theorem isInvertibleString_point (q : SimplexCategory) (γ : SegalGamma)
    (f : ((C.stringDiagram.atSecond q).column γ (op ⦋0⦌)).obj (op ⦋1⦌)) :
    Universe.IsInvertibleString ((C.stringDiagram.atSecond q).column γ (op ⦋0⦌)) f :=
  (C.isInvertibleString_iff q γ (op ⦋0⦌) f).2
    (GridHom.isEquivalence_box (P := Fin 1) _)

/-- Over a point of the first index every morphism of strings is invertible. -/
theorem isGroupoid_point (q : SimplexCategory) (γ : SegalGamma) (b : SimplexCategoryᵒᵖ) :
    IsGroupoid (((C.stringDiagram.atSecond q).column γ (op ⦋0⦌)).obj b) :=
  isGroupoid_stringCat_point (C := C) (P := Fin 1) (R := Fin (b.unop.len + 1))

end GridCondition

end BraidedDualizability.BrTensModel

end
