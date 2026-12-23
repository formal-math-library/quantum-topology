import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridCondition
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Diagram

/-!
# The diagram of categories of strings of grids

For a condition on grids that restriction preserves, the strings of grids satisfying it form a
strict diagram of categories over finite pointed sets and three simplex categories: the two
directions of the grids and the length of the strings, with pointed maps acting by preimages.

## Main definitions

* `BraidedDualizability.BrTensModel.colourMap`: preimages of subsets along pointed maps.
* `BraidedDualizability.BrTensModel.GridCondition.stringDiagram`: the diagram.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

/-- Colour maps with the same images are equal. -/
theorem colourMap_ext {m m' : ℕ} {φ ψ : ColourMap m m'} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

/-- The preimage of subsets along a map of finite pointed sets. -/
def colourMap {γ γ' : SegalGamma} (f : γ ⟶ γ') : ColourMap γ'.card γ.card where
  toFun S i := (f.toFun i).elim false S
  map_sum {T U W} h i := by
    cases e : f.toFun i with
    | none => simp [e]
    | some j => simpa [e] using h j
  map_empty {S} h i := by
    cases e : f.toFun i with
    | none => simp [e]
    | some j => simpa [e] using h j

/-- The colour map of a composite is the composite in the opposite order. -/
theorem colourMap_comp {γ γ' γ'' : SegalGamma} (f : γ ⟶ γ') (g : γ' ⟶ γ'') :
    colourMap (f ≫ g) = (colourMap g).comp (colourMap f) := by
  refine colourMap_ext (funext fun S ↦ funext fun i ↦ ?_)
  change ((f.toFun i).bind g.toFun).elim false S =
    (f.toFun i).elim false fun j ↦ (g.toFun j).elim false S
  cases f.toFun i <;> rfl

/-- The colour map of an identity is the identity. -/
theorem colourMap_id (γ : SegalGamma) : colourMap (𝟙 γ) = ColourMap.id γ.card :=
  colourMap_ext rfl

namespace GridCondition

variable (C : GridCondition k)

/-- The diagram of categories of strings of grids satisfying a condition. -/
def stringDiagram : GridDiagram.{u + 1} where
  obj X := Cat.of (C.StringCat X.1.card (Fin (X.2.1.unop.len + 1)) (Fin (X.2.2.1.unop.len + 1))
    (Fin (X.2.2.2.unop.len + 1)))
  map u := (restrictStrings (C := C) (colourMap u.1) u.2.1.unop.toOrderHom
    u.2.2.1.unop.toOrderHom u.2.2.2.unop.toOrderHom).toCatHom
  map_id X := by
    refine Cat.Hom.ext ?_
    refine Eq.trans ?_ restrictStrings_id
    exact congrArg (fun φ ↦ restrictStrings (C := C) φ OrderHom.id OrderHom.id OrderHom.id)
      (colourMap_id X.1)
  map_comp u v := by
    refine Cat.Hom.ext ?_
    refine Eq.trans ?_ (restrictStrings_comp (colourMap u.1) u.2.1.unop.toOrderHom
      u.2.2.1.unop.toOrderHom u.2.2.2.unop.toOrderHom (colourMap v.1) v.2.1.unop.toOrderHom
      v.2.2.1.unop.toOrderHom v.2.2.2.unop.toOrderHom)
    exact congrArg (fun φ ↦ restrictStrings (C := C) φ
      (u.2.1.unop.toOrderHom.comp v.2.1.unop.toOrderHom)
      (u.2.2.1.unop.toOrderHom.comp v.2.2.1.unop.toOrderHom)
      (u.2.2.2.unop.toOrderHom.comp v.2.2.2.unop.toOrderHom)) (colourMap_comp u.1 v.1)

/-- A restriction of the diagram only in the length of strings restricts the vertices. -/
theorem map_lengths (γ : SegalGamma) (a q : SimplexCategoryᵒᵖ) {b b' : SimplexCategory}
    (g : b' ⟶ b) :
    (C.stringDiagram.map (X := (γ, a, q, op b)) (Y := (γ, a, q, op b'))
      (𝟙 γ, 𝟙 a, 𝟙 q, g.op)).toFunctor = restrictVertices (C := C) g.toOrderHom :=
  (congrArg (fun φ ↦ restrictStrings (C := C) (P := Fin (a.unop.len + 1))
    (Q := Fin (q.unop.len + 1)) φ OrderHom.id OrderHom.id g.toOrderHom) (colourMap_id γ)).trans
      (restrictStrings_id_eq g.toOrderHom)

end GridCondition

end BraidedDualizability.BrTensModel

end
