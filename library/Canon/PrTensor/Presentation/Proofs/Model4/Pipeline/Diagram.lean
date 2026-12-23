import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.DiagramSegal

/-!
# Diagrams of categories of strings of grids

The homotopical part of the model of `BrTens` sees the algebra through a strict diagram of
categories over finite pointed sets and three simplex categories: at `(γ, [a], [q], [b])` the
category of strings of length `b` of grids on `[a] × [q]`.  Fixing one of the two directions of
the grids gives a diagram of categories of strings in the sense of the model of the Morita
3-category, and all that is asked of the diagram is asked of these.

## Main definitions

* `BraidedDualizability.BrTensModel.GridDiagram`
* `GridDiagram.atFirst`, `GridDiagram.atSecond`: the diagrams with one direction of grids fixed.
* `GridDiagram.IsSegalGrid`: the hypotheses of the homotopical pipeline.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

/-- A diagram of categories over finite pointed sets and three copies of the simplex category,
contravariant in the latter. -/
abbrev GridDiagram : Type (w + 1) :=
  Canon.SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Cat.{w, w}

namespace GridDiagram

variable (G : GridDiagram.{w})

/-- The category of strings of length `b` of grids on `[a] × [q]` over `m` points. -/
abbrev cat (m a q b : ℕ) : Cat.{w, w} :=
  G.obj (Canon.SegalGamma.mk m, op ⦋a⦌, op ⦋q⦌, op ⦋b⦌)

/-- The index of grids with the second index fixed. -/
def secondIndex (q : SimplexCategory) :
    Canon.SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤
      Canon.SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ :=
  (𝟭 Canon.SegalGamma).prod ((𝟭 SimplexCategoryᵒᵖ).prod (Prod.sectR (op q) SimplexCategoryᵒᵖ))

/-- The index of grids with the first index fixed. -/
def firstIndex (a : SimplexCategory) :
    Canon.SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤
      Canon.SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ :=
  (𝟭 Canon.SegalGamma).prod (Prod.sectR (op a) (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ))

/-- The diagram of strings of grids with the second index fixed. -/
def atSecond (q : SimplexCategory) : Universe.TensorMoritaDiagram.{w} :=
  secondIndex q ⋙ G

/-- The diagram of strings of grids with the first index fixed. -/
def atFirst (a : SimplexCategory) : Universe.TensorMoritaDiagram.{w} :=
  firstIndex a ⋙ G

/-- The hypotheses on a diagram of strings of grids: with either direction of the grids fixed it
is a Segal diagram of strings. -/
structure IsSegalGrid : Prop where
  /-- With the second index fixed, the columns are categories of strings. -/
  isStringDiagram_atSecond : ∀ q, (G.atSecond q).IsStringDiagram
  /-- With the second index fixed, grids glue in the first direction and on points. -/
  isSegalDiagram_atSecond : ∀ q, (G.atSecond q).IsSegalDiagram
  /-- With the first index fixed, the columns are categories of strings. -/
  isStringDiagram_atFirst : ∀ a, (G.atFirst a).IsStringDiagram
  /-- With the first index fixed, grids glue in the second direction and on points. -/
  isSegalDiagram_atFirst : ∀ a, (G.atFirst a).IsSegalDiagram

end GridDiagram

end BraidedDualizability.BrTensModel
