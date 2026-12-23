import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Diagram
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringSpace

/-!
# The space of strings of grids

At `(γ, [a], [q], [b], [c])` the nerve of the groupoid of chains of length `c` in the category of
strings of length `b` of grids on `[a] × [q]`.  Fixing the first or the second index gives the
space of strings of the diagram with that index fixed.

## Main definitions

* `GridDiagram.stringSpace`
* `BrTensModel.insertFirst`, `BrTensModel.insertSecond`: indices with one entry inserted.
* `GridDiagram.stringSpaceFirstIso`, `GridDiagram.stringSpaceSecondIso`
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Universe

/-- A multi-index in four directions with the first entry fixed. -/
def insertFirst (a : SimplexCategory) : MultiSimplex 3 ⥤ MultiSimplex 4 where
  obj k := ![a, k 0, k 1, k 2]
  map {k l} f := Fin.cases (𝟙 a) (Fin.cases (f 0) (Fin.cases (f 1)
    (Fin.cases (f 2) fun i ↦ i.elim0)))
  map_id k := funext fun i ↦ by fin_cases i <;> rfl
  map_comp f g := funext fun i ↦ by
    fin_cases i
    · exact (Category.id_comp (𝟙 a)).symm
    all_goals rfl

/-- A multi-index in four directions with the second entry fixed. -/
def insertSecond (q : SimplexCategory) : MultiSimplex 3 ⥤ MultiSimplex 4 where
  obj k := ![k 0, q, k 1, k 2]
  map {k l} f := Fin.cases (f 0) (Fin.cases (𝟙 q) (Fin.cases (f 1)
    (Fin.cases (f 2) fun i ↦ i.elim0)))
  map_id k := funext fun i ↦ by fin_cases i <;> rfl
  map_comp f g := funext fun i ↦ by
    fin_cases i
    · rfl
    · exact (Category.id_comp (𝟙 q)).symm
    all_goals rfl

/-- Indices over finite pointed sets along a functor of multi-indices. -/
abbrev gammaIndex (F : MultiSimplex 3 ⥤ MultiSimplex 4) :
    SegalGamma × (MultiSimplex 3)ᵒᵖ ⥤ SegalGamma × (MultiSimplex 4)ᵒᵖ :=
  (𝟭 SegalGamma).prod F.op

/-- A diagram of spaces in four directions restricted along a functor of multi-indices. -/
abbrev restrictIndices (F : MultiSimplex 3 ⥤ MultiSimplex 4) (X : GammaSpace.{w} 4) :
    GammaSpace.{w} 3 :=
  gammaIndex F ⋙ X

namespace GridDiagram

variable (G : GridDiagram.{w})

/-- The index of the strings of grids and the length of a chain. -/
def stringIndex : SegalGamma × (MultiSimplex 4)ᵒᵖ ⥤
    (SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ×
      SimplexCategoryᵒᵖ where
  obj x := ((x.1, op (x.2.unop 0), op (x.2.unop 1), op (x.2.unop 2)), op (x.2.unop 3))
  map f := ((f.1, (f.2.unop 0).op, (f.2.unop 1).op, (f.2.unop 2).op), (f.2.unop 3).op)

/-- The spaces of strings of grids. -/
def stringSpace : GammaSpace.{w} 4 :=
  stringIndex ⋙ G.prod (𝟭 SimplexCategoryᵒᵖ) ⋙ coreNerve.{w}

theorem kanComplex_stringSpace (j : SegalGamma × (MultiSimplex 4)ᵒᵖ) :
    SSet.KanComplex (G.stringSpace.obj j) :=
  kanComplex_coreNerve _

/-- With the first index fixed the strings of grids are the strings of the fixed diagram. -/
def stringSpaceFirstIso (a : SimplexCategory) :
    (G.atFirst a).stringSpace ≅ restrictIndices (insertFirst a) G.stringSpace :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun {_ _} _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

/-- With the second index fixed the strings of grids are the strings of the fixed diagram. -/
def stringSpaceSecondIso (q : SimplexCategory) :
    (G.atSecond q).stringSpace ≅ restrictIndices (insertSecond q) G.stringSpace :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun {_ _} _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

end GridDiagram

end BraidedDualizability.BrTensModel
