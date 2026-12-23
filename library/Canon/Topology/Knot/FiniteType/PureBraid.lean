/-
Combed diagrams of horizontal chords.
-/
import Canon.ChordDiagram.HorizontalChordAlgebra
import Mathlib.Data.Complex.Basic

/-!
# Combed diagrams

`HorizontalChordAlgebra.combedDiagram` sends a family of words, one word in `k` letters for each
strand `k`, to the product of horizontal chord diagrams in which every chord of the factor of
strand `k` has its right end on that strand.
-/

noncomputable section

namespace HorizontalChordAlgebra

open ChordDiagram in
/-- The combed diagram `D_{m-1} ⋯ D_1 D_0` of a family of words `w`: the factor `D_k` is the
horizontal chord diagram whose chords join the strand `i < k` to the strand `k`, one for each
letter `i` of the word `w k` in the order of the word, so that every chord of `D_k` has its right
end on strand `k`; the factors are multiplied with the larger `k` first, the first factor of a
product being on top. The combed diagrams on `m` strands are the values of `combedDiagram m`.

See more: cdm-vassiliev-book p.363
Convention: strands are numbered from `0`, so strand `k` is the source's strand `k + 1`; `D_0 = 1`, since no chord has its right end on strand `0`; the coefficients are complex. -/
def combedDiagram (m : ℕ) (w : ∀ k : Fin m, FreeMonoid (Fin k)) :
    ChordDiagram.HorizontalChordAlgebra ℂ m :=
  ((List.finRange m).reverse.map fun k =>
    ChordDiagram.HorizontalChordAlgebra.diagram ℂ ((w k).toList.map fun i =>
      Chord.mk (Fin.castLE k.2.le i) k (Fin.ne_of_lt (Fin.lt_def.mpr i.2)))).prod

end HorizontalChordAlgebra
