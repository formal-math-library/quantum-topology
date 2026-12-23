import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridStrings
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.DiagramSegal
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringPointIso

/-!
# The restrictions of the diagram of strings of grids with one index fixed

With either index of the grids fixed, the restrictions of the diagram of strings of grids are
restrictions of strings: in the free index of the grids along a monotone map, and, with the second
index fixed, in the lengths to some of the vertices.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.restrA_atSecond`, `restrB_atSecond`,
  `restrA_atFirst`, `restrA_atSecond_obj`.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel Universe

universe u

variable {k : Type u} [Field k]

namespace GridCondition

variable (C : GridCondition k)

section

variable (q : SimplexCategory)

/-- With the second index fixed, restriction in the first index. -/
theorem restrA_atSecond (m : ℕ) {a a' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (b : ℕ) :
    (C.stringDiagram.atSecond q).restrA m f b =
      restrictStrings (C := C) (P := Fin (a + 1)) (Q := Fin (q.len + 1)) (R := Fin (b + 1))
        (ColourMap.id m) f.toOrderHom OrderHom.id OrderHom.id :=
  congrArg (fun φ ↦ restrictStrings (C := C) (P := Fin (a + 1)) (Q := Fin (q.len + 1))
    (R := Fin (b + 1)) φ f.toOrderHom OrderHom.id OrderHom.id) (colourMap_id (SegalGamma.mk m))

/-- With the second index fixed, restriction in the lengths. -/
theorem restrB_atSecond (m a : ℕ) {b b' : ℕ} (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    (C.stringDiagram.atSecond q).restrB m a g =
      restrictVertices (C := C) (m := m) (P := Fin (a + 1)) (Q := Fin (q.len + 1))
        g.toOrderHom :=
  C.map_lengths (SegalGamma.mk m) (op ⦋a⦌) (op q) g

end

section

variable (p : SimplexCategory)

/-- With the first index fixed, restriction in the second index. -/
theorem restrA_atFirst (m : ℕ) {a a' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (b : ℕ) :
    (C.stringDiagram.atFirst p).restrA m f b =
      restrictStrings (C := C) (P := Fin (p.len + 1)) (Q := Fin (a + 1)) (R := Fin (b + 1))
        (ColourMap.id m) OrderHom.id f.toOrderHom OrderHom.id :=
  congrArg (fun φ ↦ restrictStrings (C := C) (P := Fin (p.len + 1)) (Q := Fin (a + 1))
    (R := Fin (b + 1)) φ OrderHom.id f.toOrderHom OrderHom.id) (colourMap_id (SegalGamma.mk m))

end

section

variable {C} {q : SimplexCategory} {m a a' b : ℕ}

/-- The restriction of a string in the first index, the second one fixed. -/
theorem restrA_atSecond_obj (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (x : (C.stringDiagram.atSecond q).cat m a b) :
    ((C.stringDiagram.atSecond q).restrA m f b).obj x =
      (restrictStrings (C := C) (Q := Fin (q.len + 1)) (R := Fin (b + 1)) (ColourMap.id m)
        f.toOrderHom OrderHom.id OrderHom.id).obj x :=
  Functor.congr_obj (C.restrA_atSecond q m f b) x

end

end GridCondition

end BraidedDualizability.BrTensModel

end
