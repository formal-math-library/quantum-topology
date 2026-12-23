/-
The surfaces of braid words as standard surfaces.
-/
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.MeridianSystem
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurfaceHandles
import Canon.Trisection.Proofs.Standard.Model

/-!
# The surface of a braid word as a standard surface

The surface of surgery on a closed braid, a sphere with a handle at each letter, is a standard
surface of the genus of the number of letters, and every genus is that of a word on two strands.

## Main definitions and results

* `HandleCalculus.Standard.HandleModel.ofWord`: the standard surface of a word.
* `HandleCalculus.Standard.exists_word_length`: every number of letters occurs.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Standard

open Canon Canon.SurgeryDiagram

/-- The standard surface of a word: the surface of surgery on its closure. -/
def HandleModel.ofWord {n : ℕ} (w : BraidWord (n + 1)) : HandleModel (codeWord w).length where
  f := surfaceFunction w
  sphere := handledSphere w
  bounded_zeroSet := isBounded_surfaceFun_zeroSet w
  bounded_lowSide := isBounded_lowSide w
  sign t P hP := ⟨handleScale, handleScale_pos,
    surfaceFun_handlePoint w t (abs_le_of_mem_handleBox hP)⟩

/-- Every number is the number of letters of a word on two strands. -/
theorem exists_word_length (G : ℕ) : ∃ w : BraidWord (1 + 1), (codeWord w).length = G :=
  ⟨List.replicate G (0, true), by rw [length_codeWord, List.length_replicate]⟩

end HandleCalculus.Standard

end
