/-
The complementary checkerboard colouring of a link diagram.
-/
import Canon.Diagram.CheckerboardColouring

/-!
# The complementary checkerboard colouring

A checkerboard colouring of a link diagram makes the diagram into two graphs with the crossings as
edges, one with the black regions and one with the white regions as vertices.  Exchanging the two
colours passes from the one graph to the other, which is its dual.

## Main definitions

* `Published3.LinkDiagram.complementaryColouring`: the colouring with black and white exchanged.
-/

namespace Published3.LinkDiagram

open Diagram

/-- The **complementary colouring** of a checkerboard colouring `χ` of the link diagram `D`: the
black regions become white and the white regions become black.  The Tait graph of the complementary
colouring has the white regions of `χ` as vertices; it is the planar dual of the Tait graph
of `χ`.

See more: dasbach-lin-volume-ish-theorem p.3 -/
def complementaryColouring {D : PD} (χ : {χ : D.Dart → Bool // D.IsCheckerboardColouring χ}) :
    {χ : D.Dart → Bool // D.IsCheckerboardColouring χ} :=
  ⟨fun d => !χ.1 d, fun d => congrArg (!·) (χ.2.1 d), fun d => congrArg (!·) (χ.2.2 d)⟩

end Published3.LinkDiagram
