import Canon.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.Jacobi.SplitSum
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The coproduct of coloured open Jacobi diagrams

The coproduct of a diagram without skeleton whose legs carry colours distributes its connected
components over two copies of the space of such diagrams, in every possible way.

## Main definitions

* `Published3.JacobiDiagram.colouredCoproduct k p`: the coproduct on the diagrams with `p` colours.
-/

noncomputable section

namespace Published3

namespace JacobiDiagram

open _root_.Jacobi TensorProduct

/-- The coproduct `δ` on the space `B(p)` of open Jacobi diagrams whose legs have one of `p`
colours, with values in the tensor square of `B(p)`. On the class of a diagram `D` it is the sum
over all sets `J` of connected components of `D` of the tensors `[D_J] ⊗ [D_J']`: the left factor
is the diagram formed by the components in `J`, the right factor the diagram formed by those not
in `J`, and every leg keeps its colour. A set `J` enters as a function from the vertices and legs
of `D` to `{0, 1}` that takes the same value at the two ends of every edge, with `J` the set of
the components of value `0`.

For the disjoint union as product the coproduct is a homomorphism of algebras.

See more: cdm-vassiliev-book p.145
See more: cdm-vassiliev-book p.195
Convention: the formula is that of p.145, stated there for one colour, on the coloured diagrams of p.195; the colours of the legs play no part in it. -/
def colouredCoproduct (k : Type*) [CommRing k] (p : ℕ) :
    TangleSpace k (colourKinds p) →ₗ[k]
      TangleSpace k (colourKinds p) ⊗[k] TangleSpace k (colourKinds p) :=
  TangleSpace.lift
    (fun D => ∑ c : D.V ⊕ D.L → Fin 2, if h : D.IsNodeColoring c then
      TangleSpace.of k (colourKinds p) (D.part c h 0) ⊗ₜ[k]
        TangleSpace.of k (colourKinds p) (D.part c h 1) else 0)
    (fun _ _ h => TangleDiagram.splitSum_iso (TensorProduct.mk k
      (TangleSpace k (colourKinds p)) (TangleSpace k (colourKinds p))) h)
    (fun D v i j hij => TangleDiagram.splitSum_swapSlots (TensorProduct.mk k
      (TangleSpace k (colourKinds p)) (TangleSpace k (colourKinds p))) D v i j hij)
    (fun D v w hD hvw => TangleDiagram.splitSum_ihx (TensorProduct.mk k
      (TangleSpace k (colourKinds p)) (TangleSpace k (colourKinds p))) D v w hD hvw)
    (fun _ _ _ _ _ _ _ hs _ => by simp [colourKinds] at hs)
    (fun _ _ _ hs _ => by simp [colourKinds] at hs)

end JacobiDiagram

end Published3

end
