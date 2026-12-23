/-
Reversing all strands of a chord diagram.
-/
import Canon.Lemmas.StrandChord.GlueLinear

/-!
# The reversal of all strands

## Main definition

* `Published3.StrandChord.reverseAll R ι`: the anti-automorphism of the completed algebra of chord
  diagrams on the strands `ι` that turns all strands upside down.
-/

noncomputable section

namespace Published3.StrandChord

open _root_.StrandChord

/-- The **reversal of all strands**: the composite of the operations `S_ℓ` of all the strands `ℓ`,
on the completed algebra of chord diagrams on the strands `ι`.  The operation `S_ℓ` reverses the
direction of the strand `ℓ` and multiplies a diagram by `-1` for every end point of a chord on `ℓ`.
All of them together turn the diagram upside down; no sign is left, as every chord has two end
points.  A product of two diagrams goes to the product in the other order.

See more: le-murakami-universal-vk-arxiv p.3
See more: le-murakami-universal-vk-arxiv p.9
Convention: the operations `S_ℓ` of all strands are applied one after the other, in any order; the reversed strands are read as oriented like the old ones, so the values lie in the same algebra; formal sums are reversed term by term. -/
def reverseAll (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι] :
    CompletedChordAlgebra R ι →ₗ[R] CompletedChordAlgebra R ι :=
  CompletedChordAlgebra.glue R (fun s => (s, 0)) fun _ => true

end Published3.StrandChord

end
