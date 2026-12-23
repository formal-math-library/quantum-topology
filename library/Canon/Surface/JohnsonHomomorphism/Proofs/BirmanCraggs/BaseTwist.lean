/-
The first twist of the chain.
-/
import Canon.Lemmas.StableMappingClass.Twists.Chain

/-!
# The first twist of the chain

In the stabiliser of the surface word the twist about the first curve `a 0` of the model.

## Main definition

* `StableMappingClass.BirmanCraggs.baseTwist g`
-/

noncomputable section

namespace StableMappingClass.BirmanCraggs

/-- The twist about `a 0`. -/
def baseTwist (g : ℕ) [NeZero g] : MulAut (Torelli.HandleFree g) := (Twists.chainTwist g 0).1

end StableMappingClass.BirmanCraggs
