/-
The simple objects of the category of a quantum group by their highest weights.
-/
import Canon.Tilting.QuantumGroupCategory

/-!
# Highest weights in the category of a quantum group

The simple objects of the category of a quantum group are the classes of the indecomposable
tilting modules whose highest weights lie in the alcove.

* `Tilting.quantumGroupCategory.HasHighestWeight C ζ x S`: the object `S` is isomorphic to the
  class of an indecomposable tilting module of highest weight `x`.
-/

universe v u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- An object of the category of the quantum group **has highest weight `x`** when it is
isomorphic there to the class of an indecomposable tilting module of highest weight `x`.

See more: sawin-roots-of-unity p.25
See more: sawin-roots-of-unity p.18
Convention: weights are in the basis of fundamental weights; the sources use this for x in the alcove, where the class is simple and determines x; for other weights the class may be zero. -/
def quantumGroupCategory.HasHighestWeight (x : I → ℤ) (S : quantumGroupCategory C ζ) : Prop :=
  ∃ Z : quantumGroupCategory C ζ, IsIndecomposableTilting C ζ x Z.as.obj ∧ Nonempty (S ≅ Z)

end Tilting
