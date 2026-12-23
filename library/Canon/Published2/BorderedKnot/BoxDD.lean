import Canon.Published2.BorderedKnot.TypeDD
import Canon.Published2.DDBimodule

/-!
# Box tensor products with type `DD` bimodules

The box tensor product of a type `DA` bimodule and a type `DD` bimodule is a type `DD` bimodule. In
this way a braid acts on the canonical type `DD` bimodule.

## Main definitions

* `Published2.BorderedKnot.boxDD`: the box tensor product.
-/

namespace Published2.BorderedKnot

open _root_.BorderedKnot

open Classical in
/-- The box tensor product of a type `DA` bimodule `X` and a type `DD` bimodule `Y` over a common
algebra: the generators are the pairs of generators with the same state there, and the matrix of
`δ¹` is `Published2.DDBimodule.boxMatrix`.

See more: ozsvath-szabo-kauffman-states-bordered p.19
Convention: used where `X` is `Y`-compatible; an infinite sum in `δ¹` has the value 0. -/
noncomputable def boxDD {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
    (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂) (Y : DDOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    DDOperations m₃ k₃ S₃ m₁ k₁ S₁ where
  Gen := {p : X.Gen × Y.Gen // X.right p.1 = Y.left p.2}
  fintype := Subtype.fintype _
  left p := X.left p.1.1
  right p := Y.right p.1.2
  coefficient := DDBimodule.boxMatrix X Y.left Y.right Y.coefficient

end Published2.BorderedKnot
