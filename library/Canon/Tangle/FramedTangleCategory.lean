/-
The category of framed tangles as one object: the category, its tensor product, its braiding,
its generating object with the dual of it, and its twist.

Main declaration: `TangleB.framedTangleCategory`.
-/
import Canon.Tangle.FramedRibbon
import Mathlib.CategoryTheory.Category.Cat

open CategoryTheory MonoidalCategory

namespace TangleB

/-- The category of framed tangles with its structure, as one object: a category, a monoidal
structure on it, a braiding, two objects with an exact pairing between them, and an automorphism
of the identity functor.

The category is `TangleB.FT`: its objects are the sign words, a morphism from `v` to `w` is a
class of framed oriented tangles from `v` to `w` up to isotopy, the identities are the classes of
vertical strands and a composite has the second tangle on top of the first. The tensor product
of two words is their concatenation, the unit is the empty word, and the tensor product of two
morphisms has the first tangle on the left of the second. The braiding is
`TangleB.FT.braidedCategory`: the strands of the first word pass over those of the second. The
two objects are the generating object, the one-letter word of a strand directed upwards, and its
dual, the one-letter word of a strand directed downwards; the pairing has the class of a cup as
its coevaluation and the class of a cap as its evaluation. The automorphism of the identity
functor is the twist `TangleB.FT.twist` that the source gives the category, the straight ribbon
with one full turn.

See more: egno-tensor-categories p.233
Convention: `false` is a strand directed upwards, the source's `+` (Le–Murakami's `-`); ends lie on the lines `y = 0` of the bottom and top of a box, with framing `(0, -1, 0)`: a quarter turn from the source's `(1, 0, 0)` at every end, giving an isomorphic category; isotopies may slide the ends on these lines.
-/
noncomputable def framedTangleCategory :
    Σ (C : Cat.{0, 0}) (_ : MonoidalCategory C) (_ : BraidedCategory C) (X Y : C)
      (_ : ExactPairing X Y), 𝟭 C ≅ 𝟭 C :=
  ⟨FT, FT.monoidalCategory, FT.braidedCategory, FT.of [false], FT.of [true],
    FT.strandPairing false, FT.twist⟩

end TangleB
