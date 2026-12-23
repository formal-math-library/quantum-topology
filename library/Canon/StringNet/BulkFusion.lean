import Canon.StringNet.BulkStrips
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Bulk excitations as excitations on the trivial domain wall

Folding the plane along a line in the bulk of the Levin–Wen model of `C` turns the line into a
boundary, acted on by the strings from its two sides: `C` itself, with `(x, y) ⊙ m = (x ⊗ m) ⊗ y`.
The excitations of the bulk are the excitations of this boundary. They fuse along the line, and
they are braided by pulling the string of one of two excitations around the other, on one side of
the line or on the other (`StringNet.stripLeft`, `StringNet.stripRight`).

## Main definitions

* `StringNet.BulkFusionEquivalence`: a braided monoidal equivalence onto the bulk excitations
  with their fusion.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

attribute [local instance] twoSidedLeftAction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A braided monoidal equivalence, linear over `k`, from the braided category `D` to the
excitations in the bulk of the Levin–Wen model of `C`: excitations on the trivial domain wall
`C`, acted on by `C` from both sides, with fusion along the wall as product and the vacuum as
unit, braided by exchanging two: given states `e`, `e'` with any labels, pull the strings of
each around the other, those of `e` from the left and those of `e'` from the right; the exchange
sends `e` following `e'` to `e'` following `e`. The equivalence carries the braiding of `D` to
this exchange. Kitaev and Kong's Drinfeld centre is no part of the notion: it is the `D` of a
statement. Folding uses pairs `(x, y)` for the simples `x ⊠ y` of `C ⊠ C^opt`. The exchange is the
interchange of bimodule endofunctors, read on joined pairs of states with all labels, which
determine excitations.

See more: egno-tensor-categories p.213; kitaev-kong-models-gapped-boundaries p.16; kitaev-kong-models-gapped-boundaries p.17
Convention: EGNO 8.1.7 for one target, Kitaev–Kong's bulk excitations, folded by pairs `(x, y)` for `x ⊠ y`; their braiding is the interchange on joined states with all labels, `D`'s carrying the first factor to second place; linear, no unitary structure; their unitary fusion widened to multifusion. -/
structure BulkFusionEquivalence [IsMultifusion k C] (D : Type*) [Category D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [BraidedCategory D] where
  /-- The equivalence with fusion along the wall. -/
  fusionEquivalence : BoundaryExcitation.FusionEquivalence (k := k) (C := C × Cᴹᵒᵖ) (M := C) D
  map_braiding (F G : D) {p u q v : C}
    (e : (fusionEquivalence.equiv.functor.obj F).obj p u)
    (e' : (fusionEquivalence.equiv.functor.obj G).obj q v) :
    (fusionEquivalence.equiv.functor.map (β_ F G).hom).app (p ⊗ q) (u ⊗ v)
        ((fusionEquivalence.fusion F G).pairing (p ⊗ q) (p ⊗ v) (u ⊗ v)
          (stripRight (fusionEquivalence.equiv.functor.obj F) v p u e)
          (stripLeft (fusionEquivalence.equiv.functor.obj G) p q v e')) =
      (fusionEquivalence.fusion G F).pairing (p ⊗ q) (u ⊗ q) (u ⊗ v)
        (stripLeft (fusionEquivalence.equiv.functor.obj G) u q v e')
        (stripRight (fusionEquivalence.equiv.functor.obj F) q p u e)

end StringNet
