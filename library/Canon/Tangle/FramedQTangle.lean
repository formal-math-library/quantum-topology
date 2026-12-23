import Canon.Tangle.EndWord
import Canon.Tangle.Framed
import Canon.Topology.Knot.Kontsevich.Word

/-!
# Framed q-tangles

A framed q-tangle is a framed tangle together with a parenthesisation of the sequence of signs on
its top boundary line and one of the sequence on its bottom boundary line: two non-associative
words in the symbols `+` and `-` that give these sequences when their parentheses are erased.

## Main definitions

* `FramedParenthesizedTangleB a c`: the framed q-tangles with `a` interval components and `c`
  closed components.
-/

/-- A framed q-tangle with `a` interval components and `c` closed components: a framed tangle
`L` in a box together with two non-associative words `w_t(L)` and `w_b(L)` in the symbols `+` and
`-`, such that erasing the parentheses of `w_t(L)` gives the sequence of signs of `L` at its end
points on the top boundary line, read from left to right, and erasing the parentheses of `w_b(L)`
gives the sequence of signs at its end points on the bottom boundary line. An end point has the
sign `+` where the tangle is directed downwards and `-` where it is directed upwards.

See more: le-murakami-universal-vk p.6
Convention: of the two notions of the page this is the framed q-tangle; the symbol `+` is `true` and `-` is `false`, as in `TangleB.topWord`; a non-associative word is an element of the free magma on the two symbols or the empty word, and erasing its parentheses is `NonAssocWord.toFreeMonoid`. -/
structure FramedParenthesizedTangleB (a c : ℕ) extends FramedTangleB a c where
  /-- The non-associative word `w_t` on the top boundary line. -/
  topParen : NonAssocWord Bool
  /-- The non-associative word `w_b` on the bottom boundary line. -/
  botParen : NonAssocWord Bool
  /-- Erasing the parentheses of `w_t` gives the signs on the top boundary line. -/
  toList_topParen : FreeMonoid.toList (NonAssocWord.toFreeMonoid topParen) = toTangleB.topWord
  /-- Erasing the parentheses of `w_b` gives the signs on the bottom boundary line. -/
  toList_botParen : FreeMonoid.toList (NonAssocWord.toFreeMonoid botParen) = toTangleB.botWord
