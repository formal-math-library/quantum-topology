/-
The strands and vertices of A2 webs.
-/
import Canon.Skein.Spider.PlanarWeb

/-!
# The signature of A2 webs

An A2 web has oriented strands and trivalent vertices, each a source or a sink.

## Main definitions

* `Skein.A2.signature`: the signs and the two vertices.
-/

namespace Skein.A2

/-- The local models of A2 webs: the colours are the signs, `1` for a strand going up, and the
vertex of sign `e` has three legs of sign `e`, so `1` is the source and `-1` the sink.

See more: kuperberg-spiders p.12
Convention: a sign is that of the strand read upwards, and the legs of a vertex are read with all of them leaving it upwards. -/
abbrev signature : PlanarWebSignature where
  Colour := ℤˣ
  Vertex := ℤˣ
  dual e := -e
  dual_dual e := neg_neg e
  legs e := [e, e, e]
  turn e := e
  legs_turn _ := rfl
  turn_orbit _ := .inl rfl

end Skein.A2
