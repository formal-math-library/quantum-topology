/-
The strand and the vertex of G2 webs.
-/
import Canon.Skein.Spider.PlanarWeb

/-!
# The signatures of G2 webs

A G2 web has unoriented single and double strands, trivalent vertices on three single strands and
trivalent vertices on two single strands and one double strand.  In a web whose ends are single
strands every double strand is internal and can be expanded into single ones, so webs of single
strands and their vertex suffice there.

## Main definitions

* `Skein.G2.signature`: the two strands and the two vertices.
* `Skein.G2.singleSignature`: the single strand and its vertex; `Skein.G2.strands k`: the word of
  `k` strands.
-/

namespace Skein.G2

/-- The two kinds of strands. -/
abbrev Strand : Type := Bool

namespace Strand

/-- A single strand, of label `1`. -/
@[match_pattern] abbrev single : Strand := false

/-- A double strand, of label `2`. -/
@[match_pattern] abbrev double : Strand := true

end Strand

open Strand

/-- The local models of G2 webs: unoriented single and double strands, a vertex `none` on three
single strands without distinguished leg, and a vertex on two single strands and one double strand
in its three positions, the position `some i` having the legs `[1, 1, 2]` turned `i` times.

See more: kuperberg-spiders p.14
Convention: `single` is the strand type `1`, `double` the type `2`; strands are unoriented, so each colour is its own dual, and the legs of a vertex are read with all of them upwards. -/
abbrev signature : PlanarWebSignature where
  Colour := Strand
  Vertex := Option (Fin 3)
  dual c := c
  dual_dual _ := rfl
  legs v := v.elim [single, single, single] fun i => [single, single, double].rotate i
  turn v := v.map fun i => i + 1
  legs_turn v := by
    rcases v with _ | i
    · rfl
    · fin_cases i <;> rfl
  turn_orbit v := by
    rcases v with _ | i
    · exact .inl rfl
    · refine .inr ⟨List.cons_ne_nil _ _ ∘ List.rotate_eq_nil_iff.1, ?_⟩
      rw [Option.elim_some, List.length_rotate]
      refine minimalPeriod_eq_of_iterate (by decide) (by fin_cases i <;> rfl) ?_
      decide +revert

/-- The local models of G2 webs all of whose strands are single: one unoriented strand and one
trivalent vertex without distinguished leg, the part of `Skein.G2.signature` in which a web
with single ends is drawn once its double edges are expanded.

See more: kuperberg-spiders p.15
See more: kuperberg-spiders p.31
Convention: the standard special setting of ordinary trivalent graphs: ends of type `1`, where every double edge is internal and is expanded by the last relation of (4), so nothing is lost (the basis webs number dim Inv V^⊗k: 1, 0, 1, 1, 4, 10, 35, proved in the tests); the strand is its own dual, legs are read upwards. -/
abbrev singleSignature : PlanarWebSignature where
  Colour := Unit
  Vertex := Unit
  dual c := c
  dual_dual _ := rfl
  legs _ := [(), (), ()]
  turn v := v
  legs_turn _ := rfl
  turn_orbit _ := .inl rfl

/-- The word of `k` strands. -/
abbrev strands (k : ℕ) : List singleSignature.Colour :=
  List.replicate k ()

end Skein.G2
