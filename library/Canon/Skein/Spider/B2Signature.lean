/-
The strands and vertices of B2 webs.
-/
import Canon.Skein.Spider.PlanarWeb

/-!
# The signatures of B2 webs

A B2 web has unoriented single and double strands and trivalent vertices, each on two single
strands and one double strand; basis webs may also have tetravalent vertices on four single
strands.

## Main definitions

* `Skein.B2.signature`: the two strands and the trivalent vertex.
* `Skein.B2.extendedSignature`: the shapes of basis webs, with the tetravalent vertex that
  abbreviates a combination of trivalent webs.
-/

namespace Skein.B2

/-- The two kinds of strands. -/
abbrev Strand : Type := Bool

namespace Strand

/-- A single strand, of label `1`. -/
@[match_pattern] abbrev single : Strand := false

/-- A double strand, of label `2`. -/
@[match_pattern] abbrev double : Strand := true

end Strand

open Strand

/-- The local models of B2 webs: unoriented single and double strands, and one trivalent vertex
in its three positions, the position `i` having the legs `[1, 1, 2]` turned `i` times.

See more: kuperberg-spiders p.13
Convention: `single` is the strand type `1`, `double` the type `2`; strands are unoriented, so each colour is its own dual, and the legs of a vertex are read with all of them upwards. -/
abbrev signature : PlanarWebSignature where
  Colour := Strand
  Vertex := Fin 3
  dual c := c
  dual_dual _ := rfl
  legs i := [single, single, double].rotate i
  turn i := i + 1
  legs_turn i := by fin_cases i <;> rfl
  turn_orbit i := .inr ⟨List.cons_ne_nil _ _ ∘ List.rotate_eq_nil_iff.1, by
    rw [List.length_rotate]
    refine minimalPeriod_eq_of_iterate (by decide) (by fin_cases i <;> rfl) ?_
    decide +revert⟩

/-- The local models of the pictures in which basis webs are drawn: the vertices of B2 webs and,
as a shape, a vertex `none` of four single legs fixed by turning.  The morphism that this shape
stands for is `Skein.B2.tetravalentVertex`.

See more: kuperberg-spiders p.15
See more: kuperberg-spiders p.14
Convention: picture shapes only; the tetravalent vertex of p.14, `H` less two arcs, is `Skein.B2.tetravalentVertex`, the value `Skein.B2.expandClass` gives to `none` (test `expandClass_shape`); turning fixes `none`, that combination being flip invariant; `some i` is the vertex in position `i`. -/
abbrev extendedSignature : PlanarWebSignature where
  Colour := Strand
  Vertex := Option (Fin 3)
  dual c := c
  dual_dual _ := rfl
  legs v := v.elim [single, single, single, single] fun i => signature.legs i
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

end Skein.B2
