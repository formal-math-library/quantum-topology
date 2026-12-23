import Canon.Lemmas.CharacterVariety.SLnUniversalTrace

/-!
# The trace function `χ_g` on the `SL_n`-character variety

For a group `G`, a commutative ring `R` and `n : ℕ`, the regular functions on the
`SL_n`-character variety of `G` are the invariants of `GL_n(R)` acting by conjugation on the
universal representation ring `Rep_n^R(G)`, modulo nilpotents.  An element `g` of `G` gives such a
function, its trace function `χ_g`.

## Main definition

* `Skein.traceRegularFunction R n G g`: the trace function `χ_g`.
-/

open Matrix
open scoped MatrixGroups

universe u v

namespace Skein

variable (R : Type u) [CommRing R] (n : ℕ) (G : Type v) [Group G]

/-- The trace function `χ_g` of a group element `g`, as a regular function on the `SL_n`-character
variety of `G` over `R`: the class of `Tr (j g)`, the trace of the universal representation
`j : G → SL_n(Rep_n^R(G))` at `g`, in the ring of invariants of `GL_n(R)` acting on the universal
representation ring `Rep_n^R(G)` by conjugation, divided by its nilradical.  Its value at a
representation `ρ` in a reduced `R`-algebra is `Tr (ρ g)`, the character of `ρ` at `g`.  It is the
element `Skein.traceFunction R n G g`, with the ring it lives in written out.

See more: sikora-sln-character-varieties-graphs p.29; sikora-sln-character-varieties-graphs p.29
Convention: the source takes an algebraically closed field `K` of characteristic `0` and the finitely generated fundamental group of a path-connected space; here `R` is any commutative ring, `G` any group and `n` any natural number. -/
noncomputable def traceRegularFunction (g : G) :
    characterRing R n G ⧸ nilradical (characterRing R n G) :=
  Ideal.Quotient.mk _
    ⟨(universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)).trace,
      trace_universalRep_mem_characterRing g⟩

end Skein
