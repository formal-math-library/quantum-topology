import Canon.Lemmas.StrandChord.GlueLinear

/-!
# Joining the strands of chord diagrams

When tangles are composed, their strands are joined end to end, and a chord diagram on the strands
becomes a chord diagram on the longer ones.

## Main definitions

* `Published2.StrandJoin.join R p r`: the linear map of the algebras of chord diagrams, for strands
  joined in the order `p` and in the directions `r`.
-/

noncomputable section

namespace Published2.StrandJoin

open StrandChord

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **Joining strands end to end.** The strands `ι` become the pieces of the strands `κ`: the strand
`s` is the piece number `(p s).2`, counted from the bottom, of the strand `(p s).1`. The new strand
runs through it upwards, or downwards if `r s` is true. A chord diagram on the strands `ι` is
thereby a chord diagram on the strands `κ`, and this gives a linear map modulo the four-term
relations, with the sign `-1` for each end of a chord on a piece that is run through downwards.

See more: cdm-vassiliev-book p.158
See more: cdm-vassiliev-book p.257
Convention: the source puts a diagram on top of another one, so that the strands of the two are joined; here any strands are joined, in any order. All strands are directed upwards before they are joined, and those that get the other direction are reversed as in the second passage. -/
def join (R : Type*) [CommRing R] (p : ι ↪ κ × ℕ) (r : ι → Bool) :
    ChordAlgebra R ι →ₗ[R] ChordAlgebra R κ :=
  ChordAlgebra.glue R p r

end Published2.StrandJoin

end
