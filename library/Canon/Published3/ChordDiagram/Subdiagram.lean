/-
The sub-diagram of a chord diagram on strands that some of its chords span.
-/
import Canon.StrandChord.Operations

/-!
# Sub-diagrams of a chord diagram on strands

A chosen set of chords of a chord diagram spans a diagram on the same strands: the other chords are
removed with their feet. The coproduct of chord diagrams sums over these sub-diagrams.

## Main definitions

* `Published3.chordSubdiagram D J`: the diagram `D_J` with the chords of `D` that lie in `J`.
-/

namespace Published3

/-- The **sub-diagram** `D_J` of a chord diagram `D` on strands spanned by the set `J` of chords:
the chords of `D` in `J` stay and the other chords of `D` are removed. On each strand the feet that
stay follow each other as they do in `D`; their heights are numbered anew `0, 1, 2, …`.

See more: cdm-vassiliev-book p.108
Convention: the skeleton is any family of strands, where the source has a circle; a chord is given by its two feet in `D`, and chords in `J` that `D` does not have are ignored. -/
def chordSubdiagram {ι : Type*} [DecidableEq ι] (D : StrandChord.Diagram ι)
    (J : Finset (Sym2 (ι × ℕ))) : StrandChord.Diagram ι :=
  .ofRaw (D.chords ∩ J)

end Published3
