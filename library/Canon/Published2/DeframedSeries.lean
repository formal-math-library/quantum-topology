/-
Series of unframed chord diagrams as series of framed chord diagrams.
-/
import Canon.ChordDiagram.CompletedSpace
import Canon.Lemmas.ChordDiagram.Deframing

/-!
# Deframing of series of chord diagrams

The deframing operator identifies the unframed chord diagrams with a direct summand of the framed
ones. Applied to every term of a formal series it does the same for the graded completions, where
the Kontsevich integrals take their values.

## Main definitions

* `Published2.DeframedSeries.deframe R k`: the embedding of the series of unframed chord diagrams
  on `k` circles into the series of framed ones.
-/

noncomputable section

namespace Published2.DeframedSeries

open ChordDiagram

/-- The deframing map for formal series of chord diagrams on `k` circles: the linear map from the
completed space of unframed chord diagrams to the completed space of framed ones that applies to
every term the embedding `p̄` which the deframing operator `p` induces, where
`p(D) = ∑ (-Θ) ^ (n - |J|) · D_J`, over the sets `J` of chords of a diagram `D` on one circle with
`n` chords. By this map a series of unframed chord diagrams is regarded as a series of framed ones.

See more: cdm-vassiliev-book p.262
See more: cdm-vassiliev-book p.110
Convention: the sources have one circle and complex coefficients; on several circles `p` replaces only chords with both feet on one circle, each by an isolated chord on its circle. -/
def deframe (R : Type*) [CommRing R] (k : ℕ) : Completed R k →ₗ[R] Space.Completed R k where
  toFun x d := ⟨unframedSection R k (x d), unframedSection_mem_degree R (x d).2⟩
  map_add' x y := funext fun d => Subtype.ext (map_add (unframedSection R k) (x d).1 (y d).1)
  map_smul' r x := funext fun d => Subtype.ext (map_smul (unframedSection R k) r (x d).1)

end Published2.DeframedSeries

end
