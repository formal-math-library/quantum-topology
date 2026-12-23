import Canon.Published2.FramedCrossing.Basic

/-!
# Kauffman states of framed links

A framed link with several crossings in disjoint coordinate balls is expanded in the Kauffman
bracket skein module into a sum over states. A state chooses one of the two smoothings at every
crossing.

## Main definitions

* `Published2.FramedCrossing.stateSmoothing φ s L`: the framed link `L` with its crossings in the
  balls `φ i` smoothed as the state `s` says.
-/

noncomputable section

namespace Published2.FramedCrossing

open Skein

variable {M : Type*}

/-- The framed link `L`, which has a crossing in every ball `φ i`, **resolved as the state `s`
says**: outside the balls `L` is kept, and inside the ball `φ i` stands the `0`-smoothing if `s i`
is `false` and the `∞`-smoothing if `s i` is `true`.

See more: bullock-frohman-kania-bartoszynska-understanding p.5
See more: bullock-frohman-kania-bartoszynska-understanding p.7
Convention: a framed link is written as its set of points, and the balls, which are disjoint, are coordinate cubes. -/
def stateSmoothing {ι : Type*} (φ : ι → EuclideanSpace ℝ (Fin 3) → M) (s : ι → Bool) (L : Set M) :
    Set M :=
  (L \ ⋃ i, φ i '' standardBall) ∪
    ⋃ i, φ i '' ((if s i then inftySmoothing else zeroSmoothing) ∩ standardBall)

end Published2.FramedCrossing
