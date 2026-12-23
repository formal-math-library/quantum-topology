/-
The projection of a strand of a tangle to the surface.
-/
import Canon.Skein.TangleDiagram

/-!
# Shadows of the strands of a tangle

A tangle of a thickened surface `S × ℝ` is drawn on `S` by its projection.  Each of its strands
gives one curve of the drawing: a closed curve or an arc.

## Main definition

* `Published2.SurfaceTangle.strandShadow c a κ`: the curve under the strand `κ` of a tangle.
-/

namespace Published2.SurfaceTangle

variable {S : Type*} {n m : ℕ}

/-- The **shadow of a strand** of the tangle with the closed bands `c i` and the rectangular bands
`a j`: the curve of the surface under the centre line of the band with the index `κ`.  It is defined
for all real parameters; a closed strand is run through once over an interval of length `1`, and a
strand with two ends over the interval from `0` to `1`.

See more: le-triangular p.5
See more: korinman-stated-skein-survey p.4
Convention: a strand is presented by a band, as in `Published2.SurfaceTangle.IsPresentation`, and its framing is forgotten. -/
def strandShadow (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (κ : Fin n ⊕ Fin m) :
    ℝ → S :=
  Skein.coreShadow c a κ

end Published2.SurfaceTangle
