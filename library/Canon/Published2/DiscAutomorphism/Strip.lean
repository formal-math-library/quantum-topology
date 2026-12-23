import Canon.Lemmas.HeegaardFloer.StripMap
import Mathlib.Analysis.Complex.UnitDisc.Basic

/-!
# Automorphisms of the unit disc on the strip

The strip `0 ≤ Re w ≤ 1` is the closed unit disc without the points `±i`.  An automorphism of the
disc becomes a holomorphic map of the strip into the disc.

## Main definitions

* `Published2.DiscAutomorphism.onStrip c a`: the automorphism `z ↦ c (z - a) / (1 - ā z)` of the
  disc as a map on the strip.
-/

open HeegaardFloer
open scoped ComplexConjugate Complex.UnitDisc

namespace Published2.DiscAutomorphism

/-- The Möbius **automorphism of the unit disc** `z ↦ c (z - a) / (1 - ā z)` with `|c| = 1` and
`|a| < 1`, **pulled back to the strip** `0 ≤ Re w ≤ 1`: the composite of the automorphism with the
holomorphic identification `ψ` of the strip with the closed unit disc without the points `±i`.

See more: standard textbooks
Convention: `ψ w = -i (e^{iπw} - i) / (e^{iπw} + i)`, as for the Whitney disks of `HeegaardFloer.moduliSpace`; outside the strip, where it has no meaning, the map is given by the same formula -/
noncomputable def onStrip (c : Circle) (a : 𝔻) (w : ℂ) : ℂ :=
  c * ((stripMap w - a) / (1 - conj (a : ℂ) * stripMap w))

end Published2.DiscAutomorphism
