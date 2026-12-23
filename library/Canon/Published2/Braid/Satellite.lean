/-
The braid of a satellite of a closed braid.
-/
import Canon.KnotsQuivers.CabledWord

/-!
# The braid word of a satellite

A satellite of a closed braid is again a closed braid, if its patterns are closed braids: every
strand is replaced by parallel strands, and the braid of the pattern is inserted in them.

## Main definitions

* `Published2.Braid.satelliteWord`: the braid word of the satellite.
-/

open Finset

namespace Published2.Braid

variable {n : ℕ}

/-- Braid words side by side: the word `u i` is performed on the `i`-th of consecutive bundles of
strands, which has `c i` strands. -/
def sideBySide (c : Fin n → ℕ) (u : ∀ i, List (Fin (c i - 1) × Bool)) :
    List (Fin ((∑ j, c j) - 1) × Bool) :=
  (List.finRange n).flatMap fun i => (u i).map fun x =>
    (⟨∑ j ∈ Iio i, c j + x.1, by
      have h : ∑ j ∈ insert i (Iio i), c j ≤ ∑ j, c j := sum_le_sum_of_subset (subset_univ _)
      rw [sum_insert notMem_Iio_self] at h
      omega⟩, x.2)

/-- The braid word of a **satellite of a closed braid** whose patterns are closed braids: the strand
that starts at the place `i` is replaced by `c i` parallel strands, and into these strands the braid
word `u i` is inserted.  If the numbers `c i` agree along every component of the closed braid, the
closure of the result is the closed braid with its components decorated by the closures of the
patterns; it is enough to insert the pattern of a component at one of its places.

See more: morton-manchon-geometrical-relations-plethysms p.13
See more: morton-manchon-geometrical-relations-plethysms p.15
See more: liu-peng-proof-labastida-marino p.16
Convention: words are read from the top of the braid, and the patterns are inserted there; the framing of the companion is that of the plane, so another framing needs full twists in the pattern; patterns inserted at several places of a component are multiplied. -/
def satelliteWord (c : Fin n → ℕ) (u : ∀ i, List (Fin (c i - 1) × Bool))
    (w : List (Fin (n - 1) × Bool)) : List (Fin ((∑ j, c j) - 1) × Bool) :=
  sideBySide c u ++ KnotsQuivers.labelledCableWord c w

end Published2.Braid
