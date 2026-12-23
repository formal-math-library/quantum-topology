/-
Partial resolutions of a link diagram: every crossing is smoothed in one of its two ways or kept.
-/
import Canon.Diagram.Resolve

/-!
# Partial resolutions of a link diagram

Let `D` be a link diagram with `N` crossings.  A point `v` of `{0, 1, 2}^N` tells what becomes of
each crossing: it is replaced by its `0`-smoothing or by its `1`-smoothing, or it is kept.  The
result is the diagram of a link `K v`; for `v = (2, …, 2)` it is the link of `D`, and for `v` in
`{0, 1}^N` it is the union of the circles of a state.

## Main definitions

* `Published3.partialSmoothing D v`: the diagram of the link `K v`.
* `Published3.numResolvedComponents D v`: the number of components of `K v`.
-/

namespace Published3

open Diagram

/-- The diagram `D` with its first `i` crossings smoothed or kept as `v` prescribes.  They are
smoothed one after the other from the last one on, which leaves the numbers of the ones before it as
they are. -/
def smoothFirst : (i : ℕ) → (Fin i → ZMod 3) → PD → PD
  | 0, _, D => D
  | i + 1, v, D => smoothFirst i (fun j => v j.castSucc)
      (if h : v (Fin.last i) ≠ 2 ∧ i < D.numCrossings then
        D.resolve ⟨i, h.2⟩ (v (Fin.last i) = 1) else D)

/-- The **partial smoothing** `K v` of a link diagram `D` prescribed by `v`: the link diagram in
which a crossing `c` of `D` is replaced by its `0`-smoothing or by its `1`-smoothing, if `v c` is
`0` or `1`, and kept with its over and its under strand, if `v c` is `2`.

See more: kronheimer-mrowka-unknot-detector p.110
See more: kronheimer-mrowka-unknot-detector p.76
See more: kronheimer-mrowka-unknot-detector p.110
See more: kronheimer-mrowka-unknot-detector p.111
Convention: 0 is the A-smoothing, 1 the B-smoothing, as in `Diagram.PD.resolve`. -/
def partialSmoothing (D : PD) (v : D.Crossing → ZMod 3) : PD :=
  smoothFirst D.numCrossings v D

/-- The **number of components of the partial resolution** `K v` of a link diagram `D`, the link
obtained from `D` by smoothing the crossings where `v` is `0` or `1` and keeping those where `v` is
`2`.

See more: kronheimer-mrowka-unknot-detector p.110
See more: kronheimer-mrowka-unknot-detector p.110
See more: kronheimer-mrowka-unknot-detector p.111 -/
def numResolvedComponents (D : PD) (v : D.Crossing → ZMod 3) : ℕ :=
  (partialSmoothing D v).numComponentsB

end Published3
