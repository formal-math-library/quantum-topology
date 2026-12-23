import Canon.Published.ToricCode.SpacetimeLattice
import Mathlib.Data.ZMod.Defs

/-!
# Error histories and detection events

The checks of a surface code are measured in `T` successive rounds, in which qubits may suffer
errors and measurements may be wrong, and once more in a final round without error. The errors of
both kinds form a chain of links of the space-time lattice, the error history. What is seen of it
is its boundary: the places and times at which a check does not repeat the value of the round
before.

## Main definitions

* `Published.ToricCode.errorHistory`: the chain of all errors on the space-time lattice.
* `Published.ToricCode.detectionEvents`: the changes from each record of the checks to the next.
-/

namespace Published.ToricCode

/-- The **error history** of `T` rounds of measurement of the checks at the sites of the lattice
`Q`, as a chain modulo 2 of links of the space-time lattice. It contains the horizontal link `(e,
t)` if the qubit on the link `e` suffers an error at time `t`, that is if `h t e = 1`, and the
vertical link from `(x, t)` to `(x, t + 1)` if the measurement of the check at `x` between these
times is wrong, that is if `f t x = 1`.

See more: dklp-topological-quantum-memory p.17
See more: dklp-topological-quantum-memory p.19 -/
def errorHistory {Q : SourceTargetQuiver} {T : ℕ} (h : Fin T → Q.I₁ → ZMod 2)
    (f : Fin T → Q.I₀ → ZMod 2) : (spacetimeLattice Q T).I₁ → ZMod 2 :=
  fun l => Sum.elim (h l.2) (f l.2) l.1

/-- The **detection events** of a record `r` of repeated measurements of checks. Here `r.1 t x` is
the value recorded for the check `x` in the round between the times `t` and `t + 1`, for `t < T`,
and `r.2 x` is its value in the final round after the time `T`; the value `1` stands for a
nontrivial syndrome. The check `x` has a detection event at the time `t` if its values just before
and just after `t` differ, where its value before the time `0` is `0`. The detection events are the
ends of the world lines of the recorded defects, the boundary that the record shares with the error
history. In the final round the checks are evaluated from the outcomes of measurements of all
qubits, and a wrong outcome there counts as an error of its qubit.

See more: dklp-topological-quantum-memory p.19
See more: dklp-topological-quantum-memory p.32
See more: dklp-topological-quantum-memory p.45
Convention: the last of the `T + 1` recorded rounds is without error and closes the world lines at the time `T`; the source lets the measurements go on forever, or takes boundaries relative to the last slice. -/
def detectionEvents {V : Type*} {T : ℕ} (r : (Fin T → V → ZMod 2) × (V → ZMod 2)) :
    V × Fin (T + 1) → ZMod 2 :=
  fun x => (Fin.snoc r.1 r.2 : Fin (T + 1) → V → ZMod 2) x.2 x.1 -
    (Fin.cons 0 r.1 : Fin (T + 1) → V → ZMod 2) x.2 x.1

end Published.ToricCode
