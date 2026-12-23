import Canon.Combinatorics.SourceTargetQuiver
import Mathlib.Data.Fin.Basic

/-!
# The space-time lattice of repeated syndrome measurements

The qubits of a surface code sit on the links of a lattice and its checks at the sites. When the
checks are measured again and again, and any measurement may be wrong, the history of the code is
recorded on a lattice with one dimension more, whose new direction is time: an error of a qubit
marks a horizontal link of a time slice, a wrong measurement marks the vertical link between two
successive slices. For the toric code the space-time lattice is a simple cubic lattice.

## Main definition

* `Published.ToricCode.spacetimeLattice Q T`: the space-time lattice of `T` rounds of measurement
  of the checks at the sites of the lattice `Q`.
-/

namespace Published.ToricCode

universe u v

/-- The **space-time lattice** of `T` successive rounds of measurement of the checks of a code that
has a qubit on each link and a check at each site of the lattice `Q`. Its sites are the pairs
`(x, t)` of a site `x` of `Q` and a time `t` from `0` to `T`. For each time `t < T` it has two kinds
of links:

* for each link `e` of `Q` the horizontal link `(e, t)`, which joins the two ends of `e` within the
  slice `t` and is the place of an error of the qubit `e` at time `t`;
* for each site `x` of `Q` the vertical link `(x, t)` from `(x, t)` to `(x, t + 1)`, the place of
  the measurement of the check at `x` between the times `t` and `t + 1`.

For the toric code `Q` is the square lattice on the torus (`torusLattice`), or its dual lattice
(`dualTorusLattice`) for the other kind of checks.

See more: dklp-topological-quantum-memory p.17
Convention: the links are directed, the horizontal ones as in `Q` and the vertical ones forward in time; the slice `T` holds the upper ends of the last vertical links and has no horizontal links. -/
abbrev spacetimeLattice (Q : SourceTargetQuiver.{u, v}) (T : ℕ) : SourceTargetQuiver where
  I₀ := Q.I₀ × Fin (T + 1)
  I₁ := (Q.I₁ ⊕ Q.I₀) × Fin T
  s l := (Sum.elim Q.s id l.1, l.2.castSucc)
  t l := Sum.elim (fun e => (Q.t e, l.2.castSucc)) (fun x => (x, l.2.succ)) l.1

end Published.ToricCode
