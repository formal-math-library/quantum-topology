/-
The biunitary connection of the subfactors of quantum `su(3)`.
-/
import Canon.Lemmas.Links2.Paragroup.SimpleEdges
import Canon.Published2.PrincipalGraphPair.Perron
import Canon.Published2.SuThree.GraphPair

/-!
# The connection of `su(3)` at level `k`

Let `V` be the representation of quantum `su(3)` of dimension three.  A cell of the 4-partite graph
with the corners `a`, `b`, `c`, `d` compares two ways in which the dual of `d` occurs in
`V* ⊗ a ⊗ V`: through the label `b` in `a ⊗ V`, and through the dual of `c` in `V* ⊗ a`.

## Main definitions

* `Published2.SuThree.connection k`: the connection of the subfactor of `su(3)` at level `k`.
-/

namespace Published2.SuThree

open Paragroup Real

/-- The **connection of the subfactor of `su(3)` at level `k`** on the 4-partite graph of its
principal graphs.  With `q = exp (π i / (k + 3))`, the quantum integers `[m]` and the quantum
dimensions `dim` of the labels, a cell with an even vertex `a` as upper left corner has the value
`√(dim b dim c) / dim a · q ^ m / [m]` if its lower right corner `d` is the dual of `a`, and `1`
otherwise.  Here `m = h b + h c - 2 h a + 1 / 3`, where `h` is half the Casimir value of a
representation.  The values on the mirrored cells are given by renormalisation; they are the entries
of the orthogonal form of the Hecke algebras, that is of the braiding of `V` with itself.

See more: standard notion (Evans, Pugh, SU(3)-Goodman-de la Harpe-Jones subfactors and the realisation of SU(3)
modular invariants, arXiv:0906.4252 (after Wenzl, 1988); D. Evans and M. Pugh, Ocneanu cells and
Boltzmann weights for the SU(3) ADE graphs)
Convention: a connection of a subfactor is determined up to gauge; this is one of its class. -/
noncomputable def connection (k : ℕ) : (graphPair k).perronFourGraphs.Connection :=
  let Γ := (graphPair k).perronFourGraphs
  let h (l : Vertex k) : ℝ :=
    ((l.1.1.val : ℝ) ^ 2 + l.1.1.val * l.1.2.val + l.1.2.val ^ 2) / 3 + l.1.1.val + l.1.2.val
  .renormalized fun a b c d _ _ _ _ =>
    if d.1 = a.1.swap then
      let θ : ℝ := (h b + h c - 2 * h a + 1 / 3) * (π / (k + 3))
      (√(Γ.upperWeight b * Γ.lowerWeight c) / Γ.upperWeight a * (sin (π / (k + 3)) / sin θ) : ℝ) *
        Complex.exp (θ * Complex.I)
    else 1

end Published2.SuThree
