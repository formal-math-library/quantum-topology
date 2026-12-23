/-
The standard diagrams of the torus links.
-/
import Canon.Braid.ClosureDiagram

/-!
# Torus link diagrams

The torus link `T(p, q)` has a standard plane diagram, a closed braid on `p` strands.  It is given
here as an oriented link diagram in the sense of `Diagram.PD` and `Diagram.PD.Orientation`.

Small cases: `T(2, 1)` is a single positive curl, a diagram of the unknot with one crossing;
`T(2, 2)` is the positive Hopf link; `T(2, 3)` is the right-handed trefoil; `T(2, q)` is the
closure of the braid `σ₁ ^ q` on two strands.

## Main definitions

* `Published3.torusLinkDiagram p q`: the standard diagram of `T(p, q)`.
-/

namespace Published3

/-- The standard diagram of the torus link `T(p, q)`: the closed braid diagram of the word
`(σ₁ σ₂ ⋯ σ_{p-1}) ^ q` in the generators of the braid group on `p` strands, directed along the
braid.

See more: standard textbooks
See more: hogancamp-mellit-torus-link-homology p.5
Convention: a generator is a positive crossing, so that all crossings are positive; for `q = 0` and for `p = 1` the word is empty and the diagram consists of `p` circles without crossings, and for `p = 0` it is the empty diagram. -/
def torusLinkDiagram (p q : ℕ) : Σ D : Diagram.PD, D.Orientation :=
  ⟨Braid.closureDiagram (n := p)
      (List.replicate q ((List.finRange (p - 1)).map fun i => (i, true))).flatten,
    Braid.closureOrientation _⟩

end Published3
