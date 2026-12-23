/-
The standard diagrams of torus links.
-/
import Canon.Braid.ClosureDiagram

/-!
# The standard diagrams of torus links

The torus link `T(p, q)` runs `p` times around the unknotted torus in one direction and `q` times in
the other.  Seen along the axis of the torus it is the closure of the braid `(σ₁ σ₂ ⋯ σ_{p-1}) ^ q`
on `p` strands.  This is its standard diagram, with `(p - 1) q` crossings.

The standard diagram of the torus knot `T(3, 4)`, the knot `8₁₉` of the tables, is
`Published5.torusLinkDiagram 3 4`, directed by `Published5.torusLinkOrientation 3 4`; it has eight
crossings.

## Main definitions

* `Published5.torusLinkDiagram p q`: the standard diagram of `T(p, q)`, as a planar diagram code.
* `Published5.torusLinkOrientation p q`: its orientation along the braid.
-/

namespace Published5

/-- The braid word `(σ₁ σ₂ ⋯ σ_{p-1}) ^ q` on `p` strands; the letters are numbered from `0`. -/
def torusWord (p q : ℕ) : List (Fin (p - 1) × Bool) :=
  (List.replicate q ((List.finRange (p - 1)).map fun i => (i, true))).flatten

/-- The standard diagram of the torus link `T(p, q)`, as a planar diagram code: the diagram of the
closure of the braid `(σ₁ σ₂ ⋯ σ_{p-1}) ^ q` on `p` strands.  For `p = 3` and `q = 4` it is the
standard diagram of the torus knot `T(3, 4)`, the knot `8₁₉`.

See more: ng-knot-braid-invariants p.35
See more: hogancamp-mellit-torus-link-homology p.5
Convention: a generator is a crossing that is positive when both strands run down the braid, so `T(p, q)` is the positive torus link; `p` and `q` need not be coprime; for `q = 0` the diagram consists of `p` circles, and for `p = 0` it is empty. -/
def torusLinkDiagram (p q : ℕ) : Diagram.PD := Braid.closureDiagram (n := p) (torusWord p q)

/-- The orientation of the standard diagram of the torus link `T(p, q)`: all strands run down the
braid `(σ₁ σ₂ ⋯ σ_{p-1}) ^ q`, so they all run around the axis of the closed braid in the same
direction.

See more: hogancamp-mellit-torus-link-homology p.5
See more: birman-brendle-braids-survey p.12
Convention: the components of the torus link are parallel curves on the torus and are directed alike; down the braid is counterclockwise about its axis. -/
def torusLinkOrientation (p q : ℕ) : (torusLinkDiagram p q).Orientation :=
  Braid.closureOrientation (n := p) (torusWord p q)

end Published5
