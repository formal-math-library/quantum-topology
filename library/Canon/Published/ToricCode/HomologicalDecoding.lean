import Canon.ToricCode.RandomBond

/-!
# Homological decoding of the toric code

Errors on a chain of edges of the `L × L` square lattice on the torus are seen only through the
boundary of the chain. Recovery flips the edges of a chain with the same boundary. It succeeds
when the two chains differ by the boundary of a set of faces, so a good decoder has to find the
likeliest homology class of errors; the class of a cycle is read off from the parities of its
windings around the torus.

## Main definitions

* `Published.ToricCode.RecoveryFails`: recovery by a given decoder fails on a chain of errors.
* `Published.ToricCode.classProbability`: the probability of the homology class of a chain, given
  the boundary of the chain.
* `Published.ToricCode.windingNumbers`: the winding number parities of a chain.
-/

open CombinatorialMapB ToricCode

namespace Published.ToricCode

variable (L : ℕ) [NeZero L]

/-- Recovery with the decoder `D` **fails** on the chain `e` of errors of the `L × L` square
lattice on the torus: the decoder is given the boundary of `e`, the set of defects, and answers
with a chain of edges, and the sum of `e` and this chain is not a sum of boundaries of faces.

See more: dklp-topological-quantum-memory p.19 ; dklp-topological-quantum-memory p.9
Convention: the checks are measured without error (p.9), so the lattice is two-dimensional; an answer that leaves defects counts as a failure; errors of the other kind form a chain on the dual lattice, which is again this lattice. -/
def RecoveryFails (D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) (e : EdgeChain L) : Prop :=
  e + D ((squareTorus L).boundary e) ∉ (squareTorus L).boundaries

/-- The **probability of the homology class** of the chain `c` when only the boundary of the errors
is known: the total probability of the chains of errors that differ from `c` by a sum of boundaries
of faces, divided by the total probability of all chains with the boundary of `c`. Each edge of the
`L × L` square lattice on the torus suffers an error with probability `p`, independently of the
others.

See more: dklp-topological-quantum-memory p.19 ; dklp-topological-quantum-memory p.20
Convention: the syndrome chain and the homology class of the page are given by one chain `c` of the class; the checks are measured without error, so the lattice is two-dimensional; meant for 0 < p < 1, where every chain has positive probability. -/
noncomputable def classProbability (p : ℝ) (c : EdgeChain L) : ℝ :=
  classWeight L p (squareTorus L).boundaries c /
    ∑ e with (squareTorus L).boundary e = (squareTorus L).boundary c, bernoulliWeight p e

/-- The **winding number parities** of a chain of edges of the `L × L` square lattice on the torus:
the number modulo 2 of its vertical edges that cross the horizontal cut between the rows `0` and
`1`, and the number modulo 2 of its horizontal edges that cross the vertical cut between the
columns `0` and `1`.

See more: kbs-three-dimensional-topological p.6
Convention: the signs P_x and P_y of the page, for the cuts along the two directions, are given by their exponents modulo 2, here on the square lattice; for a cycle they do not depend on where the cuts lie (proved), for other chains they count crossings with these two cuts. -/
def windingNumbers : EdgeChain L →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  LinearMap.prod (∑ x : ZMod L, LinearMap.proj (x, 0, 1))
    (∑ y : ZMod L, LinearMap.proj (0, y, 0))

end Published.ToricCode
