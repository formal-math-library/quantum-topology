/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.JonesRep.PathModel

/-!
# The state of a plat closure in the path model

Aharonov, Jones and Landau let the braid group act by unitary matrices on the walks on a line
graph, and read the Jones polynomial of a plat closure off one diagonal entry of the matrix of the
braid: the entry at the walk that goes to and fro on the first edge of the graph.

## Main definition

* `Published3.PathModel.platWalk h n`: the walk `1, 2, 1, …, 2, 1` of `2n` steps.
-/

namespace Published3

namespace PathModel

/-- The walk `1, 2, 1, 2, …, 2, 1` of `2n` steps on the line graph with vertices `1, …, r - 1`,
which steps to the right and back `n` times.  As a basis vector it is the state
`|1, 0, 1, 0, …, 1, 0⟩` from which the Jones polynomial of the plat closure of a braid on `2n`
strands is read.

See more: aharonov-jones-landau p.15
Convention: a walk is given by its vertices and not by the bits of its steps; the graph has the vertex `2` when `3 ≤ r`. -/
def platWalk {r : ℕ} (h : 3 ≤ r) (n : ℕ) : JonesRep.Path r (2 * n) 1 :=
  ⟨fun j => if (j : ℕ) % 2 = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩, by
    refine ⟨by simp, by simp, fun j => ?_, fun j => ?_⟩
    · dsimp only
      split_ifs <;> simp
    · rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with e | e
      · left
        have e' : ((j : ℕ) + 1) % 2 = 1 := by omega
        simp [e, e']
      · right
        have e' : ((j : ℕ) + 1) % 2 = 0 := by omega
        simp [e, e']⟩

end PathModel

end Published3
