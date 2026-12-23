import Canon.Braid.Basic

/-!
# Bigelow's braids on five strands

Two braids on five strands, given as words in the Artin generators, that do not commute although
their matrices in the Burau representation do. Their commutator is a non-trivial element of the
kernel of the Burau representation. Each is a conjugate of a simple braid; the conjugating braids
straighten two arcs in the disc with five punctures.

## Main definitions

* `Published.Burau.bigelowA`: the half twist along the first arc.
* `Published.Burau.bigelowB`: the full twist along the boundary of a neighbourhood of the second arc
  and the boundary of the disc.
-/

namespace Published.Burau

open Braid.BraidGroup

/-- The braid `ψ₁ = σ₃⁻¹ σ₂ σ₁² σ₂ σ₄³ σ₃ σ₂` on five strands. -/
def straightenA : Braid.BraidGroup 5 :=
  (σ 2)⁻¹ * σ 1 * σ 0 ^ 2 * σ 1 * σ 3 ^ 3 * σ 2 * σ 1

/-- The braid `ψ₂ = σ₄⁻¹ σ₃ σ₂ σ₁⁻² σ₂ σ₁² σ₂² σ₁ σ₄⁵` on five strands. -/
def straightenB : Braid.BraidGroup 5 :=
  (σ 3)⁻¹ * σ 2 * σ 1 * (σ 0 ^ 2)⁻¹ * σ 1 * σ 0 ^ 2 * σ 1 ^ 2 * σ 0 * σ 3 ^ 5

/-- Bigelow's braid `A = ψ₁⁻¹ σ₄ ψ₁` on five strands, for `ψ₁ = σ₃⁻¹ σ₂ σ₁² σ₂ σ₄³ σ₃ σ₂`.

See more: bigelow-burau-representation-not p.6
Convention: the generators are numbered from 0, so that `σ i` is the generator σ_{i+1} of the source. -/
def bigelowA : Braid.BraidGroup 5 :=
  straightenA⁻¹ * σ 3 * straightenA

/-- Bigelow's braid `B = ψ₂⁻¹ σ₄ σ₃ σ₂ σ₁² σ₂ σ₃ σ₄ ψ₂` on five strands, for
`ψ₂ = σ₄⁻¹ σ₃ σ₂ σ₁⁻² σ₂ σ₁² σ₂² σ₁ σ₄⁵`.

See more: bigelow-burau-representation-not p.6
Convention: the generators are numbered from 0, so that `σ i` is the generator σ_{i+1} of the source. -/
def bigelowB : Braid.BraidGroup 5 :=
  straightenB⁻¹ * (σ 3 * σ 2 * σ 1 * σ 0 ^ 2 * σ 1 * σ 2 * σ 3) * straightenB

end Published.Burau
