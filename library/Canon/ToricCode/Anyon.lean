import Canon.CombinatorialMap.Chain
import Canon.Quantum.PauliString

/-!
# Anyons of the toric code: e-particles and m-particles

The toric code lives on a cell decomposition of a closed oriented surface, here a combinatorial
map, with one qubit on each edge. The vertex operator `A_s` is the product of the `σˣ` over the
edges at the vertex `s` and the face operator `B_p` is the product of the `σᶻ` over the edges
around the face `p`. These operators square to the identity, so on a common eigenvector each of
them has the eigenvalue `1` or `-1`. The vertices at which the eigenvalue is `-1` are the
positions of the e-particles of the state, the faces at which it is `-1` are the positions of its
m-particles.
-/

namespace ToricCode

open Quantum

variable {D V E F : Type*} [Fintype D] [Fintype E] [DecidableEq V] [DecidableEq E]
  [DecidableEq F]

/-- Anyons of the toric code on a cell decomposition of a closed oriented surface: the
combinatorial map `M` with vertices `V`, edges (links) `E` and faces (plaquettes) `F`, with one
qubit on each edge. For a vector `ψ` of the state space, a finite set `e` of vertices and a finite
set `m` of faces, `HasAnyons M ψ e m` says that `ψ` is not zero and is an eigenvector of every
vertex operator `A_s`, the product of the `σˣ` over the edges at `s`, and of every face operator
`B_p`, the product of the `σᶻ` over the edges around `p`, with `A_s ψ = -ψ` at the vertices `s`
in `e` and `A_s ψ = ψ` at all other vertices, and with `B_p ψ = -ψ` at the faces `p` in `m` and
`B_p ψ = ψ` at all other faces. The vertices in `e` are then the positions of the e-particles
(electric charges) of the state `ψ`, and the faces in `m` are the positions of its m-particles
(magnetic vortices). A ground state is the case `e = m = ∅` of no anyons, which the definition
admits; an excited state has `e` or `m` non-empty.

See more: kitaev-anyons p.21
See more: kitaev-anyons p.22
Convention: the cell decomposition is a combinatorial map `M`; an edge met twice by `s` or by `p` occurs twice and cancels (`σ² = 1`), so `A_s` and `B_p` are the Pauli strings of the chains modulo 2 `M.star s` and `M.dual.star p`; the sets of positions are finite sets, the lattice being finite. -/
def HasAnyons (M : CombinatorialMapB D V E F) (ψ : EuclideanSpace ℂ (E → ZMod 2))
    (e : Finset V) (m : Finset F) : Prop :=
  ψ ≠ 0 ∧ (∀ s, pauliXString (M.star s) ψ = if s ∈ e then -ψ else ψ) ∧
    ∀ p, pauliZString (M.dual.star p) ψ = if p ∈ m then -ψ else ψ

end ToricCode
