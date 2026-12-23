import Canon.Quantum.Pauli

/-!
# Kitaev's toric code on the `L × L` square lattice on the torus

The vertices of the lattice are the points `(x, y)` of `ZMod L × ZMod L`. Its edges are indexed by
`ZMod L × ZMod L × Fin 2`: the edge `(x, y, 0)` is horizontal and joins `(x, y)` to `(x + 1, y)`,
the edge `(x, y, 1)` is vertical and joins `(x, y)` to `(x, y + 1)`. Its faces are indexed by
`ZMod L × ZMod L`: the face `(x, y)` is the square with corners `(x, y)`, `(x + 1, y)`,
`(x, y + 1)` and `(x + 1, y + 1)`. One qubit sits on each edge.
-/

namespace ToricCode

variable (L : ℕ) [NeZero L]

/-- The vertex (star) operator `A_s` of the toric code on the `L × L` square lattice on the torus,
with one qubit on each edge: the product of the Pauli operators `σˣ` over the four edges that meet
the vertex `s = (x, y)`, namely the horizontal edges leaving it to the right and to the left and
the vertical edges leaving it upwards and downwards. For `L = 1` each of the two edges is a loop
that meets the vertex twice and occurs twice in the product, which is then the identity.

See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (3)
Convention: the vertices are the points (x, y) of ZMod L × ZMod L; the edge (x, y, 0) joins (x, y) to (x + 1, y) and the edge (x, y, 1) joins (x, y) to (x, y + 1). -/
noncomputable def vertexOp (s : ZMod L × ZMod L) :
    EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) :=
  Quantum.pauliX (s.1, s.2, 0) * Quantum.pauliX (s.1 - 1, s.2, 0) *
    Quantum.pauliX (s.1, s.2, 1) * Quantum.pauliX (s.1, s.2 - 1, 1)

/-- The face (plaquette) operator `B_p` of the toric code on the `L × L` square lattice on the
torus, with one qubit on each edge: the product of the Pauli operators `σᶻ` over the four edges
that bound the face `p = (x, y)`, namely its bottom and top horizontal edges and its left and right
vertical edges. For `L = 1` each of the two edges has the single face on both of its sides and
occurs twice in the product, which is then the identity.

See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (3)
Convention: the face (x, y) is the square with corners (x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1); the edge (x, y, 0) joins (x, y) to (x + 1, y) and the edge (x, y, 1) joins (x, y) to (x, y + 1). -/
noncomputable def plaquetteOp (p : ZMod L × ZMod L) :
    EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) :=
  Quantum.pauliZ (p.1, p.2, 0) * Quantum.pauliZ (p.1, p.2 + 1, 0) *
    Quantum.pauliZ (p.1, p.2, 1) * Quantum.pauliZ (p.1 + 1, p.2, 1)

/-- The toric code Hamiltonian `H = -J_e ∑_s A_s - J_m ∑_p B_p` on the `L × L` square lattice on
the torus, the sums running over all vertices `s` and all faces `p`, with real coupling constants
`J_e` and `J_m`. For `J_e = J_m = J` it is `-J (∑_s A_s + ∑_p B_p)`.

See more: kitaev-anyons p.21
Convention: the two terms have separate couplings J_e and J_m, as in Eq. (3) of the source; its Eq. (39) is the case J_e = J_m. -/
noncomputable def hamiltonian (Je Jm : ℝ) :
    EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) :=
  -(Je • ∑ s : ZMod L × ZMod L, vertexOp L s) - Jm • ∑ p : ZMod L × ZMod L, plaquetteOp L p

/-- The code space of the toric code on the `L × L` square lattice on the torus: the subspace of
the vectors `ψ` with `A_s ψ = ψ` for every vertex `s` and `B_p ψ = ψ` for every face `p`, the
common fixed space of the vertex operators and the face operators.

See more: kitaev-anyons p.21 -/
def codeSpace : Submodule ℂ (EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) where
  carrier := {ψ | (∀ s, vertexOp L s ψ = ψ) ∧ ∀ p, plaquetteOp L p ψ = ψ}
  add_mem' := fun ha hb =>
    ⟨fun s => by rw [map_add, ha.1 s, hb.1 s], fun p => by rw [map_add, ha.2 p, hb.2 p]⟩
  zero_mem' := ⟨fun s => map_zero _, fun p => map_zero _⟩
  smul_mem' := fun c _ h =>
    ⟨fun s => by rw [map_smul, h.1 s], fun p => by rw [map_smul, h.2 p]⟩

end ToricCode
