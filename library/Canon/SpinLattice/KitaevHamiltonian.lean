import Canon.Quantum.Pauli
import Mathlib.Data.Fin.VecNotation

/-!
# The Kitaev honeycomb model

The Kitaev honeycomb model is a system of spins 1/2 at the sites of the honeycomb lattice. The
sites form an even and an odd sublattice, every link joins an even site to an odd site, and the
links have three directions, which sort them into `x`-links, `y`-links and `z`-links. The
Hamiltonian is the sum over the links of the terms `-J_α σ_j^α σ_k^α`, where `j`, `k` are the
two sites of the link, `α` is its type and `σ_j^α` is the Pauli matrix `σ^α` acting on the spin
at `j`. The lattice is infinite, and the Hamiltonian is given through its finite partial sums:
for a finite set `Λ` of sites, the sum over the links between sites of `Λ`, an operator on the
state space of the spins of `Λ`.

## Main definitions

* `SpinLattice.kitaevHamiltonian.Site`: the sites of the honeycomb lattice.
* `SpinLattice.kitaevHamiltonian.IsLink α j k`: a link of the type `α` joins the even site `j`
  to the odd site `k`.
* `SpinLattice.kitaevHamiltonian.pauli α j`: the Pauli operator `σ_j^α`.
* `SpinLattice.kitaevHamiltonian.ofSpins J Λ σ`: the expression of the Hamiltonian in any
  family `σ` of operators.
* `SpinLattice.kitaevHamiltonian J Λ`: the Hamiltonian of the spins of `Λ`.
-/

namespace SpinLattice

namespace kitaevHamiltonian

/-- The sites of the honeycomb lattice. The unit cells of the lattice are indexed by `ℤ × ℤ`,
and the cell `p` contains two sites: the site `(p, 0)` of the even sublattice and the site
`(p, 1)` of the odd sublattice. -/
abbrev Site : Type :=
  (ℤ × ℤ) × Fin 2

/-- The links of the honeycomb lattice and their types `x`, `y`, `z`, written `0`, `1`, `2`:
`IsLink α j k` says that `j` is an even site, `k` is an odd site and a link of the type `α`
joins them. The even site of the cell `p` is joined to three odd sites, in three directions:
by an `x`-link to the odd site of the cell `p - (1, 0)`, by a `y`-link to the odd site of the
cell `p - (0, 1)` and by a `z`-link to the odd site of the cell `p` itself. -/
def IsLink (α : Fin 3) (j k : Site) : Prop :=
  j.2 = 0 ∧ k = (j.1 + ![(-1, 0), (0, -1), (0, 0)] α, 1)

instance (α : Fin 3) (j k : Site) : Decidable (IsLink α j k) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The Pauli operator `σ_j^α` of the spin `j` in a finite family of spins 1/2 indexed by `ι`:
the Pauli matrix `σ^x`, `σ^y` or `σ^z`, for `α = 0, 1, 2`, acting on the factor `j` of the
tensor product of the planes `ℂ²` of the spins, and the identity on the other factors. -/
noncomputable def pauli {ι : Type*} [Fintype ι] [DecidableEq ι] (α : Fin 3) (j : ι) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  ![Quantum.pauliX j, Quantum.pauliY j, Quantum.pauliZ j] α

/-- The expression `-J_x ∑ σ_j^x σ_k^x - J_y ∑ σ_j^y σ_k^y - J_z ∑ σ_j^z σ_k^z` for a family
`σ_j^α` of elements of a complex algebra indexed by the sites `j` of a finite set `Λ` of sites
of the honeycomb lattice and by `α = x, y, z`: the three sums are over the `x`-links, the
`y`-links and the `z`-links `(j, k)` between sites of `Λ`, each link being taken once, with
its even site `j` and its odd site `k`. -/
def ofSpins {A : Type*} [Ring A] [Algebra ℂ A] (J : Fin 3 → ℝ) (Λ : Finset Site)
    (σ : Fin 3 → Λ → A) : A :=
  -∑ α, (J α : ℂ) • ∑ j : Λ, ∑ k : Λ, if IsLink α j k then σ α j * σ α k else 0

end kitaevHamiltonian

/-- The Hamiltonian of the Kitaev honeycomb model with the real parameters `J_x`, `J_y`, `J_z`:
`H = -J_x ∑ σ_j^x σ_k^x - J_y ∑ σ_j^y σ_k^y - J_z ∑ σ_j^z σ_k^z`, the three sums being over the
`x`-links, the `y`-links and the `z`-links of the honeycomb lattice, where `j` and `k` are the
two sites of the link. A spin 1/2, a copy of `ℂ²`, sits at every site, and `σ_j^α` is the Pauli
matrix `σ^α` acting on the spin at the site `j`, the identity on the other spins. Here `Λ` is a
finite set of sites: the operator acts on the tensor product of the planes `ℂ²` of the spins at
the sites of `Λ`, and the sums are over the links between sites of `Λ`.

See more: kitaev-anyons p.10
Convention: the lattice is infinite and the sum over all links is given by its partial sums: for a finite set `Λ` of sites, the sum over the links between sites of `Λ`, acting on the spins of `Λ`; sites `(p, 0)` are even, `(p, 1)` odd, and `x`, `y`, `z` are `0`, `1`, `2` (`kitaevHamiltonian.IsLink`). -/
noncomputable def kitaevHamiltonian (J : Fin 3 → ℝ) (Λ : Finset kitaevHamiltonian.Site) :
    EuclideanSpace ℂ (Λ → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Λ → ZMod 2) :=
  kitaevHamiltonian.ofSpins J Λ kitaevHamiltonian.pauli

end SpinLattice
