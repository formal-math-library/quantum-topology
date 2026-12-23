/-
The lattice of a linear plumbing and its embeddings in the standard lattice.
-/
import Canon.GukovManolescu.Plumbing

/-!
# Linear lattices

The second homology of a linear plumbing is, up to the sign of its form, a linear lattice: it has a
basis in which each vector has a product other than zero with itself and its neighbours only.  If
the boundary of the plumbing bounds a rational ball, the linear lattice embeds in the standard
lattice of the same rank.

## Main definitions

* `Published3.Lisca.linearLattice a`: the Gram matrix of the linear lattice with the weights `a`.
* `Published3.Lisca.EmbedsInStandard G m`: the lattice with the Gram matrix `G` embeds in `ℤᵐ`.
-/

noncomputable section

namespace Published3

namespace Lisca

open Matrix

/-- The **linear lattice** with the weights `a₁, …, aₙ`, given by the matrix of its inner product in
the generators `x₁, …, xₙ`: `⟨xᵢ, xᵢ⟩ = aᵢ`, `⟨xᵢ, xᵢ₊₁⟩ = -1`, and all other products are zero. The
intersection form of the linear plumbing with the weights `-a₁, …, -aₙ` is minus this one.

See more: greene-lens-space-realization p.9
Convention: the weights are any integers, the source's being at least `2`. -/
def linearLattice {n : ℕ} (a : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  -(Plumbing.Graph.linkingMatrix ⟨SimpleGraph.pathGraph n, -a⟩)

/-- The lattice `ℤⁿ` with the inner product of matrix `G` **embeds** in the standard lattice `ℤᵐ`:
some injective homomorphism of groups carries the one inner product to the other.

See more: lisca-lens-spaces-rational p.3
Convention: the source takes both forms with the opposite sign, so that they are negative definite. -/
def EmbedsInStandard {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) : Prop :=
  ∃ f : (Fin n → ℤ) →+ (Fin m → ℤ), Function.Injective f ∧ ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ G *ᵥ y

end Lisca

end Published3
