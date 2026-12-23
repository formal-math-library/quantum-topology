/-
Changemaker lattices that give a class in Berge's table.
-/
import Canon.FurtherTheorems.BergePair
import Canon.Published3.Changemaker.StandardBasis
import Canon.Published3.Changemaker.VertexBasis

/-!
# Lattices of Berge type

A vertex basis of the lattice orthogonal to a changemaker gives the order `p` of a lens space and
the homology class `k` of a knot in it.  Greene computes these numbers for every changemaker whose
lattice is linear and finds the classes of the Berge knots.

## Main definition

* `Published3.IsBergeLattice L`: the changemaker lattice `L` gives a class in Berge's table.
-/

namespace Published3

open Matrix FurtherTheorems.BergeKnots

/-- The changemaker lattice `L` is **of Berge type**.  It consists of the integer vectors orthogonal
to a changemaker `σ`, and it has a vertex basis `x₁, …, xₙ` whose order `p = N[|x₁|, …, |xₙ|]⁻` and
class `∑ᵢ pᵢ₋₁ ⟨xᵢ, e₀⟩` stand in Berge's table: the class is congruent to `k` or `-k` modulo `p`
for a pair `(p, k)` of the table.

See more: greene-lens-space-realization p.44
See more: greene-lens-space-realization p.45
Convention: the class of a knot in a lens space of order `p` is a number modulo `p`, and its two signs are the two orientations of the knot. -/
def IsBergeLattice {n : ℕ} (L : Submodule ℤ (Fin (n + 1) → ℤ)) : Prop :=
  ∃ σ, IsChangemaker σ ∧ L = LinearMap.ker ((dotProductBilin ℤ ℤ).flip σ) ∧
    ∃ x, IsVertexBasis L x ∧ ∃ (p : ℕ) (k : ℤ), IsBergePair p k ∧
      continuant (x.map fun v => v ⬝ᵥ v) = p ∧
        (vertexBasisClass x ≡ k [ZMOD p] ∨ vertexBasisClass x ≡ -k [ZMOD p])

end Published3
