import Canon.Subfactor.JonesTower
import Canon.Subfactor.RelativeCommutant
import Canon.LambdaLattice.CommutingSquares

/-!
# The standard invariant of a subfactor

Let `N ⊆ M` be factors of type II₁ with `[M : N] < ∞` and Jones tower
`N = M₀ ⊆ M = M₁ ⊆ M₂ ⊆ …`. The standard invariant of the inclusion is the lattice of higher
relative commutants `A i j = (M i)' ∩ M j`, together with the Jones projections of the tower,
the horizontal conditional expectations `A i (j + 1) → A i j` and the vertical ones
`A i j → A (i + 1) j`. It is a standard λ-lattice of commuting squares, and every inclusion of
finite index has one; no trace is part of it.

## Main definitions

* `Subfactor.IsStandardInvariant N M G`: the λ-lattice of commuting squares `G` is standard and
  is the lattice of higher relative commutants of the Jones tower of `N ⊆ M`, up to isomorphism.
-/

universe u w

namespace Subfactor

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The λ-lattice of commuting squares `G` is the standard invariant of the inclusion `N ⊆ M`
of factors of type II₁ of finite index: `G` is a standard λ-lattice, and there are a Jones tower
`T 0 ⊆ T 1 ⊆ T 2 ⊆ …` of `N ⊆ M` with Jones projections `e` and trace `tr`, and a
star-isomorphism `φ` of the ambient algebra of `G` onto the union of the relative commutants
`(T 0)' ∩ T j`, which carries

* `G.alg i j` onto `(T i)' ∩ T j`;
* the Jones projections of `G` to those of the tower;
* the horizontal expectation `G.condR i j` to the conditional expectation of `T (j + 1)` onto
  `T j` that preserves `tr`, restricted to `(T i)' ∩ T (j + 1)`;
* the vertical expectation `G.condL i j` to the conditional expectation of the commutant of
  `T i` onto the commutant of `T (i + 1)`, restricted to `(T i)' ∩ T j`: the map
  `x ↦ τ • ∑ k, a k * x * b k`, where `τ = tr (e 1)` is the inverse of the index and `a`, `b`
  are dual bases of `T (i + 1)` over `T i`, that is `∑ k, a k * e (i + 1) * b k = 1`.

For `j < i` this asks nothing new: both `G.alg i j` and `(T i)' ∩ T j` are then the scalars.
That `G` is standard is part of the source's wording; it follows from the rest, the relative
commutants `(T i)' ∩ T j` and `(T k)' ∩ T l` commuting for `j ≤ k`.

See more: chen-standard-lambda-lattices p.11
Convention: the source does not spell out the expectations: the horizontal ones are the trace-preserving expectations of the tower, the vertical ones `x ↦ τ • ∑ k, a k * x * b k` for dual bases (any choice gives the same map); the invariant is a relation, fixed up to isomorphism. -/
def IsStandardInvariant (N M : VonNeumannAlgebra H) (G : CommutingSquareLattice 𝔄) : Prop :=
  G.IsStandard ∧
  ∃ (B : Type (max u w)) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
    (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
    IsJonesTower N M T e tr ∧
    ∃ φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
      (∀ i j x, x ∈ G.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j)) ∧
      (∀ j, (φ (G.e j) : B) = e j) ∧
      (∀ i j (x : G.alg i (j + 1)), ∀ z ∈ T j,
        tr (φ (G.condR i j x) * z) = tr (φ x * z)) ∧
      ∀ i, ∃ (n : ℕ) (a b : Fin n → B), (∀ k, a k ∈ T (i + 1)) ∧ (∀ k, b k ∈ T (i + 1)) ∧
        ∑ k, a k * e (i + 1) * b k = 1 ∧
        ∀ j (x : G.alg i j), (φ (G.condL i j x) : B) = tr (e 1) • ∑ k, a k * φ x * b k

end Subfactor
