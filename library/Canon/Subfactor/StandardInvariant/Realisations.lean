import Canon.Subfactor.JonesTower
import Canon.Subfactor.RelativeCommutant
import Canon.LambdaLattice.CommutingSquares

/-!
# The standard invariant of a subfactor as a class of λ-lattices

The standard invariant of an inclusion `N ⊆ M` of factors of type II₁ of finite index is the
λ-lattice formed by the higher relative commutants `A i j = (Mᵢ)' ∩ Mⱼ` of its Jones tower
`N = M₀ ⊆ M = M₁ ⊆ M₂ ⊆ …`, with the Jones projections of the tower and the conditional
expectations between the relative commutants. A Jones tower of the inclusion is fixed only up
to isomorphism, and so is this λ-lattice: the invariant is kept as the set of its copies on a
given star-algebra.

## Main definitions

* `Subfactor.standardInvariant N M 𝔄`: the λ-lattices of commuting squares on the star-algebra
  `𝔄` that realise the standard invariant of `N ⊆ M`.
-/

universe u w

namespace Subfactor

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The standard invariant of the inclusion `N ⊆ M`, as realised on the star-algebra `𝔄`: the
set of the standard λ-lattices of commuting squares `G` on `𝔄` that are a copy of the system
`A i j = (Mᵢ)' ∩ Mⱼ` of the higher relative commutants of a Jones tower
`N = M₀ ⊆ M = M₁ ⊆ M₂ ⊆ …` of the inclusion. In full: some Jones tower `T 0 ⊆ T 1 ⊆ T 2 ⊆ …`
of `N ⊆ M`, with Jones projections `e` and trace `tr`, and some star-isomorphism `φ` of `𝔄`
onto the union of the algebras `(T 0)' ∩ T j` are such that

* `x` lies in `G.alg i j` exactly when `φ x` lies in `(T i)' ∩ T j`, so the inclusions of `G`
  are those of the relative commutants;
* `φ` takes each Jones projection `G.e j` of the lattice to the Jones projection `e j` of the
  tower;
* `φ` takes the horizontal expectation `G.condR i j` of `A i (j + 1)` onto `A i j` to the
  conditional expectation of `T (j + 1)` onto `T j` that preserves `tr`, restricted to
  `(T i)' ∩ T (j + 1)`;
* `φ` takes the vertical expectation `G.condL i j` of `A i j` onto `A (i + 1) j` to the
  conditional expectation of the commutant of `T i` onto the commutant of `T (i + 1)`, which
  on `(T i)' ∩ T j` is `x ↦ τ • ∑ k, a k * x * b k` for `τ = tr (e 1)`, the inverse of the
  index, and dual bases `a`, `b` of `T (i + 1)` over `T i`: `∑ k, a k * e (i + 1) * b k = 1`.

Membership in the set is the relation `Subfactor.IsStandardInvariant`.

See more: chen-standard-lambda-lattices p.11
Convention: a Jones tower is fixed only up to isomorphism, so the invariant is the set of the λ-lattices on `𝔄` that realise it, empty unless `N ⊆ M` are factors of type II₁ of finite index; horizontal expectations preserve the trace of the tower, vertical ones are `x ↦ τ • ∑ k, a k * x * b k` for dual bases. -/
def standardInvariant (N M : VonNeumannAlgebra H) (𝔄 : Type u) [Ring 𝔄] [StarRing 𝔄]
    [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] : Set (CommutingSquareLattice 𝔄) :=
  {G | G.IsStandard ∧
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
          ∀ j (x : G.alg i j), (φ (G.condL i j x) : B) = tr (e 1) • ∑ k, a k * φ x * b k}

end Subfactor
