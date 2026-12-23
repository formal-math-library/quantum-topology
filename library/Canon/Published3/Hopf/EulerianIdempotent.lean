import Canon.RingTheory.HopfAlgebra.Graded.PrimitiveProjection

/-!
# The first Eulerian idempotent

The linear endomorphisms of a graded bialgebra form an algebra under the convolution product, and
the identity map has a logarithm there, a series with finitely many terms in each degree. For a
connected cocommutative bialgebra this logarithm is a projection onto the primitive elements.

## Main definitions

* `Published3.eulerianIdempotent 𝒜`: the convolution logarithm of the identity map.
-/

namespace Published3

/-- The **first Eulerian idempotent** of a graded bialgebra `A` with the parts `𝒜 n`, `n : ℕ`: the
logarithm `I - I * I / 2 + I * I * I / 3 - ⋯` of the identity map for the convolution product, where
`I` is zero on `𝒜 0` and the identity on every part of positive degree. On an element of `𝒜 n` the
powers of `I` with more than `n` factors vanish, so the sum is finite.

See more: cdm-vassiliev-book p.485
See more: loday-vallette-algebraic-operads p.33
Convention: the ground ring is any commutative ring that contains the rational numbers; the bialgebra need not be connected, commutative or cocommutative; for a connected and cocommutative one the map is a projection onto the primitive elements. -/
noncomputable def eulerianIdempotent {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A]
    [Bialgebra R A] (𝒜 : ℕ → Submodule R A) [GradedBialgebra 𝒜] : A →ₗ[R] A :=
  GradedBialgebra.primitiveProjection 𝒜

end Published3
