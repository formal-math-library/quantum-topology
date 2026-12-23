import Canon.RingTheory.Bialgebra.FilteredGraded
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Coalgebra.Convolution

noncomputable section

open TensorProduct WithConv

universe u v w

namespace GradedBialgebra

section Primitive

variable {R : Type u} {A : Type v} {ι : Type w} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- The degree-`n` primitive subspace `Pₙ = Aₙ ∩ P(A)` of a graded bialgebra `A = ⨁ᵢ 𝒜 i`: the
elements `x ∈ 𝒜 n` with `Δ(x) = 1 ⊗ x + x ⊗ 1`. The primitive subspace `P(A)` is the
`(1, 1)`-skew-primitive subspace `Coalgebra.skewPrimitive R 1 1`. Defined for any family of
subspaces `𝒜`; it is the source's notion when `𝒜` is the grading of a graded bialgebra.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §4.6, unnumbered.
Catalogue: qt-def-primitive-subspace-of-a-graded-hopf-algebra-degree-n-compone. -/
def primitiveComponent (𝒜 : ι → Submodule R A) (n : ι) : Submodule R A :=
  𝒜 n ⊓ Coalgebra.skewPrimitive R (1 : GroupLike R A) 1

end Primitive

section Projection

variable {R : Type u} {A : Type v} [CommRing R] [Algebra ℚ R] [Ring A] [Bialgebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedBialgebra 𝒜]

/-- The operator `I : A → A` of an `ℕ`-graded bialgebra `A = ⨁ₙ 𝒜 n` which is zero on `A₀` and the
identity on every `Aᵢ` with `i > 0`, that is `I = id - proj₀`, as an element of the convolution
ring `WithConv (A →ₗ[R] A)`. For connected `A` (`A₀ = R · 1`) it is `id - η ∘ ε`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, p. 124,
Exercise 4.10 (via Exercise A.2.11).
Catalogue: qt-con-projection-onto-the-primitives-of-a-connected-graded-hopf-al. -/
def positiveDegreeProjection : WithConv (A →ₗ[R] A) :=
  toConv (LinearMap.id - GradedAlgebra.proj 𝒜 0)

/-- The truncation `∑_{k=1}^{n} (-1)^{k+1} / k · I^{*k}` of the convolution logarithm
`I - ½ I * I + ⅓ I * I * I - ⋯` of the operator `I = positiveDegreeProjection 𝒜`, powers taken for
the convolution product. On `Aₙ` it agrees with the full series, whose terms `I^{*k}`, `k > n`,
vanish there.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, p. 124,
Exercise 4.10 (via Exercise A.2.11).
Catalogue: qt-con-projection-onto-the-primitives-of-a-connected-graded-hopf-al. -/
def logTruncated (n : ℕ) : WithConv (A →ₗ[R] A) :=
  ∑ k ∈ Finset.Icc 1 n,
    algebraMap ℚ R ((-1) ^ (k + 1) / k) • positiveDegreeProjection 𝒜 ^ k

/-- The projection `π = I - ½ I * I + ⅓ I * I * I - ⋯` of an `ℕ`-graded bialgebra
`A = ⨁ₙ 𝒜 n` onto its primitives, `I` being zero on `A₀` and the identity in positive degrees and
the powers being convolution powers. It is computed degreewise: on the component `aₙ ∈ Aₙ` of `a`
it is the finite sum `logTruncated 𝒜 n`, since `I^{*k}` vanishes on `Aₙ` for `k > n`. For `A`
connected, commutative and cocommutative this is the projector onto the primitives `P(A)`
parallel to the decomposables; on framed chord diagrams it is
`π(D) = D - 1! ∑ D₁D₂ + 2! ∑ D₁D₂D₃ - ⋯` over unordered splittings of the chords of `D`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, p. 124,
Exercise 4.10 (via Exercise A.2.11).
Catalogue: qt-con-projection-onto-the-primitives-of-a-connected-graded-hopf-al. -/
def primitiveProjection : A →ₗ[R] A :=
  DirectSum.toModule R ℕ A (fun n ↦ (logTruncated 𝒜 n).ofConv ∘ₗ (𝒜 n).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

end Projection

end GradedBialgebra

end
