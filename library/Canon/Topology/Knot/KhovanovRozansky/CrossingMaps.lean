import Canon.KhovanovRozansky.Crossing
import Canon.MatrixFactorization.Tensor

/-!
# The maps `χ₀` and `χ₁` between the two resolutions of a crossing

A crossing of an oriented link diagram, with marks `x₁`, `x₂` on the two outgoing ends and `x₃`,
`x₄` on the two incoming ends, has two resolutions: `Γ⁰`, two arcs from `x₄` to `x₁` and from `x₃`
to `x₂`, and `Γ¹`, a wide edge. Khovanov and Rozansky give two homomorphisms of degree `1` between
their factorizations, `χ₀ : C(Γ⁰) → C(Γ¹)` and `χ₁ : C(Γ¹) → C(Γ⁰)`, by explicit matrices; both
composites are homotopic to the multiplication by `x₁ - x₃`. Inside a larger graph the two maps
are tensored with the identity of the factorization of the rest of the graph.

## Main definitions

* `KhovanovRozansky.crossingChi`: the pair `(χ₀ ⊗ id, χ₁ ⊗ id)` for a factorization of the rest
  of the graph; the two maps at the crossing alone are `KhovanovRozansky.crossingChi.zero` and
  `KhovanovRozansky.crossingChi.one`.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι : Type}

namespace crossingChi

/-- The homomorphism `χ₀ : C(Γ⁰) → C(Γ¹)` of graded factorizations of
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹` between the two resolutions of a crossing with marks `i₁`, `i₂`
on the outgoing ends and `i₃`, `i₄` on the incoming ends. It has degree `1`, so it is a
homomorphism from `C(Γ⁰)` to `C(Γ¹)` with the grading shifted down by `1`. On the even parts it
is given by the matrix with rows `(x₄ - x₂, 0)` and `(a₁, 1)`, where
`a₁ = -u₂ + (u₁ + x₁ u₂ - π₂₃) / (x₁ - x₄)`, and on the odd parts by the matrix with rows
`(x₄, -x₂)` and `(-1, 1)`: the map of the source with its integer parameter equal to `0`. -/
noncomputable def zero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    resolutionZero n i₁ i₂ i₃ i₄ ⟶ (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-1) :=
  ⟨(chiZeroB n 0 i₁ i₂ i₃ i₄).1,
    fun g h => ⟨((chiZeroB n 0 i₁ i₂ i₃ i₄).2.1 g h).1,
      (show (resolutionZero n i₁ i₂ i₃ i₄).deg g + (1 - (n : ℤ)) + 0
          - ((resolutionOne n i₁ i₂ i₃ i₄).deg h + -(n : ℤ))
        = (resolutionZero n i₁ i₂ i₃ i₄).deg g + 0
          - ((resolutionOne n i₁ i₂ i₃ i₄).deg h + -1) by ring) ▸
        ((chiZeroB n 0 i₁ i₂ i₃ i₄).2.1 g h).2⟩,
    (chiZeroB n 0 i₁ i₂ i₃ i₄).2.2⟩

/-- The homomorphism `χ₁ : C(Γ¹) → C(Γ⁰)` of graded factorizations of
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹` between the two resolutions of a crossing with marks `i₁`, `i₂`
on the outgoing ends and `i₃`, `i₄` on the incoming ends. It has degree `1`, so it is a
homomorphism from `C(Γ¹)` to `C(Γ⁰)` with the grading shifted down by `1`. On the even parts it
is given by the matrix with rows `(1, 0)` and `(a₂, x₁ - x₃)`, where
`a₂ = (u₁ + x₁ u₂ - π₂₃) / (x₄ - x₁)`, and on the odd parts by the matrix with rows `(1, x₃)`
and `(1, x₁)`: the map of the source with its integer parameter equal to `0`. -/
noncomputable def one (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    resolutionOne n i₁ i₂ i₃ i₄ ⟶ (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (-1) :=
  ⟨(chiOneB n 0 i₁ i₂ i₃ i₄).1,
    fun g h => ⟨((chiOneB n 0 i₁ i₂ i₃ i₄).2.1 g h).1,
      (show (resolutionOne n i₁ i₂ i₃ i₄).deg g + (n : ℤ) + 0
          - ((resolutionZero n i₁ i₂ i₃ i₄).deg h + ((n : ℤ) - 1))
        = (resolutionOne n i₁ i₂ i₃ i₄).deg g + 0
          - ((resolutionZero n i₁ i₂ i₃ i₄).deg h + -1) by ring) ▸
        ((chiOneB n 0 i₁ i₂ i₃ i₄).2.1 g h).2⟩,
    (chiOneB n 0 i₁ i₂ i₃ i₄).2.2⟩

end crossingChi

/-- The maps `χ₀` and `χ₁` of Khovanov and Rozansky at a crossing with marks `i₁`, `i₂` on the
outgoing ends and `i₃`, `i₄` on the incoming ends, extended to a larger graph: for a graded
factorization `M` over the polynomial ring in the marks `ι`, the factorization of the part of the
graph away from the crossing, the pair of `χ₀ ⊗ id : C(Γ⁰) ⊗ M → C(Γ¹) ⊗ M` and of
`χ₁ ⊗ id : C(Γ¹) ⊗ M → C(Γ⁰) ⊗ M`. Here `Γ⁰` is the resolution by the two arcs from `x₄` to `x₁`
and from `x₃` to `x₂`, `Γ¹` is the resolution by a wide edge, and `χ₀ : C(Γ⁰) → C(Γ¹)` and
`χ₁ : C(Γ¹) → C(Γ⁰)` are the homomorphisms of graded factorizations of
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹` given by the matrices of the source. Each map has degree `1`: it
is a homomorphism into the target with the grading shifted down by `1`. Both composites are
homotopic to the multiplication by `x₁ - x₃`; for `n ≥ 2` and `M` the unit factorization, the case
of the crossing alone, neither map is homotopic to zero.

See more: standard textbooks
See more: khovanov-rozansky-matrix-factorizations-i p.51
See more: khovanov-rozansky-matrix-factorizations-i p.52
Convention: matrices of the source with `μ = λ = 0` (other values give homotopic maps), so the composites are homotopic, not equal, to `x₁ - x₃`; `M` is any graded factorization, the unit for the crossing alone; every `n`; marks need not differ.
-/
noncomputable def crossingChi (n : ℕ) (i₁ i₂ i₃ i₄ : ι) {w : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w) :
    ((resolutionZero n i₁ i₂ i₃ i₄).tensor M ⟶
        ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-1)).tensor M) ×
      ((resolutionOne n i₁ i₂ i₃ i₄).tensor M ⟶
        ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift (-1)).tensor M) :=
  (GradedFactorization.tensorMap (crossingChi.zero n i₁ i₂ i₃ i₄) (𝟙 M),
    GradedFactorization.tensorMap (crossingChi.one n i₁ i₂ i₃ i₄) (𝟙 M))

end KhovanovRozansky
