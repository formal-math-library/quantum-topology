import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Standard λ-lattices

Popa's axiomatisation of the lattice of higher relative commutants of an extremal subfactor of
finite index. The finite dimensional algebras `A i j` are realised as unital ⋆-subalgebras of
their union, which carries the trace and the Jones projections.

## Main definitions

* `Canon.Subfactor.StandardLambdaLattice`: a tracial standard λ-lattice, as in Popa.
* `Canon.Subfactor.StandardLambdaLattice.IsIsomorphic`: isomorphism of standard λ-lattices.
-/

open scoped ComplexOrder

namespace Canon.Subfactor

/-- The element `y` is the trace-preserving conditional expectation of `x` onto the subalgebra
`S`: it lies in `S` and has the same trace as `x` against every element of `S`. -/
def IsTraceExpectation {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (tr : A →ₗ[ℂ] ℂ) (S : StarSubalgebra ℂ A) (x y : A) : Prop :=
  y ∈ S ∧ ∀ z ∈ S, tr (z * y) = tr (z * x)

/-- A standard λ-lattice in the sense of Popa, with its trace, that is, a tracial λ-lattice which
is standard: a lattice `A i j` of finite dimensional C⋆-algebras with unital inclusions, trivial on
the diagonal, with a faithful normalised trace on their union for whose expectations the squares
commute, Jones projections with the Markov conditions, and the commutation of `A i j` with `A k l`
for `j ≤ k`. Lattices of expectations that preserve no trace are not covered.



-/
structure StandardLambdaLattice : Type 1 where
  /-- The union of the algebras. -/
  Alg : Type
  [instRing : Ring Alg]
  [instAlgebra : Algebra ℂ Alg]
  [instStarRing : StarRing Alg]
  [instStarModule : StarModule ℂ Alg]
  /-- The algebra `A i j`. -/
  alg : ℕ → ℕ → StarSubalgebra ℂ Alg
  /-- The trace. -/
  tr : Alg →ₗ[ℂ] ℂ
  /-- The Jones projections: `proj n` is `e_{n+1}`. -/
  proj : ℕ → Alg
  /-- The parameter `λ`. -/
  lam : ℝ
  lam_pos : 0 < lam
  tr_one : tr 1 = 1
  tr_mul_comm : ∀ x y, tr (x * y) = tr (y * x)
  tr_star_mul_self_pos : ∀ x, x ≠ 0 → 0 < tr (star x * x)
  alg_eq_bot : ∀ i j, j ≤ i → alg i j = ⊥
  alg_mono : ∀ i j k l, k ≤ i → j ≤ l → alg i j ≤ alg k l
  finiteDimensional : ∀ i j, FiniteDimensional ℂ (alg i j)
  exhaustive : ∀ x, ∃ n, x ∈ alg 0 n
  /-- The commuting square condition: the expectation onto `A i j` maps `A (i+1) (j+1)` into
  `A (i+1) j`. -/
  commutingSquare : ∀ i j, i < j → ∀ x ∈ alg (i + 1) (j + 1), ∀ y,
    IsTraceExpectation tr (alg (i + 1) j) x y → IsTraceExpectation tr (alg i j) x y
  proj_mem : ∀ n, proj n ∈ alg n (n + 2)
  isStarProjection_proj : ∀ n, IsStarProjection (proj n)
  proj_commute : ∀ m n, m + 2 ≤ n → Commute (proj m) (proj n)
  proj_mul_proj_succ_mul_proj : ∀ n, proj n * proj (n + 1) * proj n = (lam : ℂ) • proj n
  proj_succ_mul_proj_mul_proj_succ : ∀ n,
    proj (n + 1) * proj n * proj (n + 1) = (lam : ℂ) • proj (n + 1)
  /-- `e_{n+1}` implements the expectation of `A i (n+1)` onto `A i n`. -/
  proj_mul_mul_proj_right : ∀ i n, i ≤ n → ∀ x ∈ alg i (n + 1), ∀ y,
    IsTraceExpectation tr (alg i n) x y → proj n * x * proj n = y * proj n
  /-- `e_{n+1}` implements the expectation of `A (n+1) j` onto `A (n+2) j`. -/
  proj_mul_mul_proj_left : ∀ n j, n + 1 < j → ∀ x ∈ alg (n + 1) j, ∀ y,
    IsTraceExpectation tr (alg (n + 2) j) x y → proj n * x * proj n = y * proj n
  tr_mul_proj_right : ∀ n, ∀ z ∈ alg 0 (n + 1), tr (z * proj n) = lam * tr z
  tr_mul_proj_left : ∀ n k, ∀ z ∈ alg (n + 1) k, tr (z * proj n) = lam * tr z
  finrank_shift : ∀ i j, Module.finrank ℂ (alg (i + 1) (j + 1)) = Module.finrank ℂ (alg i j)
  finrank_mul_proj : ∀ i n, i ≤ n →
    Module.finrank ℂ ((alg i (n + 2)).toSubalgebra.toSubmodule.map
      (LinearMap.mulRight ℂ (proj n))) = Module.finrank ℂ (alg i (n + 1))
  /-- The standard condition. -/
  commute : ∀ i j k l, j ≤ k → ∀ x ∈ alg i j, ∀ y ∈ alg k l, Commute x y

namespace StandardLambdaLattice

variable (L : StandardLambdaLattice)

instance : Ring L.Alg := L.instRing

instance : Algebra ℂ L.Alg := L.instAlgebra

instance : StarRing L.Alg := L.instStarRing

instance : StarModule ℂ L.Alg := L.instStarModule

/-- Two standard λ-lattices are isomorphic if some unital ⋆-isomorphism of their unions carries
each `A i j` onto `B i j`, each Jones projection to the corresponding one, and preserves the
trace.



-/
def IsIsomorphic (L L' : StandardLambdaLattice) : Prop :=
  ∃ f : L.Alg ≃⋆ₐ[ℂ] L'.Alg, (∀ i j, f '' (L.alg i j : Set L.Alg) = L'.alg i j) ∧
    (∀ n, f (L.proj n) = L'.proj n) ∧ ∀ x, L'.tr (f x) = L.tr x

end StandardLambdaLattice

end Canon.Subfactor
