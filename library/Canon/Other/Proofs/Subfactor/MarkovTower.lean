import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Tracial Markov towers

A tracial Markov tower is a sequence of finite dimensional C⋆-algebras with unital inclusions,
Jones projections and a faithful trace, such as the higher relative commutants of a subfactor or a
row of a standard λ-lattice.

## Main definitions

* `Canon.Subfactor.IsTracialMarkovTower`
-/

open scoped ComplexOrder

namespace Canon.Subfactor

universe u

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]

/-- A tracial Markov tower `A 0 ⊆ A 1 ⊆ ⋯` of modulus `d = τ ^ (-1/2)`: finite dimensional
⋆-algebras with unital inclusions `ι`, a faithful unital trace `φ` on their union and Jones
projections that satisfy the relations of Temperley, Lieb and Jones, implement the expectations
preserving the trace, have expectation `τ` and pull down.



-/
structure IsTracialMarkovTower [∀ k, StarModule ℂ (A k)] (e : ∀ k, A (k + 2))
    (ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)) (φ : ∀ k, A k →ₗ[ℂ] ℂ) (τ : ℝ) : Prop where
  pos : 0 < τ
  finiteDimensional : ∀ k, FiniteDimensional ℂ (A k)
  trace_one : ∀ k, φ k 1 = 1
  trace_mul_comm : ∀ k x y, φ k (x * y) = φ k (y * x)
  trace_pos : ∀ k x, x ≠ 0 → 0 < φ k (star x * x)
  trace_map : ∀ k x, φ (k + 1) (ι k x) = φ k x
  isStarProjection : ∀ k, IsStarProjection (e k)
  /-- `e_{k+1}` commutes with `A k`. -/
  commute : ∀ k r, e k * ι (k + 1) (ι k r) = ι (k + 1) (ι k r) * e k
  mul_succ_mul : ∀ k,
    ι (k + 2) (e k) * e (k + 1) * ι (k + 2) (e k) = (τ : ℂ) • ι (k + 2) (e k)
  succ_mul_succ : ∀ k, e (k + 1) * ι (k + 2) (e k) * e (k + 1) = (τ : ℂ) • e (k + 1)
  /-- `e y e = E y e` for the trace-preserving expectation `E` onto `A k`. -/
  proj_mul_mul_proj : ∀ k y, ∃ z, (∀ r, φ k (r * z) = φ (k + 1) (ι k r * y)) ∧
    e k * ι (k + 1) y * e k = ι (k + 1) (ι k z) * e k
  /-- The expectation of `e` is `τ`. -/
  markov : ∀ k y, φ (k + 2) (ι (k + 1) y * e k) = (τ : ℂ) * φ (k + 1) y
  /-- The pull-down `A (k + 2) e = A (k + 1) e`. -/
  pushdown : ∀ k (x : A (k + 2)), ∃ y, x * e k = ι (k + 1) y * e k

end Canon.Subfactor
