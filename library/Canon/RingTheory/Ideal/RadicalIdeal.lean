/-
Radical ideals of a commutative ring.
-/
import Mathlib.RingTheory.Ideal.Basic

/-!
# Radical ideals

An ideal of a commutative ring is radical when it contains every element that has a positive
power in it. This file states the condition on elements directly; the tests identify it with
Mathlib's `Ideal.IsRadical`.
-/

/-- The ideal `a` of the commutative ring `R` is radical: an element `f` of `R` belongs to `a`
as soon as `f ^ n` belongs to `a` for some exponent `n ≠ 0`.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.91.
See more: Wikipedia, Radical of an ideal; Schnell, Algebraic D-modules; Sharifi, Abstract Algebra -/
def Ideal.IsRadicalIdeal {R : Type*} [CommRing R] (a : Ideal R) : Prop :=
  ∀ f : R, ∀ n : ℕ, n ≠ 0 → f ^ n ∈ a → f ∈ a
