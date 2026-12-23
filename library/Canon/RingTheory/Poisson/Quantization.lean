/-
Quantizations of a Poisson algebra.
-/
import Canon.RingTheory.Poisson.DeformationQuantization

/-!
# Quantization of a Poisson algebra

* `PoissonAlgebra.Quantization P A`: a quantization of the Poisson algebra `(A₀, P)` over a field
  `k` on an algebra `A` over the ring `k⟦h⟧` of formal power series: a deformation quantization
  of the commutative algebra `A₀` whose commutators, divided by `h` and reduced modulo `h`, are
  the brackets of `P`.

`Sanity.lean` proves that the commutator of two lifts is a multiple of `h` in exactly one way
and that the bracket of a quantized Poisson algebra is computed from lifts, so that a
quantization determines the bracket and a commutative one only quantizes the zero bracket; it
gives a noncommutative quantization of a three-dimensional Poisson algebra and the commutative
quantization `A₀⟦h⟧` of the zero bracket.
-/

universe u v w

open PowerSeries

/-- A quantization of the Poisson algebra `A₀` over the field `k`, with Poisson structure `P`, on
the algebra `A` over the ring `k⟦h⟧` of formal power series, which need not be commutative. It
is a deformation quantization of the commutative algebra `A₀`: the module `A` over `k⟦h⟧` is
topologically free, and a reduction `A → A₀` identifies `A / hA` with `A₀`. In addition the
bracket that `A` induces is the bracket of `P`: whenever the commutator `a b - b a` of two
elements of `A` is `h c`, the bracket of the reductions of `a` and `b` is the reduction of `c`.

See more: standard textbooks -/
structure PoissonAlgebra.Quantization {k : Type u} {A₀ : Type v} [Field k] [CommRing A₀]
    [Algebra k A₀] (P : PoissonAlgebra k A₀) (A : Type w) [Ring A] [Algebra k⟦X⟧ A]
    extends DeformationQuantization k A₀ A where
  /-- The induced bracket is the Poisson bracket. -/
  inducesBracket : toDeformationQuantization.InducesBracket P
