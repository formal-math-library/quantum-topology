import Canon.Topology.Knot.ConnectedSum
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Data.Sign.Defs
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.Alternating.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Topology.Path
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Data.Tree.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Data.ZMod.Basic

open Set Filter Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- The bridge number `b(K)`: the least number of local maxima of `ℓ ∘ k` over representatives `k`
of `K` and projections `ℓ ≠ 0` onto a line (`⊤` if a count is infinite).
Local maxima are taken in the non-strict sense of `IsLocalMax`: where `ℓ ∘ k` is constant on an
arc, every interior point of the arc is a local maximum and each is counted. The value lies in
`ℕ∞`, and the type does not exclude `b(K) = ⊤`.
On p. 64 the minimum is taken over closed curves in `ℝ³` representing the knot. In
`KnotType.bridgeNumber` the closed curves are the `k : ParametrizedKnot` with
`KnotType.mk k = K`, parametrized by `Circle` and subject to the conditions that the type
`ParametrizedKnot` carries; p. 64 puts no further condition on the closed curves.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Chapter 2, Exercises,
Problem 1 (p. 64).
Catalogue: qt-def-bridge-number. -/
noncomputable def KnotType.bridgeNumber (K : KnotType) : ℕ∞ :=
  ⨅ (k : ParametrizedKnot) (_ : KnotType.mk k = K) (ℓ : ℝ³ →ₗ[ℝ] ℝ) (_ : ℓ ≠ 0),
    {z : Circle | IsLocalMax (fun w => ℓ (k w)) z}.encard
