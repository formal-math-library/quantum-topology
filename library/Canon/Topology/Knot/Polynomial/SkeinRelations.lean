import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Chebyshev
import Canon.Topology.Knot.Khovanov.Diagram
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Quaternion
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.RingTheory.PowerSeries.Exp


open LaurentPolynomial

noncomputable section

namespace Khovanov.PlaneDiagram

variable (D : PlaneDiagram)

def IsTrivialKnot : Prop := D.n = 1 ∧ D.crossings = ∅

def orientedOutside (K : Set (ℝ × ℝ)) : Set (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) :=
  {v | ∃ (i : Fin D.n) (t c : ℝ), 0 < c ∧ (D.toFun i t).1 ∉ interior K ∧
    v = (D.toFun i t, c • deriv (D.toFun i) t)}

def IsSkeinTriple (K : Set (ℝ × ℝ)) (x : ℝ × ℝ) (Dpos Dneg Dzero : PlaneDiagram) : Prop :=
  Dneg.orientedOutside K = Dpos.orientedOutside K ∧
    Dzero.orientedOutside K = Dpos.orientedOutside K ∧
    Dpos.HasSign x 1 ∧ Dneg.HasSign x (-1) ∧
    Dpos.IsSmoothingAt x false K Dzero.image ∧ Dneg.IsSmoothingAt x true K Dzero.image

def linkOutside (K : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  {y | ∃ (i : Fin D.n) (t : ℝ), (D.toFun i t).1 ∉ interior K ∧ y = D.toFun i t}

def IsKauffmanQuadruple (K : Set (ℝ × ℝ)) (x : ℝ × ℝ) (D₁ D₂ E₀ E₁ : PlaneDiagram) : Prop :=
  D₂.linkOutside K = D₁.linkOutside K ∧ E₀.linkOutside K = D₁.linkOutside K ∧
    E₁.linkOutside K = D₁.linkOutside K ∧
    D₁.IsSmoothingAt x false K E₀.image ∧ D₁.IsSmoothingAt x true K E₁.image ∧
    D₂.IsSmoothingAt x true K E₀.image ∧ D₂.IsSmoothingAt x false K E₁.image

end Khovanov.PlaneDiagram
