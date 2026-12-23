import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Covering.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Orientation
import Mathlib.CategoryTheory.Quotient
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Canon.Topology.Knot.Khovanov.Diagram
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

open Set

namespace Khovanov

namespace PlaneDiagram

variable (D : PlaneDiagram)

/-- The edges of the projection: the components of the picture with the crossings removed.
See more: Bar-Natan, On Khovanov's categorification of the Jones polynomial, 3.
Catalogue: qt-not-crossing-data-edge-x-ijkl-encoding-of-a-link-projection. -/
abbrev Edge : Type := ConnectedComponents ↥(D.image \ D.crossings)

/-- The leg of the branch `(i, p)` in direction `e` (`1`: along the orientation) lies on the edge
`E`: the points of component `i` just after (or before) the parameter `p` lie on `E`.
See more: Bar-Natan, On Khovanov's categorification of the Jones polynomial, 3.
Catalogue: qt-not-crossing-data-edge-x-ijkl-encoding-of-a-link-projection. -/
def LegOn (i : Fin D.n) (p : ℝ) (e : SignType) (E : D.Edge) : Prop :=
  ∃ δ > 0, ∀ δ' ∈ Ioo 0 δ, ∃ h : (D.toFun i (p + e * δ')).1 ∈ D.image \ D.crossings,
    ConnectedComponents.mk ⟨_, h⟩ = E

end PlaneDiagram

end Khovanov
