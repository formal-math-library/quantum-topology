/-
Links of the 3-sphere and the branched coverings over them.
-/
import Canon.Knot.Basic
import Canon.Knot.Tame
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Data.Sign.Defs
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Covering.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Branched coverings of the 3-sphere over a link

A covering with finitely many sheets of the complement of a link in the 3-sphere has a canonical
compactification: circles over the link are added to the covering space, and the result is a closed
3-manifold.  Its map to the 3-sphere is a branched covering over the link.

## Main definitions

* `IsClassicalKnot K`: the subset `K` of the 3-sphere is an embedded circle, tame or not.
* `IsClassicalLink L`: the subset `L` of the 3-sphere is a link, a finite disjoint union of smooth
  knots.
* `IsBranchedCoveringOverLink L p`: the map `p : M → S³` is a branched covering over the link `L`.
* `IsRegularBranchedCoveringOverLink L p`: moreover its deck transformations act transitively on the
  fibres off `L`.
-/

noncomputable section

open Set Topology
open scoped Manifold

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The subset `K` of the 3-sphere is the image of an embedding of the circle.  Wild curves are not
excluded; the tame ones are those of `Knot.IsTame`. -/
def IsClassicalKnot (K : Set 𝕊³) : Prop :=
  ∃ γ : Circle → 𝕊³, IsEmbedding γ ∧ range γ = K

/-- The subset `L` of the 3-sphere is a **link**: the union of finitely many closed curves, possibly
none, that are pairwise disjoint, each of them a tame knot.

See more: standard textbooks
See more: thurston-gt3m-notes p.9
Convention: the curves of a link are tame, that is they have tubular neighbourhoods, and need not be smooth; smooth links are links, and every link is ambient isotopic to a smooth one. -/
def IsClassicalLink (L : Set 𝕊³) : Prop :=
  ∃ (n : ℕ) (K : Knot.Link (𝓡 3) 𝕊³ n), K.carrier = L

variable {M : Type*} [TopologicalSpace M]

/-- The map `p : M → S³` is a **branched covering of the 3-sphere over the link** `L`: it is a
covering with finitely many sheets off `L`, and `M` is the canonical compactification of that
covering, in which circles that cover `L` are added.

The compactification is characterised as Fox's completion.  The space `M` is compact and Hausdorff.
The points off `L` are dense and do not fall apart near a point over `L`.  The components of the
preimages of the neighbourhoods of `p x` are arbitrarily small neighbourhoods of `x`.  These
conditions determine `M` and `p` by the covering off `L`.  They imply that there are finitely many
sheets, that `M` is a closed 3-manifold and that the points over `L` form circles.

See more: standard textbooks
See more: thurston-gt3m-notes p.10
Convention: the covering space may be disconnected or empty, and the covering may be unbranched along components of the link. -/
structure IsBranchedCoveringOverLink (L : Set 𝕊³) (p : M → 𝕊³) : Prop where
  /-- The set `L` is a link. -/
  isClassicalLink : IsClassicalLink L
  /-- The map is continuous. -/
  continuous : Continuous p
  /-- The space `M` is compact. -/
  compactSpace : CompactSpace M
  /-- The space `M` is Hausdorff. -/
  t2Space : T2Space M
  /-- The map is a covering off the link. -/
  isCoveringMapOn : IsCoveringMapOn p Lᶜ
  /-- The points off the link are dense. -/
  dense_preimage_compl : Dense (p ⁻¹' Lᶜ)
  /-- Each point over the link has arbitrarily small open neighbourhoods whose part off the link is
  connected. -/
  hasBasis_nhds : ∀ x ∈ p ⁻¹' L,
    (𝓝 x).HasBasis (fun V : Set M => IsOpen V ∧ x ∈ V ∧ IsConnected (V ∩ p ⁻¹' Lᶜ)) id
  /-- The components at `x` of the preimages of the open neighbourhoods of `p x` are a basis of the
  neighbourhoods of `x`. -/
  spread : ∀ x, (𝓝 x).HasBasis (fun U : Set 𝕊³ => IsOpen U ∧ p x ∈ U)
    (fun U => connectedComponentIn (p ⁻¹' U) x)

/-- The branched covering `p : M → S³` over the link `L` is **regular**: any two points of a fibre
off `L` are exchanged by a covering transformation. -/
structure IsRegularBranchedCoveringOverLink (L : Set 𝕊³) (p : M → 𝕊³) : Prop
    extends IsBranchedCoveringOverLink L p where
  /-- The covering transformations act transitively on the fibres off the link. -/
  exists_deck : ∀ x y, p x ∉ L → p x = p y → ∃ h : M ≃ₜ M, p ∘ h = p ∧ h x = y
