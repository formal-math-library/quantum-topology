/-
Friedrichs mollification of a section of a vector bundle.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Friedrichs mollification of a section

A function on euclidean space is mollified at the radius `ε` by taking at every point its average
over the ball of radius `ε`, with the weights of a smooth bump.  A section of a vector bundle over a
closed manifold is cut into finitely many pieces by a partition of unity; each piece lies in a chart
over which the bundle is trivialised, so that it can be read as a function on euclidean space,
mollified there and carried back.

## Main definitions

* `Published5.Friedrichs.CutOffCharts`: charts of a manifold with trivialisations of a vector bundle
  over them and a partition of unity.
* `Published5.Friedrichs.CutOffCharts.reading`: the cut-off section, read in one of the charts.
* `Published5.Friedrichs.CutOffCharts.mollify`: the mollification of a section.
-/

open Bundle MeasureTheory Set
open scoped ContDiff Convolution Manifold Topology

noncomputable section

namespace Published5.Friedrichs

variable (n : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (V : X → Type*)
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]

/-- Charts of the manifold `X` and trivialisations of the vector bundle `V`, with a smooth partition
of unity whose functions have compact supports where the chart and the trivialisation are defined.
Each function `χᵢ` of the partition comes with a second cut-off, which is `1` near the support of
`χᵢ` and has compact support there as well.

See more: standard textbooks -/
structure CutOffCharts (ι : Type*) where
  /-- The charts of the manifold. -/
  chart (i : ι) : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))
  chart_mem (i : ι) : chart i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ X
  /-- The trivialisations of the bundle. -/
  triv (i : ι) : Trivialization F (π F V)
  memTrivializationAtlas_triv (i : ι) : MemTrivializationAtlas (triv i)
  /-- The partition of unity. -/
  cutOff : SmoothPartitionOfUnity ι (𝓡 n) X
  /-- The second cut-offs. -/
  plateau (i : ι) : C^∞⟮𝓡 n, X; ℝ⟯
  plateau_eq_one (i : ι) : ∀ᶠ x in 𝓝ˢ (tsupport (cutOff i)), plateau i x = 1
  hasCompactSupport_plateau (i : ι) : HasCompactSupport (plateau i)
  tsupport_plateau (i : ι) : tsupport (plateau i) ⊆ (chart i).source ∩ (triv i).baseSet

namespace CutOffCharts

variable {n F V} {ι : Type*} (A : CutOffCharts n F V ι)

instance (i : ι) : MemTrivializationAtlas (A.triv i) := A.memTrivializationAtlas_triv i

/-- The section `s`, multiplied by the function `i` of the partition of unity and read in the chart
and the trivialisation of `i`, as a function on euclidean space with values in the fibre `F`.  It is
`0` outside the chart. -/
def reading (s : ∀ x, V x) (i : ι) : EuclideanSpace ℝ (Fin n) → F :=
  (A.chart i).target.indicator ((fun x => A.cutOff i x •
    (A.triv i).continuousLinearMapAt ℝ x (s x)) ∘ (A.chart i).symm)

/-- The **Friedrichs mollification** of the section `s` of a vector bundle over a closed manifold
with the bump `φ` about `0`.  Every cut-off piece of `s` is read in its chart, convolved there with
the bump, whose integral is normalised to `1`, and carried back to the manifold; the results are
added.  The outer radius of the bump is the radius of the mollification.

See more: K. O. Friedrichs, The identity of weak and strong extensions of differential operators, Trans. Amer. Math. Soc. 55 (1944), 132-151
Convention: the weights are those of a Mathlib bump `φ`, normalised; a mollified piece is multiplied by the second cut-off of its chart, which changes nothing when the radius is small; the readings of `s` are locally integrable, elsewhere an integral that does not exist counts as `0`. -/
def mollify [Fintype ι] (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (s : ∀ x, V x) (x : X) :
    V x :=
  ∑ i, A.plateau i x • (A.triv i).symmL ℝ x
    ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] A.reading s i) (A.chart i x))

end CutOffCharts

end Published5.Friedrichs
