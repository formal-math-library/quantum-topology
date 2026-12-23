/-
The Fredholm index of the linearised Cauchy-Riemann equation at a holomorphic disk.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Published2.CauchyRiemannType
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# The index of a holomorphic disk

The linearisation `D_u` of the equation `∂u/∂s + J_s ∂u/∂t = 0` at a holomorphic Whitney disk `u`,
from sections of class `W^{1,p}` to sections of class `L^p`, is a Fredholm operator when the two
submanifolds meet transversally. Its index is the expected dimension of the moduli space at `u`. It
depends only on the class of `u`, and it is the Maslov index of that class.

## Main definition

* `Published2.DiskIndex.HasIndex p J φ u n`: at the holomorphic disk `u` in the class `φ` the
  operator `D_u` is Fredholm of index `n`.
-/

open scoped ContDiff ENNReal Manifold

open FloerAnalysis HeegaardFloer MeasureTheory Set

namespace Published2.DiskIndex

/-- Let `J_s` be a path of almost complex structures on the manifold `X`, let `Tα`, `Tβ` be
submanifolds and `φ` a class of Whitney disks between two points. The disk `u` *has the index `n`*:
it is holomorphic and represents `φ`, and the linearisation `D_u` of the equation
`∂u/∂s + J_s ∂u/∂t = 0` at `u` is a Fredholm operator of index `n`, the dimension of its kernel
minus that of its cokernel. Here `D_u` acts on the sections of class `W^{1,p}` of the tangent spaces
along `u` that are tangent to `Tβ` for `s = 0` and to `Tα` for `s = 1`, and its values are sections
of class `L^p`.

See more: ozsvath-szabo-holomorphic-disks p.21
Convention: `2 < p < ∞` in the source; no weight at the ends, as there for the index; sections are read in a frame of the tangent spaces along the strip that is real on the edges, the choice of which does not matter. -/
def HasIndex {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {Tα Tβ : Set X} {x y : X} (φ : WhitneyClass Tα Tβ x y)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) (n : ℤ) : Prop :=
  u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ ∧
    ∃ (r : StripRep d X) (D : stripBoundarySpace (fun _ => Submodule.span ℝ (realVectors d))
        (fun _ => Submodule.span ℝ (realVectors d)) p →L[ℝ]
          Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))),
      r.IsOver φ ∧ (∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) ∧ r.IsLinearization J ∧
        CauchyRiemannType.IsRealCauchyRiemann
          (fun q => (r.coframe q).comp ((J q.1 (r.map q)).comp (r.frame q))) r.potential D ∧
        D.IsFredholm ∧ D.toLinearMap.index = n

end Published2.DiskIndex
