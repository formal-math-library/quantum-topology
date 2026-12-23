/-
Holomorphic disks at which the linearised Cauchy-Riemann equation is onto.
-/
import Canon.FloerAnalysis.Naturality.StripTransversality

/-!
# Regular holomorphic disks

A holomorphic Whitney disk is regular, or cut out transversally, when the linearisation `D_u` of the
equation `∂u/∂s + J ∂u/∂t = 0` at it is onto.  The moduli space is then a manifold near the disk.
The moduli spaces of an almost complex structure are cut out transversally when all their disks are
regular.

## Main definition

* `Published2.RegularDisk.IsRegular K Tα Tβ x y u`: the disk `u` from `x` to `y` is holomorphic for
  the family `K` and regular.
-/

open scoped Manifold ContDiff

open FloerAnalysis HeegaardFloer Set

namespace Published2.RegularDisk

/-- Let `K = K_{s,t}` be a family of almost complex structures on the manifold `X` over the strip
`[0, 1] × ℝ`, and `Tα`, `Tβ` two submanifolds.  The Whitney disk `u` from `x` to `y` is a *regular*
holomorphic disk, also said to be *cut out transversally*: it satisfies the equation
`∂u/∂s + K_{s,t} ∂u/∂t = 0` of the strip, and the linearisation `D_u` of this equation at `u`, on
the sections of the pulled back tangent bundle that are tangent to `Tβ` for `s = 0` and to `Tα` for
`s = 1`, is onto.  For a path `J_s` of almost complex structures take `K_{s,t} = J_s`.

See more: ozsvath-szabo-holomorphic-disks p.22 ; ozsvath-szabo-holomorphic-disks p.21 ; ozsvath-szabo-holomorphic-disks p.48
Convention: sections that decay exponentially with all derivatives replace the weighted Sobolev spaces of the source; they are read in a frame of the tangent spaces along the strip that is real on the edges, the choice of which does not matter. -/
def IsRegular {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (K : ℝ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (Tα Tβ : Set X) (x y : X) (u : C(Metric.closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ φ : WhitneyClass Tα Tβ x y, u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x y φ ∧
    ∃ r : StripRep d X, r.IsOver φ ∧ (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) ∧
      IsFamilyLinearization r K ∧ SurjOn (familyOperator r K) (stripSections d) (stripTargets d)

end Published2.RegularDisk
