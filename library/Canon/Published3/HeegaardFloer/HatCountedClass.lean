/-
Classes of Whitney disks that the hat differential counts.
-/
import Canon.FloerAnalysis.Domain

/-!
# Classes counted by the hat differential

The differential of the hat complex of a pointed Heegaard diagram counts the holomorphic disks that
avoid the basepoints and are isolated up to translation.  The classes of these disks have Maslov
index one and multiplicity zero at the basepoints.

## Main definition

* `Published3.IsHatCounted a b w φ`: the hat differential counts the disks of the class `φ`.
-/

namespace Published3

open HeegaardFloer FloerAnalysis

/-- The class `φ` of Whitney disks from `x` to `y` is *counted by the hat differential* of the
curves `a`, `b` with the basepoints `w`: it has Maslov index one, and its multiplicity at every
basepoint is zero.

See more: sarkar-wang-algorithm-heegaard-floer p.4
Convention: said for a class of disks, whose domain is the source's chain; one is the only Maslov index of the class and zero its only multiplicity at a basepoint, as is automatic for a pointed Heegaard diagram. -/
def IsHatCounted {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d k : ℕ} (a b : Fin d → Set S) (w : Fin k → S) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) : Prop :=
  (∀ μ, IsMaslovIndex a b φ μ ↔ μ = 1) ∧ IsWFree a b w φ

end Published3
