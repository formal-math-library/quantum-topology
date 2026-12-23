/-
The holomorphic disks that the continuation maps of Heegaard Floer homology count.
-/
import Canon.FloerAnalysis.Continuation
import Canon.FloerAnalysis.Domain

/-!
# Isolated holomorphic disks for a family of almost complex structures

A family of almost complex structures on the symmetric product, depending on both coordinates of the
strip, gives a continuation map between Heegaard Floer complexes.  Its coefficients count the
holomorphic disks in the classes of Maslov index zero.  On the hat complex only the disks that avoid
the basepoints count.

## Main definitions

* `Published2.IndexZeroDisks.IsIndexZeroOver a b w k φ`: the class `φ` has Maslov index zero and
  multiplicity `k i` at the basepoint `w i`.
* `Published2.IndexZeroDisks.disksOver a b K w x y k`: the disks from `x` to `y` in these classes that
  are holomorphic for the family `K`.
-/

open scoped Manifold

open HeegaardFloer

namespace Published2.IndexZeroDisks

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} (a b : Fin d → Set S)

/-- The class `φ` of Whitney disks between the tori of the families `a` and `b` of curves **has Maslov
index zero and multiplicities** `k` at the basepoints `w`: for every `i` the intersection number of
`φ` with the divisor of `w i` is `k i`.  For `k = 0` these are the classes that the continuation map of
the hat complex counts.

See more: ozsvath-szabo-holomorphic-disks p.48 ; ozsvath-szabo-holomorphic-disks p.49
Convention: zero is asked to be the only index of `φ` and `k i` its only multiplicity at `w i`, which holds by itself for transverse curves and basepoints off them; any number of basepoints. -/
def IsIndexZeroOver (w : Fin l → S) (k : Fin l → ℕ) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) : Prop :=
  (∀ μ, IsMaslovIndex a b φ μ ↔ μ = 0) ∧
    ∀ i n, FloerAnalysis.IsClassMultiplicity a b (w i) φ n ↔ n = k i

/-- The *holomorphic disks of Maslov index zero with multiplicities* `k` at the basepoints `w`, from `x`
to `y`, for a family `K` of almost complex structures `K s t` on the symmetric product of the Riemann
surface `S` that depends on both coordinates of the strip.  They are the solutions of
`∂u/∂s + K s t (∂u/∂t) = 0` in all classes from `x` to `y` with this index and these multiplicities.
The continuation map sends `x` to the sum of the terms `U^k y`, each with the number of these disks as
its coefficient; on the hat complex only those with `k = 0` count.

See more: ozsvath-szabo-holomorphic-disks p.48 ; ozsvath-szabo-holomorphic-disks p.49
Convention: the disks of all classes with the same multiplicities are taken together; any family, also one that still varies near the ends of the strip. -/
def disksOver (K : ℝ → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (w : Fin l → S) (x y : SymmetricProductSpace S d) (k : Fin l → ℕ) :
    Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
  {u | ∃ φ : WhitneyClass (torus a) (torus b) x y, IsIndexZeroOver a b w k φ ∧
    u ∈ FloerAnalysis.continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x y φ}

end Published2.IndexZeroDisks
