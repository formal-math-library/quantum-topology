/-
Paths of almost complex structures that are regular for the hat complex.
-/
import Canon.FloerAnalysis.Domain
import Canon.Published2.RegularDisk

/-!
# Regular paths for the hat complex

The differential of the hat complex of a pointed Heegaard diagram counts the holomorphic disks that
avoid the basepoints.  The counts make sense when the moduli spaces of these disks are cut out
transversally.

## Main definition

* `Published2.IsHatRegular a b w J`: every non-constant `J`-holomorphic disk that avoids the
  basepoints `w` is regular.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace Published2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ}

/-- The path `J` of almost complex structures on the symmetric product `Sym^d(S)` is **regular for
the hat complex** of the curves `a` and `b` with the basepoints `w`: every non-constant
`J`-holomorphic disk between two common points of the tori `T_a` and `T_b`, in a class of Whitney
disks that avoids the basepoints, is regular.  That is, the linearised Cauchy–Riemann equation at
the disk is onto, so that the moduli spaces of these disks are cut out transversally.

See more: ozsvath-szabo-holomorphic-disks p.22 ; ozsvath-szabo-holomorphic-disks p.33
Convention: any two families of curves and any number of basepoints; a class avoids the basepoints when its multiplicity at each of them is zero; constant disks, which the differential does not count, need not be regular. -/
def IsHatRegular (a b : Fin d → Set S) (w : Fin l → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : Prop :=
  ∀ x ∈ torus a ∩ torus b, ∀ y ∈ torus a ∩ torus b, ∀ φ : WhitneyClass (torus a) (torus b) x y,
    FloerAnalysis.IsWFree a b w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ, (∃ z z', u z ≠ u z') →
        RegularDisk.IsRegular (fun s _ => J s) (torus a) (torus b) x y u

end Published2
