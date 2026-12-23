/-
The holomorphic disks that the differential of Heegaard Floer homology counts.
-/
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.ModuliTopology

/-!
# Rigid holomorphic disks between two generators

The coefficients of the differential of a Heegaard Floer complex count holomorphic disks modulo
translation in the classes of Maslov index one.  These disks form the disjoint union of the spaces
of unparametrised disks over the classes, and the part of it with given multiplicities at the
basepoints belongs to one monomial in the variables `U_i`.

## Main definitions

* `Published2.IndexOneDisks.IsIndexOne a b φ`: the class `φ` has Maslov index one.
* `Published2.IndexOneDisks.IsIndexOneOver a b w k φ`: it has index one and multiplicity `k i` at
  the basepoint `w i`.
* `Published2.IndexOneDisks.Disks a b J x y`: the unparametrised `J`-holomorphic disks from `x` to
  `y` of Maslov index one.
* `Published2.IndexOneDisks.DisksOver a b J w x y k`: those with multiplicity `k i` at `w i`.
-/

open scoped Manifold

open HeegaardFloer

namespace Published2.IndexOneDisks

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} (a b : Fin d → Set S)

/-- The class `φ` of Whitney disks between the tori of the families `a` and `b` of curves **has
Maslov index one**: one is a Maslov index of `φ` and the only one.

See more: ozsvath-szabo-holomorphic-disks p.34
Convention: `IsMaslovIndex` relates a class to the index of each representative, so uniqueness is asked; for transverse curves it holds by itself. -/
def IsIndexOne {x y : SymmetricProductSpace S d} (φ : WhitneyClass (torus a) (torus b) x y) :
    Prop :=
  ∀ μ, IsMaslovIndex a b φ μ ↔ μ = 1

/-- The class `φ` **has Maslov index one and multiplicities** `k` at the basepoints `w`: for every
`i` the intersection number of `φ` with the divisor of `w i` is `k i`.  These are the classes that
contribute to the coefficient of `U_1^{k_1} ⋯ U_l^{k_l}` in the differential `∂⁻`; for `k = 0` they
are those of the hat complex.

See more: manolescu-ozsvath-sarkar-combinatorial p.7 ; ozsvath-szabo-holomorphic-disks p.33
Convention: `k i` is asked to be the only multiplicity of `φ` at `w i`, which holds by itself for basepoints off the curves; multiplicities are natural numbers, the exponents of the variables. -/
def IsIndexOneOver (w : Fin l → S) (k : Fin l → ℕ) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) : Prop :=
  IsIndexOne a b φ ∧ ∀ i n, FloerAnalysis.IsClassMultiplicity a b (w i) φ n ↔ n = k i

variable (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (w : Fin l → S) (x y : SymmetricProductSpace S d)

/-- The *unparametrised holomorphic disks of Maslov index one* from `x` to `y` in the symmetric
product of the Riemann surface `S`, for the tori of the families `a` and `b` of curves and the path
`J` of almost complex structures: the disjoint union of the spaces `M_J(φ) / ℝ` of holomorphic
disks modulo translation over the homotopy classes `φ` from `x` to `y` with Maslov index one.

See more: ozsvath-szabo-holomorphic-disks p.34 ; ozsvath-szabo-holomorphic-disks p.32
Convention: classes are homotopy classes in every genus. -/
abbrev Disks : Type _ :=
  Σ φ : {φ : WhitneyClass (torus a) (torus b) x y // IsIndexOne a b φ},
    FloerAnalysis.UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ.1

/-- The *unparametrised holomorphic disks of Maslov index one with multiplicities* `k` at the
basepoints `w`, from `x` to `y`: the disjoint union of the spaces `M_J(φ) / ℝ` over the classes
`φ` of Maslov index one whose multiplicity at every basepoint `w i` is `k i`.  The differential
`∂⁻` of the complex over the polynomial ring in the variables `U_i` sends `x` to the sum of the
terms `U^k y`, each with the number of these disks as its coefficient.

See more: manolescu-ozsvath-sarkar-combinatorial p.7 ; ozsvath-szabo-holomorphic-disks p.34
Convention: the disks of all classes with the same multiplicities are taken together. -/
abbrev DisksOver (k : Fin l → ℕ) : Type _ :=
  Σ φ : {φ : WhitneyClass (torus a) (torus b) x y // IsIndexOneOver a b w k φ},
    FloerAnalysis.UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ.1

end Published2.IndexOneDisks
