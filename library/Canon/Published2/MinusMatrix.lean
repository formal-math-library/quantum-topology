/-
The differential of the minus complex of a diagram with several basepoints, as a matrix of power
series.
-/
import Canon.Published2.IndexOneDisks
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# The matrix of the minus differential

The minus complex of a diagram with basepoints `w_1, …, w_l` is free on the intersection points of
two tori in a symmetric product.  Its differential counts the holomorphic disks of Maslov index one
between them, each with the monomial in variables `U_1, …, U_l` whose exponents are the
multiplicities of the disk at the basepoints.

## Main definitions

* `Published2.MinusMatrix.IsExponent a b w φ n`: the class `φ` of disks has the exponents `n`.
* `Published2.MinusMatrix.matrix a b J w`: the matrix of the differential.
-/

open scoped Manifold

open HeegaardFloer

noncomputable section

namespace Published2.MinusMatrix

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} (a b : Fin d → Set S)

/-- The vector `n` is the *exponent* of the class `φ` of Whitney disks at the basepoints `w`: the
vector `(n_{w_1}(φ), …, n_{w_l}(φ))` of the multiplicities of `φ` at the basepoints.  A holomorphic
disk in the class contributes to the differential with the monomial `U_1^{n_1} ⋯ U_l^{n_l}`.

See more: manolescu-ozsvath-sarkar-combinatorial p.7
Convention: a relation, as multiplicities are; each entry has to be the only multiplicity at its basepoint, which for basepoints off the curves every class has; a class without holomorphic disks may have negative exponents. -/
def IsExponent (w : Fin l → S) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) (n : Fin l → ℤ) : Prop :=
  ∀ i m, FloerAnalysis.IsClassMultiplicity a b (w i) φ m ↔ m = n i

/-- The *matrix of the differential* `∂⁻`, with rows and columns indexed by the generators, the
common points of the two tori.  The entry in row `x` and column `y` is the coefficient of `y` in `∂⁻
x`, a power series in the variables `U_1, …, U_l` over the field with two elements: the coefficient
of the monomial `U_1^{k_1} ⋯ U_l^{k_l}` in it is the number modulo two of the holomorphic disks of
Maslov index one from `x` to `y`, up to translation, that have the multiplicities `k_i` at the
basepoints `w_i`.

See more: manolescu-ozsvath-sarkar-combinatorial p.7
Convention: power series, where the source has polynomials, so that disks with infinitely many different exponents may run between two generators; infinitely many disks with one exponent, which admissible diagrams and generic paths exclude, count as zero. -/
def matrix (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (w : Fin l → S) :
    Matrix ↥(torus a ∩ torus b) ↥(torus a ∩ torus b) (MvPowerSeries (Fin l) (ZMod 2)) :=
  .of fun x y k => (Nat.card (IndexOneDisks.DisksOver a b J w x.1 y.1 k) : ZMod 2)

end Published2.MinusMatrix
