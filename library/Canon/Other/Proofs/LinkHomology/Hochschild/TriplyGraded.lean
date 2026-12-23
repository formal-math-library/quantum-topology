import Canon.Other.Proofs.LinkHomology.Hochschild.Koszul
import Canon.Other.Proofs.LinkHomology.Soergel.Rouquier
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Triply graded homology of complexes of graded bimodules

Applying Hochschild (co)homology to every term of a complex of graded bimodules and taking
homology gives modules indexed by internal degree, Hochschild degree and cohomological degree.
For the Rouquier complex of a braid word this is the triply graded link homology of its closure,
up to an overall regrading.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.LinkHomology

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The triply graded module `HHH(X)` of a complex of graded bimodules: Hochschild cohomology
in Hochschild degree `j` and internal degree `d` is applied to every term of `X`, and the
cohomology of the resulting complex is taken in degree `l`.


-/
def triplyGradedCohomology (X : CochainComplex (GradedBimodule k n) ℤ) (d : ℤ) (j : ℕ)
    (l : ℤ) : ModuleCat.{u} k :=
  (((hochschildCohomology k n j d).mapHomologicalComplex (ComplexShape.up ℤ)).obj X).homology l

/-- The triply graded module of a complex of graded bimodules formed with Hochschild homology:
`HH_j` in internal degree `d` is applied to every term of `X`, and the cohomology of the
resulting complex is taken in degree `l`.


-/
def triplyGradedHomology (X : CochainComplex (GradedBimodule k n) ℤ) (d : ℤ) (j : ℕ)
    (l : ℤ) : ModuleCat.{u} k :=
  (((hochschildHomology k n j d).mapHomologicalComplex (ComplexShape.up ℤ)).obj X).homology l

/-- The coefficient of `Q^d A^j T^l` in `∑ c x y z · q^x a^y t^z` after substituting `q = Q²`,
`a = A Q⁻²` and `t = T² Q⁻²`.


-/
def inGradingVariables (c : ℤ → ℕ → ℤ → ℤ) (d : ℤ) (j : ℕ) (l : ℤ) : ℤ :=
  if Even d ∧ Even l then c ((d + 2 * j + l) / 2) j (l / 2) else 0

/-- The graded rank, or Poincaré series, of a trigraded `k`-module: the series
`∑ Q^d A^j T^l rk (H d j l)`, as the family of all its coefficients. A series in `q, a, t` is
compared with it through `inGradingVariables`.


-/
def gradedRank {ι : Type*} (H : ℤ → ι → ℤ → ModuleCat.{u} k) : ℤ → ι → ℤ → ℤ :=
  fun d j l => Module.finrank k (H d j l)

end Canon.LinkHomology
